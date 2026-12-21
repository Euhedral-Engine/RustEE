# Graph capture and cache

This page describes how recurring GPU submission sequences are captured on shadow streams, updated, and replayed, and how `GraphCache`, `SharedGraphCache`, `CacheCore`, `KeyStates`, and pluggable `EvictionPolicy` implementations fit together. Arrows in the first diagram show decision and data flow during a cache call. Arrows in the second diagram show multi-worker coordination around `ClaimCell` and `SubmitGate`.

## Three-pass `Sequence` capture and replay

A recurring sequence of operations is described once through `Sequence` (or `GraphBody` for caches). The same closure drives three pass modes without duplicating launch code:

1. **Record (`Gpu::record`, `Gpu::record_on`, `Gpu::rerecord`, `Gpu::rerecord_on`):** Runs the sequence for real on the caller's stream or shared lane while simultaneously capturing the same operations onto shadow streams forked from and joined back to stream `0`.
   - Real streams never enter CUDA capture mode. A failed capture (`Err(GpuError::Capture)`) or a closure panic ends capture on the shadow stream cleanly while leaving the real work intact.
   - Owned `CudaStream` creates and reuses one persistent non-blocking shadow stream (`stream.shadow`).
   - Shared `CudaQueue` creates a temporary non-blocking capture shadow stream per recording (`owned_shadow = true`) and destroys it in `CudaSequence::drop` after `cuStreamEndCapture`.
   - Host buffers registered via `Enqueue::keep` / `Enqueue::keep_with` freeze into an immutable `Arc<[Held]>` shared by the recording's live run, the `Graph` executable, and every replay. On owned streams, the stream keeps a clone until its next `confirm_retired`; on shared lanes, `record_on`, `rerecord_on`, and `replay_on` add a clone to the caller's `GraphHold`.
2. **Probe (`Gpu::fingerprint`):** Walks the closure with zero driver calls and computes a 128-bit `Fingerprint` via `ShapeHasher` covering operation order, stream indexes, cross-stream `order` edges, kernel IDs, launch geometry, `Launch::programmatic`, argument layouts, and copy/memset parameters. Also detects whether the closure requested `LaneStream::raw_stream()`.
3. **Update (`Gpu::update`, `Gpu::unchanged`):** Walks the closure, verifies the shape fingerprint, stages launch arguments into reusable `Args` storage inside the graph's `scratch` buffer, and patches only changed kernel nodes via `cuGraphExecKernelNodeSetParams`. Any shape difference returns `Err(GpuError::ShapeChanged)` with zero driver mutations so the caller can re-record (`Rerecorded::Updated` via `cuGraphExecUpdate`, or `Rerecorded::Instantiated` when a fresh executable is required).

Replay submits the executable as one operation:
- **`Graph::replay(&mut stream)`:** Launches on an owned stream and records the frozen kept values onto `stream.kept`.
- **`Graph::replay_on(&lane, waits, &mut hold)`:** Validates all `waits` upfront, acquires `ExclusiveSubmitGuard` on `lane.gate`, enqueues all cross-lane `cuStreamWaitEvent` calls and `cuGraphLaunch` directly on `lane.raw`, and adds the frozen kept values to `hold` only on success.

## Unified `graph_cache/` architecture

Both single-owner `GraphCache` and multi-worker `SharedGraphCache` build on the same plain single-owner primitives in `euhedral-gpu/src/graph_cache/`:

| Component | Thread safety | Role |
|---|---|---|
| `CacheCore<G, K, E = LruEviction<K>>` | Plain (`&mut self`) | Stores entries in a `Slab`, maintains per-key intrusive free lists (`KeyBucket::free`) and a global idle list (`ListHead`), tracks in-flight `recording` reservations, delegates victim selection to `E`, and returns evicted or retained graphs to the caller instead of dropping them internally. |
| `KeyStates<K>` | Plain (`&mut self`) | Tracks first sightings (FIFO-bounded `seen_limit`), consecutive capture failures (up to `MAX_FAILED_RECORDINGS`), and unrecordable marks (separate `failed_limit`) that age out after `failed_age_out_uses` completed cache uses. Sighting churn never evicts failure or unrecordable records. |
| `EvictionPolicy<K>` | Plain (`&mut self`) | Policy trait over dense slab slot indexes (`on_insert`, `on_hit`, `on_pin`, `on_unpin`, `on_remove`, `evict_victim`). |
| `GraphCache<G, K, E = LruEviction<K>>` | Plain (`&mut self`) | Single-owner cache for one owned `Stream`. Default capacity `DEFAULT_GRAPHS` (`128`). Moves evicted and `retain`-removed graphs to a stale list dropped only when the caller runs `free_stale()` after device retirement. |
| `SharedGraphCache<G, K, E = LruEviction<K>>` | `Send + Sync` (`&self`, requires `E: Send`) | Multi-worker cache over shared `Lane`s. Guards `CacheCore` and `GraphStats` with `ClaimCell` (`euhedral-data-structures`). Every device call, `retain` predicate, and `G::Graph` drop executes strictly outside the claim guard. |

### Hit, miss, and eviction flow in `SharedGraphCache`

The flowchart below traces `SharedGraphCache::run` / `run_after`. Owned `GraphCache::run` follows a simpler single-owner path without sighting/unrecordable tracking or slot reservations: if caching is disabled it runs `stream.submit`; on a hit (`peek_free_slot`) it calls `gpu.update` + `graph.replay` (or `gpu.rerecord` on `ShapeChanged`) and notes the hit; on a miss it calls `gpu.record` and `CacheCore::insert`, moving any evicted graph to the stale list until the caller calls `free_stale()` after device retirement.

```mermaid
flowchart TB
    Start["SharedGraphCache::run / run_after (key, body)"] --> En{"Cache enabled?"}
    En -->|"no"| Direct["lane.submit_held -> Ran::Direct"]
    En -->|"yes"| Lookup["CacheCore::checkout(&key) under ClaimCell"]
    Lookup -->|"hit (Lease pins slot)"| ReplayMode{"replay_as_recorded?"}
    ReplayMode -->|"yes (debug verifies unchanged)"| Replay["graph.replay_on -> return_instance -> Ran::Replayed"]
    ReplayMode -->|"no"| Update["gpu.update(graph, body)"]
    Update -->|"Ok"| Replay
    Update -->|"asked raw_stream"| MarkUnrec["Discard slot, mark unrecordable -> Direct"]
    Update -->|"ShapeChanged"| Rerecord["gpu.rerecord_on(graph, &[lane], hold, body)"]
    Rerecord -->|"Ok"| RetRerec["return_instance, note_recorded -> Ran::Rerecorded"]
    Rerecord -->|"Capture Err"| FailRerec["record_failure; discard at MAX_FAILED_RECORDINGS -> Ran::Direct"]

    Lookup -->|"miss (first sighting or unrecordable)"| Direct
    Lookup -->|"miss (second sighting or warm)"| Probe["gpu.fingerprint check"]
    Probe -->|"asked raw_stream (mark unrecordable)"| Direct
    Probe -->|"recordable"| Reserve["CacheCore::reserve() (evict_victim if full)"]
    Reserve -->|"all slots pinned/recording"| Direct
    Reserve -->|"Reservation active (drop evicted outside guard)"| Record["gpu.record_on(&[lane], hold, body)"]
    Record -->|"Ok"| Fill["fill_reservation, on_insert -> Ran::Recorded"]
    Record -->|"Capture Err"| FailRec["cancel_reservation, record_failure -> Ran::Direct"]
```

### Concurrent coordination in `SharedGraphCache`

Because a `CUgraphExec` can only be updated and launched by one thread at a time (`&mut G::Graph`), `SharedGraphCache` does not block peer workers behind an in-flight replay or capture:

1. **Short metadata claims:** `ClaimCell<SharedState<G, K, E>>` is held only for `O(1)` or `O(log n)` in-memory state transitions (`checkout`, `see`, `reserve`, `return_instance`, `fill_reservation`, `discard_instance`, `retain` drain).
2. **RAII `Lease` and `Reservation`:** Checking out a hit pins its slab slot (`on_pin`) so eviction cannot select it, and wraps the graph in a `Lease` whose `Drop` returns the graph even on error or unwind. Recording reserves capacity in `CacheCore::recording` wrapped in a `Reservation` whose `Drop` cancels the reservation on error or unwind.
3. **Parallel same-key execution:** If worker B arrives for `key` while worker A holds the only instance of `key`, worker B checks out another idle instance of `key` if present, or reserves a slot (evicting an unpinned idle victim if full) and records its own instance without waiting on worker A. If every slot in the cache is checked out or recording, worker B falls back directly to `lane.submit_held`.
4. **Device ordering:** `SharedGraphCache::run_after(gpu, lane, waits, key, body, hold)` forwards `waits` to `Graph::replay_on`, which acquires `ExclusiveSubmitGuard` on `lane.gate` across waits and `cuGraphLaunch`. Direct and record paths enqueue `waits` via `lane.await_marker`.
5. **Skip-update fast path:** `set_replay_as_recorded(true)` skips the update pass on hits in release builds when `K` completely determines all arguments and shapes; debug builds still verify via `gpu.unchanged` and panic on any mismatch.

```mermaid
sequenceDiagram
    participant W as "Worker thread"
    participant Cell as "ClaimCell (SharedState)"
    participant Core as "CacheCore + EvictionPolicy"
    participant Lane as "Shared Lane (SubmitGate)"

    W->>Cell: acquire()
    Cell->>Core: checkout(&key) -> on_hit + on_pin
    Cell-->>W: Lease(slot, graph) [guard dropped]
    W->>W: gpu.update(&mut graph, body) [outside guard]
    W->>Lane: graph.replay_on(lane, waits, hold) [ExclusiveSubmitGuard]
    W->>Cell: acquire()
    Cell->>Core: return_instance(slot, graph) -> on_unpin
    Cell-->>W: [guard dropped]
```

## Pluggable `EvictionPolicy<K>`

`EvictionPolicy<K>` operates on dense slab slot indexes `0..N` and is plain (`&mut self`); the owning cache provides synchronization:

- **`LruEviction<K>` (default):** Exact global `O(1)` least-recently-used eviction using an intrusive `ListHead` / `ListLink` list (`euhedral-data-structures`). `on_pin` unlinks the slot; `on_unpin` appends it to the back; `evict_victim` pops the front.
- **`LfuEviction<K>`:** Exact global `O(log n)` least-frequently-used eviction with exact LRU tie-breaking, backed by `IndexedHeap<(u64, u64)>` (`(freq, seq)`). `on_pin` removes the slot from the evictable heap while keeping its `(freq, seq)` metadata intact; hits recorded while pinned increment frequency and recency; `on_unpin` re-inserts the slot with its updated `(freq, seq)`.
- **Custom policies:** Any caller type implementing `EvictionPolicy<K>` (plus `Send` for `SharedGraphCache`) plugs into:
  - `GraphCache::with_eviction(policy)` and `GraphCache::with_capacity_and_eviction(graphs, policy)`
  - `SharedGraphCache::with_eviction(policy)`, `SharedGraphCache::with_capacity_and_eviction(instances, policy)`, and `SharedGraphCache::with_capacity_age_out_and_eviction(instances, failed_age_out_uses, policy)`
  - `CacheCore::with_policy(capacity, policy, key_states)` for bespoke cache wrappers.
  - Implement `reserve_slots(capacity)` to reserve enough policy storage for every cache slot. A reservation failure aborts cache construction.

If a custom policy returns a vacant or pinned slot from `evict_victim`, `CacheCore::evict_one` validates `is_idle_slot(slot)` before unlinking and refuses the insertion/reservation cleanly instead of corrupting state.

## Implementation anchors

- [graph_cache/mod.rs](../../euhedral-gpu/src/graph_cache/mod.rs): `GraphBody`, `Ran`, `GraphStats`, `DEFAULT_GRAPHS`, `MAX_FAILED_RECORDINGS`, `DEFAULT_FAILED_AGE_OUT_USES`.
- [graph_cache/eviction/mod.rs](../../euhedral-gpu/src/graph_cache/eviction/mod.rs), [lru.rs](../../euhedral-gpu/src/graph_cache/eviction/lru.rs), and [lfu.rs](../../euhedral-gpu/src/graph_cache/eviction/lfu.rs): `EvictionPolicy`, `LruEviction`, and `LfuEviction`.
- [graph_cache/core.rs](../../euhedral-gpu/src/graph_cache/core.rs) and [graph_cache/key_state.rs](../../euhedral-gpu/src/graph_cache/key_state.rs): `CacheCore`, `KeyStates`, `SeeOutcome`, `FailedOutcome`, and `MarkOutcome`.
- [graph_cache/owned.rs](../../euhedral-gpu/src/graph_cache/owned.rs) and [graph_cache/shared.rs](../../euhedral-gpu/src/graph_cache/shared.rs): `GraphCache`, `SharedGraphCache`, `Lease`, and `Reservation`.
- [cuda/graph.rs](../../euhedral-gpu/src/cuda/graph.rs) and [shape.rs](../../euhedral-gpu/src/shape.rs): `CudaGraph`, `CudaSequence`, `ShapeHasher`, and `Fingerprint`.

This page omits retirement continuations, device fault handling, and full synchronization proofs. See [retirement and faults](04-retirement-and-faults.md) and [concurrency and ownership](05-concurrency-and-ownership.md).
