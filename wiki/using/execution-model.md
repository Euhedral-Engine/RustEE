# Execution Model, Invariants, and Hashing

RustEE enforces strict ownership and scheduling invariants across every crate so application code can process frames, streams, and device queues without locks or thread coordination.

## Runtime Guarantees vs. Caller Responsibilities

Do not re-implement mechanisms the runtime already executes on every frame or source visit:

| Runtime Guarantee | Consequence for Application Code |
|---|---|
| Checks `FrameHeader::is_alive()` before `execute`; skips dead frames directly to `do_finally`. | Omit kill-switch checks at entry to `execute`. Poll `header.is_alive()` only inside multi-step loops that want early exit mid-execution. |
| Catches panics in `execute`, logs them, and invokes `do_finally_with_error(FrameError::Failed(...))`. | Never wrap `execute` in `catch_unwind` or maintain external flags to check whether a frame finalized. |
| Routes ordered frames sharing a `routing_hash` to one cache partition on one CPU in offer order, and forbids stealing them. | Omit per-key mutexes, sequence numbers, and per-key queues when only ordered frames of one hash mutate that key's state. |
| Pins one worker per effective CPU, sizes batches from measured service time, first-touches core queues on their owning CPU, and steals unordered frames across idle cores. | Never spawn worker pools, pin threads manually, or insert spin/sleep loops inside frames. |
| Serializes entry into each `LatticeSource`'s `request` and `pull` with acquire/release ordering between visits. | Store source-private state in a [`SourceCell`](../../euhedral-core/src/generics/source_cell.rs) without locks or atomics. |
| Tracks cgroup CPU masks, OS topology changes, and CPU pressure via [`ResourceMonitor`](../../euhedral-hardware-utils/src/monitor/mod.rs), rebalancing shards automatically. | Never poll `/proc` or resize worker pools manually. |
| Reaps timers, device markers, GPU retirements, and file/socket completions inside worker poll frames. | Never spawn timer threads, I/O completion threads, or `std::sync::mpsc` bridges onto the lattice. |
| Recycles pooled frames to [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) in the default finalizers (`do_finally` / `do_finally_with_error`). | Omit custom frame free-lists; override `recycle` or use `FrameFactory`. |

### What the Caller Must Still Uphold

1. **Synchronize cross-frame shared state:** Any state shared across unordered frames, distinct routing hashes, or external threads (`Arc` state, kill switches, shared counters) requires lock-free atomics or queues.
2. **Handle submission refusals:** When an offer or submission returns `Err(frame)` or `Err(Refused { error, then, buf })`, nothing was queued or started; the caller owns the returned value again and must clean it up or retry.
3. **Drain before closing a lattice:** Complete all upstream sources and wait for [`ControlPlaneLattice::is_drained()`](../../euhedral-core/src/control_plane/lattice.rs) before calling `ControlPlaneLattice::close()`. Frames still sitting in a worker's cache when its clone closes (or during `clear`) are dropped **without** running `do_finally` or `do_finally_with_error`.
4. **Release lifecycle guards promptly:** Drop [`QuantumRef`](../../euhedral-graph/src/stage_graph.rs) as soon as no downstream quantum will attach an `ExternalEdge` to it, and drop any [`UnitGuard`](../../euhedral-graph/src/lake.rs) you took from your own `Lake` when its unit ends. Leaking either prevents retirement or graceful lake drain.
5. **Keep finalizers short and non-blocking:** `do_finally` and `do_finally_with_error` execute synchronously on the worker thread that ran `execute` (or on the thread that canceled/refused an undelivered frame). Never drop a GPU `Stream` submitter inside a frame or finalizer.
6. **Keep locks off the hot path:** Never acquire blocking locks inside `Frame::execute`, finalizers, or `LatticeSource::{request, pull}` -- restrict locks to cold start, stop, and rebalance paths (workspace crates enforce this via `HotScope`-checked `LifecycleMutex`/`LifecycleRwLock` wrappers; see [`../internals/concurrency/lock-policy-and-hot-scope.md`](../internals/concurrency/lock-policy-and-hot-scope.md)).

## The Eight Core Invariants

1. **Exclusive frame ownership.** A frame in flight is owned by whoever holds its `FrameBox`. Queues, caches, and executors move the box rather than aliasing it, and the worker running `execute` runs its finalizer on the same thread. Frame struct fields need no synchronization.
2. **Serialized source entry.** At most one worker thread at a time executes a `LatticeSource`'s `pull` or `request`, with release/acquire synchronization ordering one worker's exit before the next worker's entry. Lifecycle calls (`complete`, `clear`, cancellation) from arbitrary threads set atomic flags that the source applies on its next `request` or `pull` (or in `Drop`).
3. **`request` is guaranteed; `pull` is optional.** Workers on the Staged path issue only `request(demand)`. A source must push all ready work (up to accumulated demand) through `request`; no work may be reachable solely via `pull`.
4. **Strict per-hash order.** Ordered frames (`header.is_ordered() == true`, where `routing_hash == id_hash`) sharing a routing hash land in the same cache partition (including the odd-hash SMT sibling split), execute sequentially in offer order on that cache's CPU, and are never stolen.
5. **Binding locality and ordering.** `RoutingPolicy` (`Anywhere`, `SocketLocal`, `CacheLocal`) and the ordered flag bind initial routing, direct upstream pulls, and work stealing alike. No worker steals or direct-pulls a frame whose policy forbids running on that CPU.
6. **Zero-lock hot path.** Per-frame, per-request, per-offer, and per-completion paths never block, park on peers, or acquire locks. Workspace Clippy rules (`clippy.toml`) and `euhedral-core/tests/lock_scanner.rs` enforce this statically across library sources; see [`../internals/concurrency/lock-policy-and-hot-scope.md`](../internals/concurrency/lock-policy-and-hot-scope.md) for lock-scanner rules.
7. **Zero background completion threads.** `Completions`, `AsyncIo`, `Moves`, `DeferredCalls`, and `LaneSource` run as `LatticeSource`s driven by worker polls. Calls that block the calling thread are explicit and bounded to cold/setup or OS-pool paths: GPU module compilation/loading, GPU stream/graph drop, deferred CUDA driver frees, and Windows metadata/path operations (`open_path`, `rename`, `file_len`, `sync_*`, `truncate`, `unlink`, directory ops) executed on the Windows OS thread pool.
8. **Exact-once finalization (with two explicit drop exceptions).** Every frame handed to an executor or rejected by a lattice hop invokes either `do_finally` or `do_finally_with_error` exactly once -- except (a) frames purged from worker caches by `ControlPlaneLattice::clear` or clone close, and (b) unreached GPU marker/broken-ring buffers intentionally leaked (`mem::forget`) so hardware DMA never touches freed memory.

## Deterministic Routing Keys (`euhedral-hashing`)

Routing order, partition dispersion, and cross-language hash parity with the upstream Java runtime rely on [`euhedral-hashing::hasher_api`](../../euhedral-hashing/src/hasher_api.rs). All hashes depend solely on input bytes and seed across all architectures and endiannesses.

| Function | Behavior & Contract |
|---|---|
| `hash_bytes(data)` / `hash_bytes_with_seed(data, seed)` | 64-bit XXH64 over raw bytes. Default seed is `BASE_SEED` (`0x9e37_79b9_7f4a_7c15`); passing seed `0` produces standard XXH64. |
| `hash_str(s)` / `hash_str_with_seed(s, seed)` | Hashes UTF-16LE code units of `s` (matching Java `String` hashing) without allocating an intermediate buffer. |
| `hash_f64s(vals)` / `hash_f64s_with_seed(vals, seed)` | Hashes raw little-endian IEEE-754 bits of `&[f64]`. |
| `hash_bytes_pair(a, b)` / `hash_str_pair(a, b)` | Order-sensitive composite key hashing: hashes `b` seeded with the hash of `a` (`hash_str_with_seed(b, hash_str(a))`). |
| `combine(h1, h2)` | Order-sensitive 64-bit hash combiner (`combine(1, 2) != combine(2, 1)`). |
| `mix(h)` / `mix_with_zero_check(h)` | Standalone 64-bit XXH64 avalanche step. `mix_with_zero_check` substitutes `BASE_SEED` whenever the output would be `0` -- used by `FrameHeader::randomize_hash` so `id_hash ^ mix_with_zero_check(seed)` never equals `id_hash`. |
| `mix32(h)` / `mix32_with_zero_check(h)` | `const fn` bijective 32-bit XXH32 avalanche mixer (`mix32(0) == 0`). `mix32_with_zero_check` maps `0` to `BASE_SEED32` (`0x9E37_79B9`). Used by [`U32SlotMap`](../../euhedral-data-structures/src/collections/u32_slot_map.rs) for power-of-two open addressing. |
