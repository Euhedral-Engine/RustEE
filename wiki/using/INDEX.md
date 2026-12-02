# Building Applications on RustEE

Applications on RustEE express computation as short, non-blocking [`Frame`](../../euhedral-core/src/frames/mod.rs) steps and expose asynchronous inputs as [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs) streams. [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) pins one worker per effective CPU, routes frames by hash and locality policy, serializes source access, and drives completions through worker polls.

Because ownership moves with each `FrameBox` and the lattice serializes source entry, frame fields and per-source state remain plain Rust structs without locks or atomics. Application code retains explicit responsibility for shared cross-frame state, submission refusals, resource guards (`UnitGuard`, `QuantumRef`, `Claim`), and deterministic shutdown order.

For full type and method signatures, run `mise exec -- cargo doc --no-deps --workspace`. For internal runtime mechanics, consult [`../internals/INDEX.md`](../internals/INDEX.md); for performance tuning, consult [`../optimizing/INDEX.md`](../optimizing/INDEX.md).

## Guides

| Guide | Scope |
|---|---|
| [`execution-model.md`](execution-model.md) | Runtime guarantees vs. caller responsibilities, the eight core invariants, synchronization-free building blocks, and routing-key hashing (`euhedral-hashing`). |
| [`frames-and-lattice.md`](frames-and-lattice.md) | `Frame` lifecycle, ordered vs. unordered routing, `FrameManager` pooling, stock ingest sinks, custom `LatticeSource` authoring (`SourceCell`, `KeySlot`), and `ControlPlaneLattice` lifecycle. |
| [`dataflow/INDEX.md`](dataflow/INDEX.md) | Non-blocking dataflow (`euhedral-graph`): `Completions`, `Sequencer`, atomic fan-in, `Lake` admission, `LaneSource` device queues, and per-quantum `StageGraph` DAGs. |
| [`io-and-networking/INDEX.md`](io-and-networking/INDEX.md) | File, directory, TCP, UDP, and Linux kTLS I/O (`euhedral-io`), plus multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 servers, clients, and DNS (`euhedral-net`). |
| [`memory-and-gpu/INDEX.md`](memory-and-gpu/INDEX.md) | Planned memory budgets, arenas, tiered residency, and deferred driver frees (`euhedral-memory`), plus GPU streams, shared lanes, kernels, graph replay, and device teardown (`euhedral-gpu`). |

## Primitive Selection Matrix

Replace hand-rolled locks, channels, and helper threads with the structural primitive matching the ownership shape:

| Requirement | Primitive | Guarantee |
|---|---|---|
| Mutable state inside a `LatticeSource` | [`SourceCell<T>`](../../euhedral-core/src/generics/source_cell.rs) | Exclusive `&mut T` under the lattice's single-worker source entry invariant; checked in all builds (`try_enter` refuses, `enter` panics). |
| Single downstream receiver on a source | [`DownstreamSlot`](../../euhedral-core/src/generics/downstream_slot.rs) | Lock-free atomic read; second attach receives `on_error`; receiver hears `on_complete` at most once across attach/complete races. |
| Periodic or heavy source maintenance | [`KeySlot`](../../euhedral-core/src/generics/key_slot.rs) | Emits at most one reusable control frame on `request` when an O(1) check reports pending work, keeping `request`/`pull` fast and measurable. |
| Non-blocking try-claim with deferred work | [`ClaimCell<T>`](../../euhedral-data-structures/src/sync/claim_cell.rs) | Losers record intent in an atomic flag and return immediately; the holder checks flags after releasing (`release_seq_cst`). |
| Per-key sequential execution without locks | Ordered [`FrameHeader::new(id_hash)`](../../euhedral-core/src/frames/mod.rs), [`QueueIngestSink`](../../euhedral-core/src/ingest/queue.rs) partition, or [`Lake`](../../euhedral-graph/src/lake.rs) | Frames sharing an ordered routing hash execute one at a time, in offer order, on one owning CPU, and are never stolen. |
| Out-of-order execution, in-order conclusion | [`Sequencer`](../../euhedral-graph/src/sequencer.rs) | Concurrent workers complete entries in any order; a single drainer concludes the contiguous ready prefix in offer order. |
| Multi-branch join without locks | Shared struct + `AtomicUsize` count | Arm with branch count before publishing; each branch writes disjoint fields and calls `fetch_sub(1, AcqRel)` in `do_finally`; the branch reading `1` continues. |
| Lock-free one-shot result hand-off | [`OutcomeSlot`](../../euhedral-core/src/ingest/pipeline_runner.rs) or `AtomicPtr<T>` | Producer publishes once with `Release`; caller polls `take` / swaps with `Acquire` without blocking a worker. |
| Multi-producer -> single-consumer queue | [`MpscQueue<T>`](../../euhedral-data-structures/src/queues/queue.rs) | Cloneable `Producer<T, Multi>` and move-only `&mut` `Consumer<T, Single>` enforced at compile and handle-creation time. |
| Single-owner hot-path indexing/LRU/timers | [`Slab`](../../euhedral-data-structures/src/collections/slab.rs), [`ListHead`](../../euhedral-data-structures/src/collections/intrusive_list.rs), [`IndexedHeap`](../../euhedral-data-structures/src/collections/indexed_heap.rs), [`IndexPool`](../../euhedral-data-structures/src/collections/index_pool.rs), [`U32SlotMap`](../../euhedral-data-structures/src/collections/u32_slot_map.rs) | Zero steady-state heap allocations once preallocated or warmed up. |
| Waiting on timers, markers, I/O, or GPU work | [`Completions`](../../euhedral-graph/src/completions.rs), [`AsyncIo`](../../euhedral-io/src/lib.rs), [`LaneSource`](../../euhedral-graph/src/lane_source/source.rs) | Worker polls reap completions without blocking and emit continuation frames onto the lattice. |
| Cold startup, shutdown, or rebalance locks | Plain cold-path locks (workspace crates use [`LifecycleMutex`](../../euhedral-data-structures/src/sync/lifecycle.rs) / [`LifecycleRwLock`](../../euhedral-data-structures/src/sync/lifecycle.rs)) | Application code avoids blocking locks on frame/source hot paths; workspace crates enforce this via `HotScope`-checked lifecycle locks ([`../internals/concurrency/lock-policy-and-hot-scope.md`](../internals/concurrency/lock-policy-and-hot-scope.md)). |
