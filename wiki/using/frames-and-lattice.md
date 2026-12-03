# Frames, Sources, and the Lattice

Applications build on [`euhedral-core`](../../euhedral-core/src/lib.rs) by implementing [`Frame`](../../euhedral-core/src/frames/mod.rs) (or using stock frames), feeding them through an [`IngestSink`](../../euhedral-core/src/ingest/mod.rs) or custom [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs), and running them on a [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs).

## Frame Lifecycle and Routing

Every frame pairs a payload implementing [`Frame`](../../euhedral-core/src/frames/mod.rs) with a 32-byte [`FrameHeader`](../../euhedral-core/src/frames/mod.rs) inside a `FrameBox` (or `TypedFrame<F>` before type erasure).

### Header Configuration

| Operation | Effect |
|---|---|
| `FrameHeader::new(id_hash)` | Creates an always-alive, **ordered** header (`routing_hash == id_hash`, `RoutingPolicy::Anywhere`, `origin == None`). |
| `FrameHeader::with_kill_switch(id_hash, switch)` | Attaches a shared `Arc<AtomicBool>` kill switch. Calling `header.kill()` (or setting the `AtomicBool`) marks all frames sharing that switch dead (`!is_alive()`). |
| `header.randomize_hash(seed)` | Mixes `seed` via `mix_with_zero_check` and XORs with `id_hash`, making `routing_hash != id_hash` (**unordered**) for every `seed` so workers distribute and steal the frame. `reset_hash()` restores ordered mode. |
| `header.set_origin(cpu_info)` + `header.set_routing_policy(policy)` | Binds execution relative to `origin` (`Option<CpuInfo>` from [`Topology`](../../euhedral-hardware-utils/src/topology/mod.rs) or [`affinity::current_cpu_info`](../../euhedral-hardware-utils/src/affinity/mod.rs)). Without an `origin`, any `RoutingPolicy` behaves as `Anywhere`. |

`RoutingPolicy` ([`euhedral-core/src/flow_control/mod.rs`](../../euhedral-core/src/flow_control/mod.rs)) has three levels:
- `Anywhere` (default): routes across all active sockets and cores by `routing_hash`.
- `SocketLocal`: restricts routing, direct pulls, and stealing to active CPUs on `origin.socket` (falling back to `Anywhere` if the entire socket is inactive).
- `CacheLocal`: restricts execution to the physical core of `origin` -- preferring the SMT thread matching `origin.cpu` while allowing its SMT sibling on the same physical core to steal unordered frames (falling back to a hashed core on `origin.socket` if `origin`'s core is inactive).

### Execution and Finalization Outcomes

When a worker's [`AbstractExecutor::run`](../../euhedral-core/src/generics/executor.rs) processes a frame, or when a sink/hop rejects an undelivered frame, exact-once finalization follows this transition table:

| Condition | `execute` Called? | Finalizer Invoked |
|---|---|---|
| `!header.is_alive()` when worker pops frame | No | `do_finally(frame)` (`do_finally` must check `is_alive()` if it distinguishes cancellation from success) |
| `execute` returns `Ok(())` or `Err(FrameError::Cancelled)` | Yes | `do_finally(frame)` |
| `execute` returns `Err(FrameError::Failed(_))` or panics | Yes | `do_finally_with_error(frame, FrameError::Failed(...))` (panic message captured and logged) |
| Queued frame canceled by `QueueIngestSink::{clear, drop}`, `SingleUseSource::complete`, or `PipelineRunner::complete` | No | `do_finally_with_error(frame, FrameError::Cancelled)` |
| Frame reaches an unattached/closed `LatticeEdge`, `LatticeVertex` with no active route, retired cache, or `LatticeHotSource` with no receiver | No | `do_finally_with_error(frame, FrameError::Failed(...))` |
| Late `Completions` registration behind `complete()` | No | `do_finally(frame)` |
| Frame sitting in a worker's `ControlPlaneCache` during `ControlPlaneLattice::clear` or clone close | No | **None** -- frame is dropped in place |

Finalizers receive `TypedFrame<Self>` by value on the worker thread. Chaining frames into a dynamic dataflow graph means mutating `frame` inside `do_finally` and offering `frame.into_box()` to the next sink. By default, both finalizers call `Frame::recycle`, which returns pooled frames to their [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) and drops unpooled frames.

### Frame Pooling (`FrameManager` and `FrameFactory`)

To run with zero steady-state heap allocations, allocate frames through a single-owner [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) backed by a [`FrameFactory`](../../euhedral-core/src/impls/frame_factory.rs):
- `FrameManager` defaults to capacity `8192` recycled frames; frames recycled when the pool is full or dropped are dropped cleanly.
- Checkout (`&mut self`) lives inside a single-owner context (such as a `LatticeSource`'s `SourceCell`), while `recycle` returns frames from any worker thread via a lock-free queue.
- **Sticky unordered state in `FrameFactory::replace`:** `FrameFactory::replace` inspects `!frame.header().is_ordered()` *before* calling `reset_hash()` and re-randomizes any recycled frame that was ever unordered. Use `FrameFactory` when all frames from that `FrameManager` share one ordering mode; when one `FrameManager` serves **mixed ordered and unordered streams**, check out via `FrameManager::get()` and overwrite `*frame.header_mut() = FrameHeader::new(...)` (or `with_kill_switch`), calling `randomize_hash` only for unordered streams.

Stock frames in [`euhedral-core::frames`](../../euhedral-core/src/frames/mod.rs) cover common cases without custom types: `RunnableFrame`, `CallbackFrame`, `ArrayFrame`, `CollectionFrame`, `PipelineFrame`, `DummyFrame`, and `BenchmarkFrame`.

## Feeding Work into the Lattice

Ready-made sources in [`euhedral-core::ingest`](../../euhedral-core/src/ingest/mod.rs) implement [`IngestSink`](../../euhedral-core/src/ingest/mod.rs). Pass `sink.delegate()` to `ControlPlaneLattice::add_upstream`.

| Source Type | Producer Threading | Ordering & Refusal Contract | Shutdown Methods |
|---|---|---|---|
| [`QueueIngestSink`](../../euhedral-core/src/ingest/queue.rs) | Any thread (`offer`, `offer_seeded`, `offer_to`) | FIFO within each partition. Returns `Err(frame)` once completed. | `complete_gracefully()` drains queued frames then detaches; `complete()` detaches immediately (leaving queued frames until `clear()` or drop); `clear()` cancels queued frames with `FrameError::Cancelled`. |
| [`ArrayIngestSink`](../../euhedral-core/src/ingest/array.rs) | Fixed batch at construction | Strict slice order; completes automatically when the last frame is taken. | `complete()` |
| [`SingleUseSource`](../../euhedral-core/src/ingest/single_use.rs) | Single frame at construction | Atomic CAS race between `pull`, `request`, and `complete`. | `complete()` cancels the frame if not yet taken. |
| [`PipelineRunner`](../../euhedral-core/src/ingest/pipeline_runner.rs) | `&mut self` (`run`, `submit`) | Typed multi-stage [`PipelineFrame`](../../euhedral-core/src/frames/pipeline.rs): `.fan_out(...)` stages randomize routing hashes for parallel execution; `.fan_in(...)` stages restore the chain's `id_hash` for ordered execution; `.fan_out_routed(policy, ...)` gives a stage a `RoutingPolicy`. Returns `Err(AdmissionClosed(input))` once closed; `submit` returns a non-blocking [`OutcomeSlot`](../../euhedral-core/src/ingest/pipeline_runner.rs) (`Success`, `Filtered`, `Cancelled`, `Failed`). | `complete_gracefully()` closes admission and waits for in-flight chains; `complete()` kills active chains. |
| [`LatticeHotSource`](../../euhedral-core/src/flow_control/hot_source.rs) | Any thread (`accept`) | Unbounded push without waiting for demand. Never returns `Err`: frames pushed with no receiver or after `complete()` immediately run `do_finally_with_error`. | `complete()` |

Any `LatticeSource` can also run synchronously on the calling thread without a lattice by attaching an executor terminal: `Arc::new(DefaultExecutor::new()).input(sink.delegate())`.

## Writing a Custom `LatticeSource`

When integrating a custom protocol, device, or state machine, implement [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs) using three rules (for the full primitive selection matrix and memory orderings of `SourceCell`, `DownstreamSlot`, and `KeySlot`/`KeyPacing`, see [`../internals/concurrency/synchronization-primitives.md#primitive-selection-matrix`](../internals/concurrency/synchronization-primitives.md#primitive-selection-matrix)):

1. **Keep mutable state in [`SourceCell<T>`](../../euhedral-core/src/generics/source_cell.rs) and the downstream in [`DownstreamSlot`](../../euhedral-core/src/generics/downstream_slot.rs).** Because the lattice serializes `request` and `pull` ([`../internals/crates/euhedral-core/flow-control-and-ingest.md`](../internals/crates/euhedral-core/flow-control-and-ingest.md)), `SourceCell::enter` (or `try_enter`) grants `&mut T` with a single uncontended CAS and zero locks. External control calls (`complete`, `cancel`, configuration reload) write atomics or enqueue onto an [`MpscQueue`](../../euhedral-data-structures/src/queues/queue.rs), and the next `request` or `pull` drains them inside `SourceCell`.
2. **Satisfy demand in `request(demand)` and never rely on `pull` alone.** Accumulate `demand` (saturating at `u64::MAX`; `0` is a no-op) and push up to banked demand via `DownstreamSlot`. In `pull(consumer, stop, demand)`, hand at most `demand` ready frames directly to `consumer`, stopping *before* the first frame matching `stop` (leaving it queued), without touching banked `request` demand.
3. **Move heavy or recurring work into a [`KeySlot`](../../euhedral-core/src/generics/key_slot.rs) frame.** Workers only time `Frame::execute`; work performed directly inside `request` or `pull` is invisible to the worker's batch-sizing and participation models. Do only O(1) bookkeeping inside `request`/`pull`. When OS polls, copies, or scans are due and the `KeySlot` is home, push the key frame from `request` (never hand a key frame out in `pull`, where the worker holds the source claim). `Frame::recycle` returns the key frame home automatically.

## `ControlPlaneLattice` Lifecycle

[`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) manages per-socket shards (`ControlPlaneShard`) and per-core pinned workers (`ControlPlaneFragment`).

```rust,no_run
use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, RunnableFrame};
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

let mut config = LatticeConfig::default();
config.name = "app".into();
let lattice = ControlPlaneLattice::new(config).unwrap();

let sink = QueueIngestSink::new();
lattice.add_upstream(sink.delegate()).unwrap(); // starts shards and pinned workers

let completed = Arc::new(AtomicU64::new(0));
for id in 0..100 {
    let counter = completed.clone();
    let mut frame = RunnableFrame::new(id, Arc::new(move || {
        counter.fetch_add(1, Ordering::Relaxed);
    }));
    frame.header_mut().randomize_hash(id + 1);
    sink.offer(frame.into_box()).unwrap();
}

sink.complete_gracefully();
while !sink.is_complete() || !lattice.is_drained() {
    std::thread::sleep(Duration::from_millis(1));
}
lattice.close();
```

### Lifecycle Rules and Refusals

- **Placement policy before start:** [`ControlPlaneLattice::set_placement_policy`](../../euhedral-core/src/control_plane/lattice.rs) (typically built with [`PlacementPicker::into_policy`](../../euhedral-core/src/control_plane/placement.rs)) must be configured **before** calling `start()` or the first `add_upstream(...)`. Calling it afterward fails with `LatticeError::Running` (or `LatticeError::Closed`). Because the placement callback runs concurrently on every frame push and pull, it is `Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync` and must not lock, allocate, or block.
- **Startup and topology tracking:** The first `add_upstream` (or explicit `start()`) waits up to `LatticeConfig::startup_timeout` (default `60 s`) for all active socket shards to initialize, returning `LatticeError::StartTimedOut` on failure. While running, the lattice follows effective CPU topology changes (such as Linux cgroup `cpuset` updates), draining affected clones up to `shutdown_timeout` (`60 s`) before remapping routes.
- **Clearing caches (`clear`):** `lattice.clear(timeout, f)` pauses ingest, drops all frames currently buffered in worker caches **without running finalizers** (returning the dropped count), runs `f`, and reopens ingest. Pause upstream sources before calling `clear`.
- **Graceful shutdown (`close`):** Complete all sources (`complete_gracefully()`) and wait for `lattice.is_drained()` before calling `lattice.close()`. Dropping `ControlPlaneLattice` invokes `close()` automatically and idempotently, waiting up to `shutdown_timeout`.
