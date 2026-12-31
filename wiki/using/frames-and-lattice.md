# Frames, Sources, and the Lattice

Applications build on [`euhedral-core`](../../euhedral-core/src/lib.rs) by implementing [`Frame`](../../euhedral-core/src/frames/mod.rs) (or using stock frames), feeding them through an [`IngestSink`](../../euhedral-core/src/ingest/mod.rs) or custom [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs), and running them on a [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs).

## Frame Lifecycle and Routing

Every frame pairs a payload implementing [`Frame`](../../euhedral-core/src/frames/mod.rs) with a [`FrameHeader`](../../euhedral-core/src/frames/base/header.rs) inside a `FrameBox` (or `TypedFrame<F>` before type erasure).

### Header Configuration

| Operation | Effect |
|---|---|
| `FrameHeader::new(id_hash)` | Creates an always-alive, **ordered** header (`routing_hash == id_hash`, `RoutingPolicy::Anywhere`, `origin == None`). |
| `FrameHeader::with_kill_switch(id_hash, switch)` | Attaches a shared `Arc<AtomicBool>` kill switch. Calling `header.kill()` marks every frame that shares the switch dead. |
| `header.randomize_hash(seed)` | Makes the frame **unordered** (`routing_hash != id_hash`) so workers spread and steal it. `reset_hash()` restores ordered mode. |
| `header.set_origin(cpu_info)` + `header.set_routing_policy(policy)` | Binds execution relative to `origin` (`Option<CpuInfo>` from [`Topology`](../../euhedral-hardware-utils/src/topology/mod.rs) or [`affinity::current_cpu_info`](../../euhedral-hardware-utils/src/affinity/mod.rs)). Without an `origin`, any `RoutingPolicy` behaves as `Anywhere`. |

`RoutingPolicy` ([`euhedral-core/src/flow_control/mod.rs`](../../euhedral-core/src/flow_control/mod.rs)) has three levels:
- `Anywhere` (default): any socket and core.
- `SocketLocal`: restricts execution to CPUs on `origin.socket`. If that socket is inactive, the frame runs anywhere.
- `CacheLocal`: restricts execution to the physical core of `origin` (an SMT sibling may take unordered frames). If that core is inactive, the frame goes to another core on the same socket.

### Execution and Finalization Outcomes

Every frame is finalized exactly once, as follows:

| Condition | `execute` Called? | Finalizer Invoked |
|---|---|---|
| `!header.is_alive()` when worker pops frame | No | `do_finally(frame)` (`do_finally` must check `is_alive()` if it distinguishes cancellation from success) |
| `execute` returns `Ok(())` or `Err(FrameError::Cancelled)` | Yes | `do_finally(frame)` |
| `execute` returns `Err(FrameError::Failed(_))` or panics | Yes | `do_finally_with_error(frame, FrameError::Failed(...))` (panic message captured and logged) |
| Queued frame canceled by `QueueIngestSink::{clear, drop}`, `SingleUseSource::complete`, or `PipelineRunner::complete` | No | `do_finally_with_error(frame, FrameError::Cancelled)` |
| Frame reaches a closed or unattached `LatticeEdge`, a `LatticeVertex` with no route, or a `LatticeHotSource` with no receiver | No | `do_finally_with_error(frame, FrameError::Failed(...))` |
| `WorkPool` offer after `complete()` | No | None -- the frame is handed back to the caller untouched |
| Frame buffered when `ControlPlaneLattice::clear` or close runs | No | **None** -- frame is dropped in place |

Finalizers receive `TypedFrame<Self>` by value. Chaining frames into a dynamic dataflow graph means mutating `frame` inside `do_finally` and offering `frame.into_box()` to the next sink. By default, both finalizers call `Frame::recycle`, which returns a pooled frame to its [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs).

### Frame Pooling (`FrameManager` and `FrameFactory`)

Allocate frames through a single-owner [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) backed by a [`FrameFactory`](../../euhedral-core/src/impls/frame_factory.rs) to reuse them. Checkout needs `&mut self`; `recycle` is safe from any worker thread. The default capacity is `8192` frames; frames recycled beyond it are dropped.

`FrameFactory` re-randomizes a recycled frame that was ever unordered. When one `FrameManager` serves both ordered and unordered streams, check out with `FrameManager::get()`, overwrite the header with `FrameHeader::new(...)` (or `with_kill_switch`), and call `randomize_hash` only for unordered streams.

Stock frames in [`euhedral-core::frames`](../../euhedral-core/src/frames/mod.rs) cover common cases without custom types: `RunnableFrame`, `OnceFrame`, `CallbackFrame`, `ArrayFrame`, `CollectionFrame`, `PipelineFrame`, `DummyFrame`, and `BenchmarkFrame`.

The executor catches and logs an unwinding panic in either finalizer and continues with later work.
See [Finalizer Panics](execution-model.md#finalizer-panics) for cleanup, direct calls and shutdown.

## Feeding Work into the Lattice

Ready-made sources in [`euhedral-core::ingest`](../../euhedral-core/src/ingest/mod.rs) implement [`IngestSink`](../../euhedral-core/src/ingest/mod.rs). Pass `sink.delegate()` to `ControlPlaneLattice::add_upstream`.

| Source Type | Producer Threading | Ordering & Refusal Contract | Shutdown Methods |
|---|---|---|---|
| [`QueueIngestSink`](../../euhedral-core/src/ingest/queue.rs) | Any thread (`offer`, `offer_seeded`, `offer_to`) | FIFO within each partition. Returns `Err(frame)` once completed. | `complete_gracefully()` drains queued frames then detaches; `complete()` detaches immediately (leaving queued frames until `clear()` or drop); `clear()` cancels queued frames with `FrameError::Cancelled`. |
| [`ArrayIngestSink`](../../euhedral-core/src/ingest/array.rs) | Fixed batch at construction | Slice order; completes when the last frame is taken. | `complete()` |
| [`SingleUseSource`](../../euhedral-core/src/ingest/single_use.rs) | Single frame at construction | One frame, taken once; `complete()` and a take never both win. | `complete()` cancels the frame if not yet taken. |
| [`PipelineRunner`](../../euhedral-core/src/ingest/pipeline_runner.rs) | `&mut self` (`run`, `submit`) | Typed multi-stage [`PipelineFrame`](../../euhedral-core/src/frames/pipeline.rs): `.fan_out(...)` stages randomize routing hashes for parallel execution; `.fan_in(...)` stages restore the chain's `id_hash` for ordered execution; `.fan_out_routed(policy, ...)` gives a stage a `RoutingPolicy`. Returns `Err(AdmissionClosed(input))` once closed; `submit` returns a non-blocking [`OutcomeSlot`](../../euhedral-core/src/ingest/pipeline_runner.rs) (`Success`, `Filtered`, `Cancelled`, `Failed`). | `complete_gracefully()` closes admission and waits for in-flight chains; `complete()` kills active chains. |
| [`LatticeHotSource`](../../euhedral-core/src/flow_control/hot_source.rs) | Any thread (`accept`) | Unbounded push without waiting for demand. Never returns `Err`: frames pushed with no receiver or after `complete()` immediately run `do_finally_with_error`. | `complete()` |

Any `LatticeSource` can also run synchronously on the calling thread without a lattice by attaching an executor terminal: `Arc::new(DefaultExecutor::new()).input(sink.delegate())`.

## Writing a Custom `LatticeSource`

Implement [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs) with three rules. The lattice lets one thread at a time into `request` and `pull`.

1. **Keep mutable state in [`SourceCell<T>`](../../euhedral-core/src/generics/source_cell.rs) and the downstream in [`DownstreamSlot`](../../euhedral-core/src/generics/downstream_slot.rs).** `SourceCell::enter` (or `try_enter`) gives `&mut T` with no lock. Control calls (`complete`, `cancel`, reload) from other threads set a flag or enqueue onto an [`MpscQueue`](../../euhedral-data-structures/src/queues/queue.rs) that the next `request` or `pull` applies.
2. **Satisfy demand in `request(demand)`; never rely on `pull` alone.** `0` is a no-op and demand saturates at `u64::MAX`. In `pull(consumer, stop, demand)`, hand at most `demand` ready frames to `consumer`, stopping before the first frame matching `stop`.
3. **Keep `request` and `pull` short.** Do only small bookkeeping there. Put heavy or recurring work in a [`KeySlot`](../../euhedral-core/src/generics/key_slot.rs) frame so workers can time it. Push that frame from `request`; never hand it out in `pull`.

## `ControlPlaneLattice` Lifecycle

[`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) runs frames on one pinned worker per effective CPU.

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
lattice.add_upstream(sink.delegate()).unwrap(); // starts the workers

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
while !sink.is_complete() {
    std::thread::sleep(Duration::from_millis(1));
}
lattice.close_gracefully(Duration::from_secs(10)).wait();
```

### Lifecycle Rules and Refusals

- **Placement policy before start:** [`ControlPlaneLattice::set_placement_policy`](../../euhedral-core/src/control_plane/lattice.rs) (typically built with [`PlacementPicker::into_policy`](../../euhedral-core/src/control_plane/placement.rs)) must be configured **before** calling `start()` or the first `add_upstream(...)`. Calling it afterward fails with `LatticeError::Running` (or `LatticeError::Closed`). The callback is `Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync` and must not lock or block.
- **Startup and topology tracking:** The first `add_upstream` (or explicit `start()`) waits up to `LatticeConfig::startup_timeout` (default `60 s`) for the workers, and returns `LatticeError::StartTimedOut` on failure. While running, the lattice follows CPU changes such as cgroup `cpuset` updates; it waits up to `shutdown_timeout` (`60 s`) for affected work to drain.
- **Clearing caches (`clear`):** `lattice.clear(timeout, f)` pauses ingest, drops all buffered frames **without running finalizers** (returning the count), runs `f`, and reopens ingest. Pause upstream sources before calling `clear`.
- **Closing (`close`, `close_gracefully`):** Both return a `CloseHandle` at once, from any thread, a lattice worker included, and both stop ingest at once. `close()` is instant and best effort: it waits neither for held routes nor for workers, frames still queued are dropped with no lifecycle call, and a worker still inside a frame finishes that call on its own (it may run a frame it had already taken). `close_gracefully(bound)` first waits up to `bound` for the lattice to drain, then closes the same way; `bound` is the only deadline, and `shutdown_timeout` plays no part in a close. Sources still attached are not completed. A repeat call, or a `close()` during a graceful wait, returns a handle on the same shutdown and ends the wait. `handle.wait()` blocks until the shutdown has finished and `handle.is_finished()` asks without blocking; a `CloneableObject::update` must not call `wait()`. The handle is `Clone`, `Send` and `Sync`. Dropping `ControlPlaneLattice` starts a hard close unless one is already running (a graceful close keeps its bound), and does not wait. For a clean end, complete the sources (`complete_gracefully()`) first, then `close_gracefully(bound).wait()`.
