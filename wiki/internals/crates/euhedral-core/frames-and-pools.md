# Frames, Layouts & Frame Pools

[`euhedral-core::frames`](../../../../euhedral-core/src/frames/mod.rs) and [`euhedral-core::impls`](../../../../euhedral-core/src/impls/mod.rs) pack frame headers, virtual dispatch tables, and execution results into thin 8-byte pointers and register-sized returns so steady-state dispatch touches a single L1 cache line and zero heap allocations.

## First-Cache-Line Memory Layout (`FrameHead`, `FrameBox`, `TypedFrame<F>`)

Every heap-allocated frame places a `#[repr(C)] FrameHead` (`40` bytes) at byte offset `0`, immediately followed by the concrete payload `F`:

```text
Byte 0..32   FrameHeader (32 bytes):
               id_hash:       u64 (8B)
               routing_hash:  u64 (8B)
               kill_switch:   Option<Arc<AtomicBool>> (8B niche-optimized NonNull)
               origin_cpu:    u16 (2B, u16::MAX = NO_CPU)
               origin_core:   u16 (2B)
               owner_cpu:     u16 (2B, saved by PlacementMark)
               origin_socket: u8  (1B)
               flags:         u8  (1B: bits 0..2 policy, 2..4 owner_policy, bit 4 policy_marked, bit 5 origin_marked)
Byte 32..40  vtable: &'static FrameVTable (8 bytes)
Byte 40..64  First 24 bytes of concrete frame payload `F` (completing the first 64-byte L1 cache line)
```

- **8-byte thin pointers (`CompactPointer`):** Both `FrameBox` (type-erased) and `TypedFrame<F>` (statically typed, `DerefMut<Target = F>`) are `#[repr(transparent)]` wrappers around `NonNull<FrameHead>`. Because `FrameHead` is at least 8-byte aligned, both implement [`CompactPointer`](../euhedral-data-structures/atomics-and-queues.md), occupying a single 8-byte `PointerSlot` in `ControlPlaneCache`, `QueueIngestSink`, and `FrameManager` (rather than a 16-byte `Box<dyn Frame>` fat pointer plus a tag byte).
- **Zero-allocation downcasting & disjoint borrows:** `FrameVTable` stores `TypeId::of::<F>()`, enabling `FrameBox::downcast::<F>() -> Result<TypedFrame<F>, FrameBox>` in `O(1)` (`IoFrame` completions rely on this), while `TypedFrame::parts_mut(&mut self) -> (&mut FrameHeader, &mut F)` lends disjoint mutable references to header and payload.
- **8-byte register `RawExecResult` (no stack `sret`):** `FrameVTable::execute` returns `#[repr(transparent)] RawExecResult(*mut FailureInner)` instead of `Result<(), FrameError>`:
  - `null_mut()` -> `Ok(())`
  - `ptr::without_provenance_mut(1)` -> `Err(FrameError::Cancelled)`
  - Any other pointer -> `Err(FrameError::Failed(Failure))` (where `Failure(Box<Box<dyn Error + Send + Sync>>)` double-boxes cold errors into an 8-byte thin pointer).
  The hot `Ok(())` return is a single `TEST RAX, RAX` register check, with error encoding/decoding marked `#[cold] #[inline(never)]`.

## `CompactOrigin` and Reversible `PlacementMark`

`CompactOrigin` encodes `Option<CpuInfo>` in `5` bytes (`u16` CPU up to `65,534` with `u16::MAX` = `None`, `u16` core up to `65,535`, `u8` socket up to `255`).

When a lattice configures `set_placement_policy`, [`Placement`](../../../../euhedral-core/src/flow_control/placement.rs) runs before routing or direct pulling and stamps a `CacheLocal` `origin` and `RoutingPolicy` via `FrameHeader::place`. `PlacementMark` saves the frame's prior `owner_cpu` and `owner_policy` inside `FrameHeader` (`ORIGIN_MARKED_BIT`, `POLICY_MARKED_BIT`). Calling public `set_origin` or `set_routing_policy` clears the corresponding mark bit so a subsequent re-placement (`unplace`) restores **only** fields that the placement policy itself wrote, never clobbering owner-assigned locality.

## Executor Lifecycle & Finalizer Matrix

[`AbstractExecutor::run`](../../../../euhedral-core/src/generics/executor.rs) (implemented by [`DefaultExecutor`](../../../../euhedral-core/src/impls/default_executor.rs)) enforces the exact-once finalizer contract on the worker thread that received the frame:

| Condition Before / During Execution | `execute` Called? | Finalizer Invoked | Notes |
|---|---|---|---|
| `!frame.is_alive()` (`kill_switch` is `true` before `execute`) | **No** | `do_finally(frame)` | Liveness is checked **once** before `execute`. Inside `do_finally`, check `header().is_alive()` to distinguish skipped/killed frames from completed ones; long `execute` bodies check `header.is_alive()` cooperatively. |
| `execute` returns `Ok(())` | Yes | `do_finally(frame)` | Timed by `metrics::time_execute` on metered workers (`execute` only, excluding `do_finally`). |
| `execute` returns `Err(FrameError::Cancelled)` | Yes | `do_finally(frame)` | Treated as early cooperative stop rather than error. |
| `execute` returns `Err(FrameError::Failed(err))` | Yes | `do_finally_with_error(frame, Failed(err))` | Carries the failure to downstream/responder error handlers. |
| `execute` unwinds with a panic | Yes | `do_finally_with_error(frame, Failed(panic_msg))` | Caught via `catch_unwind`, logged with `log::error!`, and converted to `FrameError::Failed`. |
| Finalizer itself panics | -- | Caught & logged; frame allocation is dropped | Worker thread survives. |
| Never run: queued in `QueueIngestSink` on `clear`/drop, `SingleUseSource::complete`, `PipelineRunner` | **No** | `do_finally_with_error(frame, Cancelled)` | Sink cleanup finishes every unrun frame. |
| Never run: unroutable edge/vertex, retired `ControlPlaneCache`, unattached/completed `LatticeHotSource::accept` | **No** | `do_finally_with_error(frame, Failed(...))` | Hop cannot deliver. |
| Never run: sitting in worker's `ControlPlaneCache` during `ControlPlaneLattice::clear` or forced clone close | **No** | **None** (dropped directly) | Complete sources and await `is_drained()` before closing or clearing if finalizers must run. |

## `FrameManager`, `Recycler`, and the `FrameFactory::replace` Rule

- **[`FrameManager<I, F>`](../../../../euhedral-core/src/impls/frame_manager.rs):** Single-owner (`&mut self` on checkout) pool backed by a bounded `PointerMpscQueue<TypedFrame<F>>` (`8,192` capacity by default). Any worker thread can return a finished frame through its cloned `Recycler<F>` (`Frame::recycle` default drops unpooled frames; pooled frames call `recycler.recycle_owned(frame)`, dropping excess frames cleanly if the pool is full or dropped).
- **Sticky-unordered behavior of `FrameFactory::replace` ([`impls/frame_factory.rs`](../../../../euhedral-core/src/impls/frame_factory.rs)):** `FrameFactory` holds a single fixed `id_hash`. When `FrameFactory::replace` reinitializes a recycled frame, it checks `was_parallel = !frame.header().is_ordered()` *before* reinitializing and re-calls `randomize_hash` if the frame was previously unordered. Consequently:
  - Use `FrameFactory` when all frames from that `FrameManager` share one ordering mode (all ordered or all unordered).
  - When a single `FrameManager` serves **mixed ordered and unordered streams** (as in `euhedral-net`'s `HttpFrame<C>` pool), check frames out directly via `FrameManager::get()` (bypassing `FrameFactory::replace`) and explicitly overwrite `*frame.header_mut() = FrameHeader::with_kill_switch(id_hash, kill_switch)` on every checkout, calling `randomize_hash` only when `!ordered`.

## Stock Frames & `PipelineFrame`

`frames/` ships `RunnableFrame`, `CallbackFrame`, `ArrayFrame`, `CollectionFrame`, `DummyFrame` (used by `first_touch`), `BenchmarkFrame`, and [`PipelineFrame`](../../../../euhedral-core/src/frames/pipeline.rs). A `PipelineFrame` steps a typed input through multi-stage closures by re-offering `self` from `do_finally` after each stage: `fan_out` stages call `randomize_hash` so chains execute concurrently across cores, while `fan_in` stages call `reset_hash()` so chains serialize in order on the pipeline's `id_hash`, concluding with `Status::{Success, Filtered, Cancelled, Failed}`.

`PipelineFrame` is a type alias for `StepFrame<PipelineStepper<I, C>>`, where `C` is the chain of stages. [`StepFrame`](../../../../euhedral-core/src/frames/step.rs) owns the stepping lifecycle once: `execute` runs `Stepper::execute_step`, and `do_finally` asks `Stepper::next_step(header)`. `Advance { routing_hash, placement }` rewrites the routing hash in place, and the routing policy and origin when `placement` is `Some` (`PipelineStepper` passes `Some` only into a routed stage and the stage after it, and `None` otherwise, which leaves a placement policy's marks alone) and re-offers the same frame to the stepper's sink; a refusing sink returns it untouched and the frame finishes in core (`Stepper::abandoned`). `Park(parker)` hands the frame to `Stepper::park`. `Finish` gives the terminal value to `Stepper::take_terminal`, resets the stepper and recycles the frame, then runs `Stepper::after_recycle`. A dead frame is finished the same way in core, with `Stepper::abandoned(false)`: `next_step` is never asked, so it does no forward work.

A chain allocates nothing per stage once it is pooled. Its routing hashes are derived on advance from one seed and the id hash (only the first stage's hash is saved, to restore it on reset), and its stages are a nested `ChainStep` chain, each holding its function and its value as an `Option<T>` inline: a stage takes its input from the step before it, and `reset` empties them all. The runner's `OutcomeSlot` and completion are held by the `PipelineStepper` itself. `euhedral-core/tests/pipeline_alloc.rs` counts allocations over many chains through a warm `PipelineRunner`.
