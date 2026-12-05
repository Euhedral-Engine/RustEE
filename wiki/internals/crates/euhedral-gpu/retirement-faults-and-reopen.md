# Retirement, Sticky Faults & Device Reopen

## The Exact-Once Retirement Device-Error Contract (`src/retire.rs`, `src/cuda/retire.rs`)

Every armed retirement -- whether on an owned `Stream` (`notify_retired`, `arm_retirement`, `retire_into`) or on a shared `Lane` (`LaneControl::notify_retired` with `RetireSlot`) -- must deliver **exactly one** callback or completion carrying `0` on success or a non-zero backend error status on a stream/context fault, **never hanging unanswered**.

### Why `cuStreamAddCallback` Is Mandatory (Never `cuLaunchHostFunc`)

On CUDA, `euhedral-gpu` deliberately requires and uses `cuStreamAddCallback` (exported by every CUDA 13 driver; missing symbol fails backend load cleanly with `GpuError::Load("libcuda: no cuStreamAddCallback")`) instead of `cuLaunchHostFunc`:
- `cuStreamAddCallback` receives `(CUstream, CUresult status, void *userData)` and is invoked by the driver **even when preceding stream or context work faulted**, delivering the fault status directly.
- By contrast, `cuLaunchHostFunc` carries **no `CUresult` parameter** and is **silently skipped by the CUDA driver when a context enters a sticky error state**. Replacing `cuStreamAddCallback` with `cuLaunchHostFunc` without building an independent host fault-sweep answering every armed queue and `RetireCell` will hang callers forever on any GPU fault!

### Owned Stream MPSC Retirement Queue vs. Shared `RetireSlot`

- **Owned `Stream` retirement queue:** Each stream owns one unbounded `MpscQueue` (`euhedral-data-structures`) pre-seeded with pooled chunks (`ChunkPool`) sized for `UNPOLLED_RETIREMENTS` (`252`) statuses.
  - **Inside the CUDA driver callback:** Pushes the `i32` status onto `Producer<i32, Multi>` and returns immediately -- **zero driver calls** (forbidden by CUDA inside stream callbacks), **zero locks**, **zero frees**, **zero listener touches**, and **zero heap allocations** while `< 252` statuses wait unpolled (`tests/cuda_alloc.rs` verifies `0` allocations across `5,600` retirements).
  - **Implicit FIFO numbering:** Because stream callbacks fire strictly in enqueue order, no sequence number is transmitted; the `n`-th status popped by `poll_retired()` (called inside the owning `LatticeSource`'s serialized `request`/`pull`) matches the `n`-th entry in the owner's `PlainQueue`.
  - **No fault probe:** a retirement that waits behind another lane's faulted marker may get no callback, and the stream does not look for that. The caller's health check queries the queues and declares the device dead; once the device is poisoned, `poll_retired()` synthesizes `POISONED_STATUS` for all outstanding owned retirements (dropping any late post-poison arrivals; an unexpected arrival when zero retirements are armed poisons the device with `Invalid`).
  - **`retire_into` / `retire_into_with`:** Moves the `Stream` by value into a continuation frame that waits in a `RetirePool` (a `WorkPool`) on `Wait::Stream` at the stream's lane and the marker issued by the arm. The driver callback only marks a `RetireSlot` arrived; the frame is ready once `LanePool::retired(slot)` says so (arrived, or the device declared dead), then runs on a worker and calls `then(stream, ticket, &pool)`. Every refusal (another lane pool's stream, a completed pool, `outstanding_tickets() > 0`) is checked before arming and hands the stream and state back. The frame holds the pool weakly; a frame that never ran is given up through its own drop to the dead-letter handler, or dropped. A ticket from a slot with no status (declared dead) carries `POISONED_STATUS`, which `confirm_retired` reports as `GpuError::DeclaredDead` when no cause was recorded.
- **Shared `Lane` `RetireSlot`:** Has no per-stream host queue or poison sweep; a frame waiting for its slot (a stage graph's, or a `retire_into` continuation) is released when the device is declared dead (`LanePool::declare_dead`, the device's failure domain (`FailureDomain`)); its `cuStreamAddCallback` writes `CUresult` directly into the caller's `Arc<RetireSlot>` (outliving the lane if dropped early) (the waiting frame sits in a work pool; the slot is a plain status cell holding no frame), and `LaneControl::notify_retired` refuses new arms once `Poison` is set.

## Sticky Device `Poison` (`src/poison.rs`)

Hardware faults (illegal memory access, launch failure, or any event query error other than `CUDA_ERROR_NOT_READY`) record the first fault into `Poison` (`SetOnce`-style atomic):
- **Route-independent `Fault` cause:** Whether discovered first by a `cuStreamAddCallback` status or by a marker/poll event query, the recorded cause is normalized to `Fault { call: "device work", code, name }` so `confirm_retired` always returns `Some(GpuError::Poisoned(cause))` with `cause == gpu.poisoned().unwrap()`. Non-sticky call errors that leave the context intact return `GpuError::Call` instead.
- **Fail-fast & non-stranding:** Once poisoned, all subsequent submissions fail fast with `Err(GpuError::Poisoned(cause))`, and **every marker reads as reached** so no frame waiting on a marker is stranded. Recovery requires starting a new OS process.
- **Submitter drop leak guard:** Dropping a `Stream` waits for in-flight device work and callbacks (**always drop submitters in the owning source's cold stop path, never inside a frame!**). If that wait fails due to a sticky fault or lost context while armed retirements remain outstanding, `Drop` intentionally leaks one `Arc` to the stream's shared queue allocation so a straggling driver callback never writes into freed memory.

---

## Complete Six-Step Device Release & Reopen Order

A process can release a GPU completely (`Driver::primary_context_active(ordinal) == false`, zero VRAM held) and reopen a fresh primary context any number of times (`tests/cuda_reopen.rs`, `tests/fake_reopen.rs`), because `Driver::shared()` and `Nvrtc::shared()` hold no context and neither `euhedral-memory` nor `euhedral-gpu` caches context-keyed state in statics or TLS. For caller-side lifecycle guidance and GPU pipeline tuning, see [`../../../using/memory-and-gpu/device-lifecycle-and-testing.md`](../../../using/memory-and-gpu/device-lifecycle-and-testing.md) and [`../../../optimizing/gpu-and-memory-transfers.md`](../../../optimizing/gpu-and-memory-transfers.md).

`Device::open` calls `cuDevicePrimaryCtxRetain` once; the context is destroyed when and only when the **last `Arc<Device>`** drops:

- **Strong `Arc<Device>` holders (directly or transitively):** `CudaGpu`, every `CudaStream` and `CudaQueue` (`Lane`), `LanePool` / `SharedLanes`, a work pool's frames that hold a pool, `retire_into` continuations, `StageGraph` frames holding pools/streams, `CudaModule` & `CudaKernel`, `CudaGraph` & `GraphCache`/`SharedGraphCache` entries, `DeviceMemory` / `StreamPool` / `Vmm` / `PinnedHost` / `StreamCopier` / `TexObject` (which hold `Arc<Device>` directly and can outlive `CudaGpu`!), `Mover` & in-flight `EventRetired`/`MarkerRetired` tokens in `Reaper`/`Moves`, and unexecuted closures in `DeferredCalls` (plus `ControlPlaneLattice` while a `DeferredCalls` remains uncompleted!).
- **Non-holders:** `Block` (plain `(addr, size)`), `Marker`, `Driver::shared()`, `Nvrtc::shared()`.

### Required Outward-In Teardown Sequence

1. **Drain the graphs:** Wait for `stage_graph.live() == 0` before completing or closing anything it publishes into.
2. **Complete & drop lanes and pools:** For a lattice-attached work pool, complete it first (detaching from the lattice) and then drop the pool and its frames, `Mover`, `Stream`s, `SharedLanes`, and `LanePool` (dropping streams synchronizes their device work).
3. **Free blocks & drop memory backends:** Return all device/pinned blocks to their backends, drain any `Reaper`, and drop `PinnedHost` (frees cached pinned pools), `DeviceMemory`, `StreamPool`, `Vmm`, and `StreamCopier`.
4. **Drop modules, kernels, graphs, caches & `DeferredCalls`:** Complete any lattice-attached `DeferredCalls`, then drop kernels, modules, graphs, `GraphCache`/`SharedGraphCache`, and `DeferredCalls` (whose `Drop` executes remaining queued driver frees/unloads).
5. **Drop `CudaGpu` and any remaining `Arc<Device>`:** Destroys the primary context on the dropping thread.

### The Permanent Context-Retention Case

Out-of-order drops never crash (they merely delay context destruction until the last stray holder drops), **except** in one deliberate leak-for-safety case where `primary_context_active` remains `true` for the rest of the process:
1. A `Stream` dropped after a sticky device fault with unconfirmed retirements still outstanding (leaks its shared queue `Arc` -> `CudaGpu` -> `Arc<Device>`).
