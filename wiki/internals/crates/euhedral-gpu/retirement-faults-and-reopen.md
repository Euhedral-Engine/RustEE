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
  - **1 ms cross-lane fault probe:** If lane B awaits a marker from lane A and lane A faults, lane B's stream callback might stall behind the faulted wait. When `poll_retired()` finds its queue empty while retirements are outstanding, it performs at most one non-blocking event query per millisecond: a context fault poisons the device, and `poll_retired()` synthesizes `POISONED_STATUS` for all outstanding owned retirements (dropping any late post-poison arrivals; an unexpected arrival when zero retirements are armed poisons the device with `Invalid`).
  - **`retire_into` / `retire_into_with`:** Moves the `Stream` by value into the `Completions` registration (`Stream::poll_retired`) and hands `(stream, ticket)` back to the continuation frame closure (refusing upfront if `outstanding_tickets() > 0` so a listener-free ticket never mismatches).
- **Shared `Lane` `RetireSlot`:** Has no per-stream host queue or poison sweep; its `cuStreamAddCallback` writes `CUresult` directly into the caller's `Arc<RetireSlot>` (outliving the lane if dropped early) and hands a parked frame to the graph's work pool, and `LaneControl::notify_retired` refuses new arms once `Poison` is set.

## Sticky Device `Poison` (`src/poison.rs`)

Hardware faults (illegal memory access, launch failure, or any event query error other than `CUDA_ERROR_NOT_READY`) record the first fault into `Poison` (`SetOnce`-style atomic):
- **Route-independent `Fault` cause:** Whether discovered first by a `cuStreamAddCallback` status or by a marker/poll event query, the recorded cause is normalized to `Fault { call: "device work", code, name }` so `confirm_retired` always returns `Some(GpuError::Poisoned(cause))` with `cause == gpu.poisoned().unwrap()`. Non-sticky call errors that leave the context intact return `GpuError::Call` instead.
- **Fail-fast & non-stranding:** Once poisoned, all subsequent submissions fail fast with `Err(GpuError::Poisoned(cause))`, and **every marker reads as reached** so no `Completions::after_marker` continuation is stranded. Recovery requires starting a new OS process.
- **Submitter drop leak guard:** Dropping a `Stream` waits for in-flight device work and callbacks (**always drop submitters in the owning source's cold stop path, never inside a frame!**). If that wait fails due to a sticky fault or lost context while armed retirements remain outstanding, `Drop` intentionally leaks one `Arc` to the stream's shared queue allocation so a straggling driver callback never writes into freed memory.

---

## Complete Six-Step Device Release & Reopen Order

A process can release a GPU completely (`Driver::primary_context_active(ordinal) == false`, zero VRAM held) and reopen a fresh primary context any number of times (`tests/cuda_reopen.rs`, `tests/fake_reopen.rs`), because `Driver::shared()` and `Nvrtc::shared()` hold no context and neither `euhedral-memory` nor `euhedral-gpu` caches context-keyed state in statics or TLS. For caller-side lifecycle guidance and GPU pipeline tuning, see [`../../../using/memory-and-gpu/device-lifecycle-and-testing.md`](../../../using/memory-and-gpu/device-lifecycle-and-testing.md) and [`../../../optimizing/gpu-and-memory-transfers.md`](../../../optimizing/gpu-and-memory-transfers.md).

`Device::open` calls `cuDevicePrimaryCtxRetain` once; the context is destroyed when and only when the **last `Arc<Device>`** drops:

- **Strong `Arc<Device>` holders (directly or transitively):** `CudaGpu`, every `CudaStream` and `CudaQueue` (`Lane`), `LanePool` / `SharedLanes`, `LaneSource` & `LaneIntakes`, `retire_into` continuations, `StageGraph` frames holding pools/streams, `CudaModule` & `CudaKernel`, `CudaGraph` & `GraphCache`/`SharedGraphCache` entries, `DeviceMemory` / `StreamPool` / `Vmm` / `PinnedHost` / `StreamCopier` / `TexObject` (which hold `Arc<Device>` directly and can outlive `CudaGpu`!), `Mover` & in-flight `EventRetired`/`MarkerRetired` tokens in `Reaper`/`Moves`, and unexecuted closures in `DeferredCalls` (plus `ControlPlaneLattice` while a `LaneSource` or `DeferredCalls` remains uncompleted!).
- **Non-holders:** `Completions` (`Weak<LanePool>`), `Block` (plain `(addr, size)`), `Marker`, `Driver::shared()`, `Nvrtc::shared()`.

### Required Outward-In Teardown Sequence

1. **Drain pending marker registrations:** Poll/run `Completions` until `completions.pending() == 0` (and `stage_graph.live() == 0`).
2. **Complete `Completions`:** Call `completions.complete()`.
3. **Complete & drop lanes and pools:** For lattice-attached `LaneSource`s, call `source.complete()` first (detaching from the lattice) and then drop `LaneSource`s, `LaneIntakes`, `Mover`, `Stream`s, `SharedLanes`, and `LanePool` (dropping streams synchronizes their device work).
4. **Free blocks & drop memory backends:** Return all device/pinned blocks to their backends, drain any `Reaper`, and drop `PinnedHost` (frees cached pinned pools), `DeviceMemory`, `StreamPool`, `Vmm`, and `StreamCopier`.
5. **Drop modules, kernels, graphs, caches & `DeferredCalls`:** Complete any lattice-attached `DeferredCalls`, then drop kernels, modules, graphs, `GraphCache`/`SharedGraphCache`, and `DeferredCalls` (whose `Drop` executes remaining queued driver frees/unloads).
6. **Drop `CudaGpu` and any remaining `Arc<Device>`:** Destroys the primary context on the dropping thread.

### The Two Permanent Context-Retention Cases

Out-of-order drops never crash (they merely delay context destruction until the last stray holder drops), **except** in two deliberate leak-for-safety cases where `primary_context_active` remains `true` for the rest of the process:
1. A `Stream` dropped after a sticky device fault with unconfirmed retirements still outstanding (leaks its shared queue `Arc` -> `CudaGpu` -> `Arc<Device>`).
2. A `Completions` marker registration abandoned after its `Weak<LanePool>` died (`leaked_unreached` `mem::forget`s the frame; if that frame owned a `Stream`, `Module`, backend, or `SharedLanes` whose `queues` view died early, its `Arc<Device>` never drops). Following step 1 -> step 2 -> step 3 prevents this completely.
