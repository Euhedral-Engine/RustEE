# Retirement, Sticky Faults & Device Reopen

For full callback sequences, shutdown states, and Dekker ordering proofs, see [`docs/euhedral-gpu/04-retirement-and-faults.md`](../../../../docs/euhedral-gpu/04-retirement-and-faults.md) and [`docs/euhedral-gpu/05-concurrency-and-ownership.md`](../../../../docs/euhedral-gpu/05-concurrency-and-ownership.md).

## The Exact-Once Retirement Device-Error Contract (`src/retire/`, `src/cuda/retire.rs`)

Every armed retirement -- on an owned `Stream` (`arm_retirement_into`, `arm_retirement_notify`, `retire_into`, `retire_into_with`) or on a shared `Lane` (`LaneControl::notify_retired` with `RetireSlot`) -- delivers **exactly one** completion carrying `0` on success or a non-zero backend error status when its own stream or context faults. A retirement waiting behind another lane's faulted marker may receive no callback; the caller's health check declares the device dead (`LanePool::declare_dead`) and releases the wait.

### Why `cuStreamAddCallback` Is Mandatory (Never `cuLaunchHostFunc`)

On CUDA, `euhedral-gpu` requires `cuStreamAddCallback` (missing symbol fails load cleanly with `GpuError::Load("libcuda: no cuStreamAddCallback")`) instead of `cuLaunchHostFunc`:
- `cuStreamAddCallback` passes `CUresult status` and is invoked by the driver even when preceding stream or context work faulted.
- `cuLaunchHostFunc` carries no `CUresult` parameter and is silently skipped by the driver on a sticky context error, which would hang callers indefinitely on a GPU fault.

### Callback-Fed `RetirePool` vs. Shared Lane `RetireSlot`

- **Direct `RetirePool<S, T = ()>` ([`src/retire/pool.rs`](../../../../euhedral-gpu/src/retire/pool.rs)):** Thread-safe (`Send + Sync`) pullable `LatticeSource` configured with `RetirePoolSpec::new(lanes)` (`with_readiness`, `with_dead_letters`, `with_chunk_size`, default `DEFAULT_RETIRE_CHUNK_SIZE`) and constructed via `RetirePool::attached`, `RetirePool::unattached`, or `RetirePool::new`.
  - `retire_into` and `retire_into_with` move the owned `Stream` (and optional state `T`) by value into a [`Continuation`](../../../../euhedral-gpu/src/retire/continuation.rs) frame and arm it through `Stream::arm_retirement_notify` (`RetireNotify`). Refusals (foreign stream, closing/completed pool, or arm failure) return `(stream, state, error)` untouched in `Err(RetireError)`.
  - The CUDA driver callback makes zero driver calls, takes zero locks, and never executes or drops lattice frames; it hands the ready frame to the pool for workers to drain via `pull` (honoring the `stop` predicate by keeping the first stopped frame at the head) or `request`.
  - Lifecycle: `complete_gracefully()` refuses new arms and fires `on_complete` once all in-flight continuations drain; `complete()` abandons remaining pending and ready continuations synchronously (forwarding them to the configured `DeadLetterHandle`, where a handler downcasts to `Continuation<S, T>` and calls `take()`) and fires `on_complete` once release completes; `on_complete` refuses duplicate registration untouched (`Err(callback)`).
- **Shared `Lane` `RetireSlot` (`LaneControl::notify_retired`, `SlotNotify`):** The driver callback writes `CUresult` directly into the caller's `Arc<RetireSlot>` (which outlives the lane if dropped early) and returns. `LaneControl::notify_retired` refuses new arms once `Poison` is set.

## Sticky Device `Poison` (`src/lanes/poison.rs`)

Hardware faults (illegal memory access, launch failure, or any unrecoverable event query error) record the first cause into [`Poison`](../../../../euhedral-gpu/src/lanes/poison.rs) (lock-free, `Send + Sync`):
- **Route-independent `Fault` cause:** Normalized to `GpuError::Fault { call: "device work", code, name }` so `confirm_retired` reports `Some(GpuError::Poisoned(cause))` matching `gpu.poisoned()`. Non-sticky driver call errors where the device stays intact report `GpuError::Call`.
- **Fail-fast & non-stranding:** Once poisoned, subsequent submissions fail fast with `Err(GpuError::Poisoned(cause))` and all markers read as reached. Calling `LanePool::declare_dead()` releases waits across all pools sharing the device's `FailureDomain`, reporting `GpuError::DeclaredDead` if no fault cause was recorded. Recovery from a sticky CUDA context fault requires a new OS process.

---

## Five-Step Device Release & Reopen Order

A process can release a GPU completely (`Driver::primary_context_active(ordinal) == false`, zero VRAM held) and reopen a fresh primary context any number of times, because `Driver::shared()` and `Nvrtc::shared()` hold no context and neither `euhedral-memory` nor `euhedral-gpu` caches context-keyed state in statics or TLS. For caller-side lifecycle guidance and GPU pipeline tuning, see [`../../../using/memory-and-gpu/device-lifecycle-and-testing.md`](../../../using/memory-and-gpu/device-lifecycle-and-testing.md) and [`../../../optimizing/gpu-and-memory-transfers.md`](../../../optimizing/gpu-and-memory-transfers.md).

`Device::open` retains the primary context once; the context is destroyed when the last `Arc<Device>` drops:

- **Strong `Arc<Device>` holders (directly or transitively):** `CudaGpu`, `CudaStream`, `CudaQueue` (`Lane`), `LanePool` / `SharedLanes`, `RetirePool` / `WorkPool` / `StageGraph` frames holding pools or streams, `retire_into` continuations in flight, `CudaModule` & `CudaKernel`, `CudaGraph` & `GraphCache`/`SharedGraphCache` entries, `DeviceMemory` / `StreamPool` / `Vmm` / `PinnedHost` / `StreamCopier` / `TexObject`, `Mover` & in-flight `Reaper`/`Moves` tokens, and `DeferredCalls` closures (plus `ControlPlaneLattice` while an attached source remains uncompleted).
- **Non-holders:** `Block` (plain `(addr, size)`), `Marker`, `TensorMap`, `Driver::shared()`, `Nvrtc::shared()`.

### Required Outward-In Teardown Sequence

1. **Drain graphs:** Wait for `StageGraph::live() == 0` before completing or closing downstream targets.
2. **Complete & drop sources, lanes, and pools:** Complete attached `RetirePool` / `WorkPool` / `StageGraph` sources first, then drop their frames, `Mover`, `Stream`s, `SharedLanes`, and `LanePool` (dropping streams waits for trailing device work).
3. **Free blocks & drop memory backends:** Return all device and pinned blocks to their backends, drain any `Reaper`, and drop `PinnedHost`, `DeviceMemory`, `StreamPool`, `Vmm`, and `StreamCopier`.
4. **Drop modules, kernels, graphs, caches & `DeferredCalls`:** Drop kernels, modules, graphs, `GraphCache`/`SharedGraphCache`, `TexObject`s, and complete then drop any lattice-attached `DeferredCalls`.
5. **Drop `CudaGpu` and any remaining `Arc<Device>`:** Releases the primary context on the dropping thread.

### The Permanent Context-Retention Case

Out-of-order drops never crash (they only delay context destruction until the last holder drops), except in one intentional leak-for-safety case where `primary_context_active` stays `true` for the rest of the process:
- An unrun `Continuation` abandoned by `RetirePool::complete()` before its retirement arrived with no `DeadLetterHandle` configured (or whose dead-letter channel refused the letter): `Continuation::drop` intentionally leaks the parcel rather than blocking on unfinished device work on a worker thread, keeping its stream's `Arc<Device>` alive.
