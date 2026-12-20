# Backends, CUDA Driver & `DeferredCalls`

## `Backend`, `Reaper`, `FakePinnedHost`, and `IoMemory` Wrappers

- **[`Backend`](../../../../euhedral-memory/src/backend.rs) & [`Reaper`](../../../../euhedral-memory/src/backend.rs):** `Backend` allocates and frees raw `Block { addr, size }` regions (`Allocation` pairs a `Block`, `Arc<dyn Backend>`, and `Claim`). Because freeing memory while a GPU stream still reads/writes it corrupts memory, callers push `(Allocation, Box<dyn Retired>)` onto `Reaper` (`push` never waits). `Reaper::reap()` claims its single-consumer queue via try-claim (a second concurrent caller returns `0` immediately), frees the contiguous retired prefix on the calling worker, and stops at the first unretired entry (preserving stream FIFO order with zero temporary `Vec` allocations).
- **`HostMemory` ([`src/host.rs`](../../../../euhedral-memory/src/host.rs)):** `probe_host_memory()` queries effective physical/cgroup memory limits and availability via `euhedral-hardware-utils` without imposing a hardcoded reserve policy.
- **`FakePinnedHost` ([`src/fake.rs`](../../../../euhedral-memory/src/fake.rs), feature `fake`):** Real-host-memory test double using power-of-two size classes (`PINNED_MIN_CLASS = 64 KiB`), tracking live/held/peak bytes, enforcing optional capacity caps and OOM fault injection, and panicking on mismatched free address/size.
- **`IoMemory`, `HostSlotLease`, & `HostAllocation` ([`src/io.rs`](../../../../euhedral-memory/src/io.rs)):** Defines `unsafe trait IoMemory` (implemented unconditionally for `Vec<u8>`, `HostSlotLease`, and `HostAllocation`) and validates host pointer residency at entry so direct host DMA and I/O engines can read into or write from pinned host arenas with zero copies and leak safely on transport fault.

---

## Runtime-Loaded CUDA `Driver`, Primary Context `Device`, and Backends (`src/cuda/`)

Under feature `cuda`, [`src/loader.rs`](../../../../euhedral-memory/src/loader.rs) dynamically loads `libcuda.so.1` (Linux) or `nvcuda.dll` (Windows) at run time with **zero** build-time CUDA toolkit or linker dependencies:

- **One `Driver` and one primary context per GPU (`src/cuda/mod.rs`):**
  - `Driver::shared()` loads the driver table once for the process and exposes `Driver::symbol` so callers can resolve additional CUDA 13+ entry points against the **exact same** library handle.
  - `Driver::primary_context_active(ordinal)` queries `cuDevicePrimaryCtxGetState` without retaining or creating a context -- the authoritative test for complete context teardown.
  - `Device::open(ordinal)` calls `cuDevicePrimaryCtxRetain`, and `Device::drop` calls `cuDevicePrimaryCtxRelease`: the primary context lives iff at least one `Arc<Device>` exists in the process. `Device::enter(&self)` pushes/sets the primary context on the calling thread for a driver call.
- **Four CUDA `Backend` implementations ([`src/cuda/backends.rs`](../../../../euhedral-memory/src/cuda/backends.rs)):**
  1. **`DeviceMemory`:** `cuMemAlloc` / `cuMemFree`. Synchronous context-stalling free; intended for session-lived arenas or routed through `DeferredCalls`.
  2. **`StreamPool`:** `cuMemAllocAsync` / `cuMemFreeAsync` on a non-blocking stream pool (`MEMPOOL_ATTR_RELEASE_THRESHOLD`); safe on per-frame paths without stalling peer streams.
  3. **`Vmm`:** CUDA Virtual Memory Management (`cuMemCreate`, `cuMemAddressReserve`, `cuMemMap`, `cuMemSetAccess`, unmap/destroy, non-stalling) with cross-API shareable handle export (`MEM_HANDLE_TYPE_SHAREABLE`: POSIX fd on Linux, Win32 NT `HANDLE` with 48-byte `OBJECT_ATTRIBUTES` on Windows) and `Device::import_fd` for Vulkan/external interop.
  4. **`PinnedHost`:** Page-locked host memory (`cuMemHostAlloc`) cached lazily by power-of-two size class (`>= 64 KiB`) in a preallocated, lock-free `SizeClassPool` up to a byte limit (`max(machine_ram / 256, 64 MiB)` by default). Releases within the cap push onto the class's LIFO pool (`0` driver calls); releases exceeding the cap push onto an unbounded overflow `MpscQueue` (drained under a single-consumer `SourceCell`) freed only on `PinnedHost::trim()` or `Drop`.
- **`StreamCopier` ([`src/cuda/copier.rs`](../../../../euhedral-memory/src/cuda/copier.rs)):** Async CUDA stream copies (`cuMemcpy{HtoD,DtoH,DtoD}Async` and 2D pitched copies) recycling a fixed ring of `CUevent` handles through a lock-free `FreeIndexStack`.

---

## `DeferredCalls`: Avoiding Context-Wide CUDA Driver Stalls (`src/deferred.rs`)

### CUDA Driver Stall Categories

On NVIDIA's CUDA driver, four calls synchronize running kernels across the primary context and block **every other thread's `cuEventRecord`** (marker recording) on unrelated streams for the duration of the longest running kernel:

| Driver Call Category | Examples | Stalls Other Streams' `cuEventRecord`? | Required Placement |
|---|---|---|---|
| **Context-wide kernel barrier** | `cuMemFree`, `cuMemFreeHost`, `cuMemHostUnregister`, `cuModuleLoadDataEx` | **Yes** (waits for all running kernels on context) | Queue on `DeferredCalls` (drain when `LanePool::idle`), or run before kernels launch. |
| **Driver-lock duration hold** | `cuMemHostAlloc`, `cuMemHostRegister` | Holds driver lock for its own page-pinning duration | Allocate at build/plan time in bounded pieces (`PinnedHost` pools reuse them). |
| **Caller-only wait** | `cuModuleUnload`, `cuCtxSynchronize` | Waits on calling thread (`cuModuleUnload` also deferred when attached) | Cold stop path or `DeferredCalls`. |
| **Non-stalling** | `cuMemAlloc`, `cuMemAllocAsync`/`cuMemFreeAsync`, VMM map/unmap, stream/event/graph/tex create & destroy, `cuMemGetInfo` | **No** | Safe beside active streams. |

Because the stall is inside the CUDA context rather than on the calling OS thread, offloading `cuMemFree` to a background thread **does not prevent stalling active GPU lanes**. The call must wait until `LanePool::idle()` reports zero work in flight across all lanes (for caller-facing `DeferredCalls` tuning and context teardown order, see [`../../../optimizing/gpu-and-memory-transfers.md`](../../../optimizing/gpu-and-memory-transfers.md) and [`../../../using/memory-and-gpu/device-lifecycle-and-testing.md`](../../../using/memory-and-gpu/device-lifecycle-and-testing.md)).

### `DeferredCalls` Architecture & Invariants

`Device::attach_deferral(&deferred)` stores a `WeakDeferral` on `Device`, and `DeferredCalls` stores `OnceLock<Weak<LanePool>>`, avoiding `Arc` cycles (queued closures hold strong `Arc<Device>` until executed, while dropping the owner's `Arc<DeferredCalls>` drains everything synchronously):

1. **Single-consumer `SourceCell<Drain>`, `DownstreamSlot::fast_receiver()`, & blocking key frame:** `DeviceMemory::free`, `PinnedHost::trim`, `Imported::drop`, and caller-deferred driver calls (such as module unloads) call `defer(place, bytes, fn) -> Ticket`, incrementing `queued` *before* offering onto the `MpscQueue`. Neither `defer` nor `drain_soon` ever pushes a frame; `pull` always returns `0`, and `request` pushes through `DownstreamSlot::fast_receiver()`.
2. **When `DeferredCalls::request` pushes its drain key frame:** Only when `queued > completed`, `!frame_out`, `demand > 0`, and **any** of:
   - The attached `LanePool` is completely idle (`LanePool::idle()`),
   - Queued `Place::Device` bytes reach `Bounds::max_bytes` (`512 MiB` default),
   - Oldest queued call age reaches `Bounds::max_age` (`1 s` default), or
   - `drain_soon()` was requested.
   **Downstream attachment requirement:** `DeferredCalls` must be attached via `ControlPlaneLattice::add_upstream` (a vertex whose workers repeatedly visit `request`), **never** to a standalone `DefaultExecutor::input` terminal (which calls `request(u64::MAX)` once and never visits again, stranding later deferred frees!).
3. **OOM synchronous ticket drain (`run_through(ticket)`):** When `DeviceMemory`, `PinnedHost`, `Vmm::alloc_vmm`, or `StreamPool` receives `CUDA_ERROR_OUT_OF_MEMORY` (`2`), it snapshots a `Ticket`, calls `run_through(ticket)` to drain queued frees through that ticket on the calling thread, and retries the allocation once. Because `queued` increments *before* `MpscQueue::offer` publishes its slot, `run_through` waits until any concurrently publishing producer finishes offering through `ticket`. A thread-local `DRAINING: Cell<bool>` guard makes `run_through` return `false` immediately if invoked reentrantly from inside a deferred callback, preventing self-deadlock.
4. **Panic & teardown safety:** Each deferred closure runs inside `catch_unwind` (incrementing `panicked()` on unwind and continuing the drain). `stop()` causes subsequent `defer` calls to execute immediately on the caller, and `DeferredCalls::drop` synchronously executes every remaining queued call so unmappings/frees are never skipped.
