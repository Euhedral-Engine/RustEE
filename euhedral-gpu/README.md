# euhedral-gpu

Asynchronous, backend-neutral GPU access for the RustEE control plane. A lattice worker can:
- submit kernels and copies to a stream without waiting for the device;
- order work across streams on the device with markers;
- receive device retirements as lattice frames;
- load kernels at run time from source or from a prebuilt image;
- record a recurring sequence of submissions once and replay it through a graph cache.

**Documentation.** See [`../wiki/using/memory-and-gpu/INDEX.md`](../wiki/using/memory-and-gpu/INDEX.md) for application usage and teardown contracts, [`../docs/euhedral-gpu/README.md`](../docs/euhedral-gpu/README.md) for architecture and concurrency guides, and [`../wiki/internals/crates/euhedral-gpu/INDEX.md`](../wiki/internals/crates/euhedral-gpu/INDEX.md) for contributor reference.

`euhedral-gpu` sits at Layer 6 alongside [`euhedral-io`](../euhedral-io/README.md) and builds on [`euhedral-core`](../euhedral-core/README.md), [`euhedral-graph`](../euhedral-graph/README.md), [`euhedral-memory`](../euhedral-memory/README.md), [`euhedral-data-structures`](../euhedral-data-structures/README.md), and [`euhedral-hashing`](../euhedral-hashing/README.md).

## Modules and thread safety

Public types from the backend-neutral subsystem modules (`api`, `lanes`, `event_pool`, `graph_cache`, `retire`) and the crate-root support items are re-exported at the crate root (`euhedral_gpu::*`). Feature-gated backend types live under `euhedral_gpu::cuda` (feature `cuda`), `euhedral_gpu::vulkan` (feature `vulkan`), and `euhedral_gpu::fake` (feature `fake`) rather than at the crate root.

| Module or export group | Main types | Thread safety |
|---|---|---|
| [`api`](src/api/mod.rs) | `Gpu`, `Stream`, `Lane`, `LaneEnqueue`, `LaneStream`, `Enqueue`, `Module`, `Kernel`, `Sequence`, `Graph`, `RetireTicket` (`new`), `RawStream` (`new`), `DeviceAttributes`, `StreamOptions`, `StreamPriority`, `CompileOptions`, `KernelOptions`, `Rerecorded`, `over_shared_limit`, `validate_occupancy_block_threads`, `check_pitched`. | `Gpu`, `Lane`, `Module`, `Kernel`: `Send + Sync`. `Stream`, `Graph`: `Send` (`&mut self`, single-owner). `RawStream`: `!Send + !Sync`. |
| [`lanes`](src/lanes/mod.rs) | `open_shared_lanes`, `SharedLanes`, `SubmitGate`, `SharedSubmitGuard`, `ExclusiveSubmitGuard`, `Poison`, `Span`, `SpanBook`, `GraphHold`, `Kept` (`lanes::kept`). | `SharedLanes`, `SubmitGate`, `Poison`: `Send + Sync`. `GraphHold`, `Kept`, `SpanBook`: single-owner (`&mut self`, not thread safe). |
| [`event_pool`](src/event_pool/mod.rs) | `EventPool` (`event_pool::pool`), `EventQuery`, `SlotReservation`, `EventPin`. | `Send + Sync`. |
| [`graph_cache`](src/graph_cache/mod.rs) | `GraphCache` (`owned`), `SharedGraphCache` (`shared`), `EvictionPolicy`, `LruEviction` (`eviction::lru`), `LfuEviction` (`eviction::lfu`), `CacheCore`, `KeyStates`, `GraphBody`, `GraphStats`, `Ran`. | `SharedGraphCache`: `Send + Sync` (requires `K: Send`, `E: Send`). `GraphCache`, `CacheCore`, `KeyStates`, `LruEviction`, `LfuEviction`: single-owner (`&mut self`, not thread safe). |
| [`retire`](src/retire/mod.rs) | `RetirePool`, `RetirePoolSpec`, `RetireNotify`, `SlotNotify`, `retire_into`, `retire_into_with`, `Continuation`, `Parcel`, `RetireError`, `Retirements`. | `RetirePool`, `RetirePoolSpec`, `RetireNotify`, `SlotNotify`: `Send + Sync`. `Continuation`: `Send + !Sync`. `Retirements`: single-owner (`&mut self`, not thread safe). |
| [`args`](src/args.rs), [`error`](src/error.rs), [`shape`](src/shape.rs), [`module_cache`](src/module_cache.rs), [`tensor_map`](src/tensor_map.rs) (also re-exported at root) | `OnceFrame` (re-exported from `euhedral-core`); `KernelArg`, `Args`, `Launch`, `Dim3`; `GpuError`; `Fingerprint`, `ShapeHasher`, `CopyKind`; `ModuleCache`, `CacheKey`, `KeyMaterial`, `cache_key`; `TensorMap`, `TiledMap`, `MapDataType`, `Interleave`, `Swizzle`, `L2Promotion`, `OobFill` (with `code()` helpers; `TensorMap::tiled` requires feature `cuda`). | `OnceFrame`, `Args`, `Launch`, `Dim3`, `GpuError`, `Fingerprint`, `CopyKind`, `TensorMap`, `TiledMap`, `ModuleCache`: `Send + Sync` (`ModuleCache` does blocking disk I/O on setup paths). `ShapeHasher`: single-owner (`&mut self`, not thread safe). |
| [`cuda::texture`](src/cuda/texture.rs) (feature `cuda`) | `TexObject`, `View`, `Address`, `Filter`, `Format`. | `TexObject`: `Send + Sync`. |
| [`fake`](src/fake/mod.rs) (feature `fake`) | `FakeGpu`, `FakeContext`, `FakeStream`, `FakeQueue`, `FakeModule`, `FakeKernel`, `FakeGraph`, `FakeCaller`, plus submodules `enqueue`, `graph`, `lane`, `module`, `stream`. | `FakeGpu`, `FakeContext`, `FakeQueue`, `FakeModule`, `FakeKernel`: `Send + Sync`. `FakeStream`: `Send + !Sync`. `FakeGraph`: single-owner (`&mut self`, not thread safe). |
| [`cuda`](src/cuda/mod.rs) (feature `cuda`) | `CudaGpu`, `CudaStream`, `CudaQueue`, `CudaModule`, `CudaKernel`, `CudaGraph`, `Nvrtc` (`nvrtc::{pick_target, pick_arch_specific_target, Candidate, candidates}`), `is_fault`, `FAULT_CALL`, `classify`, `from_cuda`, plus submodules `enqueue`, `fns`, `graph`, `lane`, `launch`, `module`, `nvrtc`, `retire`, `stream`, `tensor_map`, `texture`. | `CudaGpu`, `CudaQueue`, `CudaModule`, `CudaKernel`, `Nvrtc`: `Send + Sync`. `CudaStream`, `CudaGraph`: `Send + !Sync`. |
| [`vulkan`](src/vulkan/mod.rs) (feature `vulkan`) | `VulkanGpu`, `VulkanGpuOptions`, `VulkanStream`, `VulkanQueue`, `VulkanEnqueue`, `VulkanLaneEnqueue`, `VulkanModule`, `VulkanKernel`, `VulkanKernelOptions`, `VulkanArgsMode`, `VulkanSpecializationEntry`, `SPIRV_MAGIC`, `validate_spirv`, `parse_compute_entry_points`, `VulkanGraph`, `VulkanSequence`, `VulkanSeqEnqueue`, `MemoryBarrier`, `record_barrier`, `RetireQueue`, `PendingRetire`, `RetireTarget`, `CopyBackProducer`, `CopyBackQueue`, `CopyBackSource`, `CopyBackChunk`, `PendingCopyBack`, `FillPatternLut`, `MemsetPlan`, `MemsetSpan`, `plan_memset`, `is_fault`, `FAULT_CALL`, `classify`, `from_vulkan`, `vk`, plus submodules `barrier`, `device`, `error`, `graph`, `module`, `retire`, `stream`, `transfer`. | `VulkanGpu`, `VulkanQueue`, `RetireQueue`, `CopyBackQueue`, `FillPatternLut`, `MemoryBarrier`, `VulkanModule`, `VulkanKernel`, `VulkanKernelOptions`, `VulkanArgsMode`, `VulkanSpecializationEntry`: `Send + Sync`. `VulkanStream`, `VulkanGraph`, `VulkanSequence`, `VulkanSeqEnqueue`, `CopyBackProducer`: `Send + !Sync`. |

The fake backend offers `FakeLibraryCall` for testing external library submissions. Bind live device ranges with
`FakeGpu::buffer`, then enqueue the call on an owned stream or shared lane. The stepped action can read its named
inputs, write its named outputs, or report a device fault. Keep every bound allocation live until the call retires.
Calls are reusable and thread safe. They support direct submission only.

## Configurable defaults and thresholds

Configurable settings have documented defaults that callers can override at construction; out-of-range settings return `Err(GpuError::Invalid(_))` (or clamp to a minimum where noted). Fixed thresholds are marked below:

| Setting or constant | Default / value | What it controls |
|---|---|---|
| `StreamOptions::markers` | `256` | Configurable: reusable marker slots per stream (`>= 1`). `mark()` and `submit_marked*` return `Err(GpuError::Busy)` when full. |
| `StreamOptions::priority` | `StreamPriority::Normal` | Configurable: device scheduling priority (`Normal` or `High`). |
| `StreamOptions::spans` | `16` | Configurable: reusable timed-span slots per owned stream (`0` disables timed spans). |
| `DEFAULT_GRAPHS` | `128` | Configurable: maximum cached graphs in `GraphCache` / instances in `SharedGraphCache` (capacities below `1` clamp to `1`). |
| `GraphCache` / `SharedGraphCache` eviction | `LruEviction<K>` | Configurable: default eviction policy; swap with `LfuEviction<K>` or any custom `EvictionPolicy<K>`. |
| `DEFAULT_FAILED_AGE_OUT_USES` | `1024` | Configurable: completed uses in `SharedGraphCache` before failed-recording or unrecordable marks age out (`>= 1`, `0` refused with `Err(GpuError::Invalid(_))`). |
| `MAX_FAILED_RECORDINGS` | `3` | Fixed constant threshold: consecutive capture failures before `SharedGraphCache` marks a key unrecordable. |
| `DEFAULT_RETIRE_CHUNK_SIZE` | `256` (`64` under Miri) | Configurable: frame chunk size in `RetirePoolSpec::with_chunk_size` (`>= 1`, rounded up to a power of two). |
| `DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE` | `8` | Configurable (feature `vulkan`): primary command buffers preallocated per opened lane in `VulkanGpuOptions::initial_command_buffers_per_lane` (`>= 1`). |

## Streams, shared lanes, and markers

- **Owned `Stream` (`gpu.open_lanes` / `gpu.open_lanes_at`):** Returns a shared `LanePool` (read-only `Timeline` query side) and one single-owner `Stream` per lane (`Send + !Sync`). All enqueuing, marking, span, and retirement calls take `&mut self`, so re-entering a stream from inside `submit` does not compile.
  - Enqueue operations (`launch`, copies, `memset`) are `unsafe fn`s because the device reads and writes raw addresses until the work retires. `LaneEnqueue::barrier()` inserts an explicit memory barrier between operations in one submission (no-op on CUDA and `FakeGpu`; `vkCmdPipelineBarrier2` on Vulkan).
  - `Enqueue::keep` retains host values on an owned stream until the next retirement armed after the submission is confirmed via `confirm_retired`.
  - An owned `Stream` cannot be reopened on an existing lane once opened or dropped. Whenever multiple workers, sessions, or overlapping runtimes need to submit to the same lane, use `open_shared_lanes`. A CUDA owned stream's `Stream::shared()` handle supports timeline queries throughout its lifetime.
  - Dropping an owned CUDA `Stream` waits for its device work and armed callbacks; drop it on a shutdown path, never inside a lattice frame. Dropping a `VulkanStream` or `VulkanQueue` does not block on the device; callers retire submitted work before dropping the last `Arc<VulkanGpu>` and `Arc<VulkanDevice>`.
- **Shared `Lane` (`open_shared_lanes`):** Returns a `Send + Sync` handle (`SharedLanes { pool, queues }`) whose typed lanes any worker submits to through `&self` (`submit`, `submit_marked`, `submit_marked_after`, `submit_held`, `mark`, and `LaneControl`).
  - `submit_marked` and `submit_marked_after(waits, f)` validate all `waits` and reserve a marker before enqueuing any waits or calling `f`. Returning `Err(GpuError::Invalid)` or `Err(GpuError::Busy)` leaves the lane untouched.
  - `LaneStream::raw_stream()` lends a `!Send` `RawStream<'_, R>` for external GPU library calls inside a submission closure.
  - **Non-reentrancy rule:** Inside `submit_marked_after` with non-empty `waits`, or after calling `raw_stream()` on a shared lane, do not re-enter the same lane before the closure returns. When using `SharedGraphCache` with cross-lane waits, call `submit_marked` (empty waits) and pass `waits` to `SharedGraphCache::run_after`.
  - Shared lanes keep no host buffers; pass a `GraphHold` to `submit_held` / `replay_on` / `SharedGraphCache::run*` and drop or `release()` it once the work retires.
- **Cross-stream markers (`mark` and `await_marker`):** `mark()` records a marker after work submitted so far; `Stream::await_marker`, `Lane::submit_marked_after`, and `LaneControl::await_marker` enqueue a device-side event wait (`cuStreamWaitEvent` on CUDA) without waiting on the host.
  - Streams accept markers only from lanes opened in the same `open_lanes`, `open_lanes_at`, or `open_shared_lanes` call, returning `Err(GpuError::Invalid)` (`ControlError::Invalid` on `LaneControl`) for markers from other pools or foreign timelines (such as a host-advanced `Timeline` with no GPU event).
  - **Foreign or host-advanced timelines:** wait on the host before submitting -- in `StageGraph`, use `EdgeKind::Completion` (waits on `Timeline::completed()` before running the downstream stage) rather than `EdgeKind::Submission` with `await_marker`.
  - **External GPU libraries:** open that stream in the same `open_lanes`, `open_lanes_at`, or `open_shared_lanes` call and lend it to the library via `LaneStream::raw_stream()`.
- **Reusable `EventPool`:** Public, thread safe (`Send + Sync`), lock-free pool of marker slots for custom backends (`EventPool::new`, `reserve`, `SlotReservation::record`, `cancel`, `scan`, `pin`, `issued`, `done`).
- **`SubmitGate`:** Public, thread safe (`Send + Sync`), writer-prioritized shared/exclusive atomic gate (`enter_shared`, `try_enter_shared`, `enter_exclusive`, `try_enter_exclusive`).

## Retirement and graceful shutdown

Submitting work never means completion, and `euhedral-gpu` provides no blocking host wait on a `Marker` by design. When freeing memory or releasing host resources after queued submissions, use the non-blocking teardown path -- arm a `RetireSlot` via `LaneControl::notify_retired` or retire through `RetirePool` (with `complete_gracefully` and `on_complete` when draining a pool) -- so resources are released once the queued work completes without blocking a host thread or synchronizing the whole device context:

- **`RetirePool<S, T = ()>` (`Send + Sync`, `LatticeSource`):** Configured via `RetirePoolSpec::new(lanes)` (`with_readiness`, `with_dead_letters`, `with_chunk_size`) and built with `RetirePool::attached(&lattice, spec)`, `RetirePool::unattached(spec)`, or `RetirePool::new(lanes)`.
- **`retire_into` / `retire_into_with`:** Thread safe. Moves an owned `Stream` (and optional caller state `T`) into a continuation frame delivered through `pool` once the device work retires or the lane pool is declared dead. Refuses foreign streams, closing/completed pools, or failed arming by returning `(stream, state, error)` untouched in `Err(RetireError)`.
- **Inside the continuation:** `then(stream, [state,] ticket, &pool)` runs on a lattice worker (never on the driver callback thread). Call `stream.confirm_retired(ticket)` to release kept values and inspect any `GpuError` (`None` on success, `Some(GpuError::Poisoned(cause))` on sticky fault, `Some(GpuError::DeclaredDead)` when released by `declare_dead` with no recorded cause, `Some(GpuError::Call { .. })` for non-sticky errors). Hand `stream` onward (into another `retire_into` or back to its owner) instead of dropping it on a worker.
- **Shutdown and `on_complete`:**
  - `pool.complete_gracefully()` stops admitting new `retire_into` calls, lets already-armed retirements finish normally through `pull` and `request`, and fires `on_complete` once the last in-flight continuation finishes.
  - `pool.complete()` stops immediately, abandons remaining pending and ready continuations (forwarding them to the configured `DeadLetterHandle`, where a handler downcasts to `Continuation<S, T>` and calls `take()` to recover `(stream, state)`), and fires `on_complete` once abandonment completes.
  - `pool.on_complete(callback)` registers a one-shot completion hook (fires immediately if already complete; refuses a second registration by returning `Err(callback)` untouched).
- **Shared-lane retirement:** `LaneControl::notify_retired(&slot)` writes completion status into an `Arc<RetireSlot>` (`SlotNotify` wraps `Arc<RetireSlot>` as a `RetireNotify`). `Stream::arm_retirement_into(&slot)` and `Stream::arm_retirement_notify(notify)` provide lower-level arming on owned streams.
- **Sticky faults (`Poison`) and `declare_dead`:** A device fault poisons the device (`gpu.poisoned()`): subsequent submissions fail fast with `Err(GpuError::Poisoned(cause))` and all markers read as reached. Callers run a health check (such as `RetirePoolSpec::with_readiness`) that polls `Timeline::completed()` and calls `LanePool::declare_dead()` when poisoned to release any waits blocked behind another lane's faulted marker. Sticky CUDA context faults require a new OS process.

```rust
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_gpu::fake::{FakeGpu, FakeModule};
use euhedral_gpu::{
    Args, CompileOptions, Enqueue, Gpu, LaneEnqueue, Launch, Module, RetirePool, RetirePoolSpec,
    Stream, StreamOptions, retire_into,
};

#[derive(Default)]
struct Inbox(Mutex<Vec<FrameBox>>);
impl LatticeTerminal for Inbox {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}
impl LatticeReceiver for Inbox {
    fn push(&self, frame: FrameBox) {
        self.0.lock().unwrap().push(frame);
    }
    fn on_complete(&self) {}
    fn on_error(&self, _: Failure) {}
}

let gpu = FakeGpu::new();
gpu.define("add1", |memory, _launch, args| {
    let word = memory.bytes_mut(args.read::<u64>(0).unwrap(), 4)?;
    let value = u32::from_le_bytes(word.try_into().unwrap()) + 1;
    word.copy_from_slice(&value.to_le_bytes());
    Ok(())
});
let module = FakeModule::from_source(&gpu, "// source", &CompileOptions::default()).unwrap();
let add1 = module.kernel("add1").unwrap();
let (lanes, mut streams) = gpu
    .open_lanes(&["compute", "copy"], StreamOptions::default())
    .unwrap();
let buffer = gpu.alloc(4);
let mut out = [0u8; 4];

streams[0]
    .submit(|q| {
        // SAFETY: `buffer` is a live 4-byte device allocation used only here.
        unsafe { q.launch(&add1, Launch::linear(1, 1), &Args::new().device(buffer)) }
    })
    .unwrap();
let done = streams[0].mark().unwrap();
streams[1].await_marker(done).unwrap();
streams[1]
    .submit(|q| {
        // SAFETY: `out` remains live until the retirement below is confirmed.
        unsafe { q.copy_to_host(out.as_mut_ptr(), buffer, 4) }
    })
    .unwrap();

let pool = RetirePool::unattached(RetirePoolSpec::new(lanes.clone())).unwrap();
let finished = Arc::new(AtomicBool::new(false));
assert!(
    pool.on_complete({
        let finished = finished.clone();
        Box::new(move || finished.store(true, Ordering::Release))
    })
    .is_ok()
);

let inbox = Arc::new(Inbox::default());
pool.clone().add_downstream(inbox.clone());

let returned = Arc::new(Mutex::new(None));
let copy_lane = streams.remove(1);
retire_into(copy_lane, &pool, None, {
    let returned = returned.clone();
    move |mut stream, ticket, _pool| {
        let failure = stream.confirm_retired(ticket);
        *returned.lock().unwrap() = Some((failure, stream));
    }
})
.unwrap_or_else(|e| panic!("{}", e.error));

// Begin graceful shutdown while the retirement is still in flight.
pool.complete_gracefully();
assert!(pool.is_closing());
assert!(!finished.load(Ordering::Acquire));

// Step the fake device and deliver the ready continuation.
gpu.run_until_idle();
pool.request(u64::MAX);
for frame in std::mem::take(&mut *inbox.0.lock().unwrap()) {
    DefaultExecutor::new().run(frame);
}

assert!(finished.load(Ordering::Acquire));
assert!(pool.is_complete());
let (failure, copy_lane) = returned.lock().unwrap().take().expect("continuation ran");
assert_eq!(failure, None);
assert_eq!(u32::from_le_bytes(out), 1);
drop(copy_lane);
```

## Kernels, arguments, textures, and device attributes

- **Loading modules (`Module::from_source` / `Module::from_image`):** Loading blocks (compilation, disk cache I/O, driver load), so run it during setup rather than per item.
  - `from_source` compiles CUDA C with runtime-loaded NVRTC. Linux search order: `CompileOptions::compiler`, `EUHEDRAL_NVRTC`, dynamic linker default, `$CUDA_HOME/lib64`, `$CUDA_PATH/lib64`, `/usr/local/cuda/lib64`, `/usr/local/cuda-*/lib64`. Windows search order: `CompileOptions::compiler`, `EUHEDRAL_NVRTC`, `nvrtc64_130_0.dll` / `nvrtc64_120_0.dll` on absolute `PATH` entries (never the working directory), then `bin\x64` and `bin` under `%CUDA_HOME%` and `%CUDA_PATH%`.
  - `CompileOptions::arch_specific = true` requests architecture-specific machine code (`sm_XYa`) with no fallback, returning an error naming the architecture if NVRTC lacks it. Set `CompileOptions::cache_dir` (or use `ModuleCache`) to cache compiled images on disk.
  - `from_image` loads prebuilt PTX, cubin, or fatbin without NVRTC on CUDA, or precompiled SPIR-V on Vulkan (`VulkanModule::from_source` returns `Err(GpuError::Invalid)`).
- **Kernels and arguments:** Declare entry points `extern "C"` on CUDA (or `GLCompute` `OpEntryPoint` in SPIR-V on Vulkan) and look them up with `Module::kernel(name)`, `Module::kernel_with(name, KernelOptions { max_dynamic_shared_bytes })`, or `VulkanModule::kernel_vulkan(name, &VulkanKernelOptions)`. Pack parameters with `Args::new().device(addr).arg(scalar)` (inspect packed zero-padded bytes via `Args::bytes()`); mismatched or oversized arguments fail with `Err(GpuError::Args)` before launch. Query `Kernel::occupancy(block_threads, dynamic_shared_bytes)` and `Kernel::local_bytes_per_thread()` at planning time.
- **Textures and TMA descriptors:** `cuda::texture::TexObject` wraps pitched 2D device memory; `TensorMap::tiled` encodes 128-byte TMA descriptors for compute capability 9.0+ (`TensorMap::fake` under feature `fake`); `Launch::programmatic` enables programmatic dependent launches on compute capability 9.0+.
- **Device attributes:** `Gpu::attributes()` returns `DeviceAttributes` (`multiprocessors`, `max_shared_memory_per_block_optin`, `max_threads_per_multiprocessor`, plus `max_resident_threads()`) with no driver call.

## Recurring sequences and graph caches

- **Direct `Graph` API:** `Gpu::record` runs a `Sequence` closure once for real and captures it; `Gpu::fingerprint` computes its shape hash without touching the device; `Gpu::update` patches launch arguments (returning `Err(GpuError::ShapeChanged)` unchanged on any shape difference); `Gpu::rerecord` re-captures (`Rerecorded::Updated` or `Rerecorded::Instantiated`); `Graph::replay` / `Graph::replay_on` launches the executable. Host buffers read by recorded copies must be pinned memory retained with `Enqueue::keep` (or `GraphHold` on shared lanes) until every replay retires.
- **`GraphCache<G, K, E = LruEviction<K>>`:** Single-owner cache (`&mut self`, not thread safe) for an owned `Stream`. Evicted and `retain`-removed graphs wait in a stale list until `free_stale()` drops them after retirement.
- **`SharedGraphCache<G, K, E = LruEviction<K>>`:** Thread-safe (`Send + Sync`) cache for shared lanes. Records on second sighting (or immediately via `warm`), runs `run_after(gpu, lane, waits, key, body, hold)` behind cross-lane waits, marks keys failing capture `MAX_FAILED_RECORDINGS` times (or requesting `raw_stream()`) unrecordable until `failed_age_out_uses` uses elapse, and supports `set_replay_as_recorded(true)` when `K` uniquely determines every argument and shape.
- **Pluggable eviction (`EvictionPolicy<K>`):** Both caches default to `LruEviction<K>`. Pass `LfuEviction<K>` or a custom `EvictionPolicy<K>` to `with_eviction`, `with_capacity_and_eviction`, or `SharedGraphCache::with_capacity_age_out_and_eviction`. These constructors reserve policy storage for the full cache capacity and return any reservation failure.

```rust
use std::collections::{TryReserveError, VecDeque};

use euhedral_gpu::fake::FakeGpu;
use euhedral_gpu::{
    EvictionPolicy, GraphCache, LfuEviction, SharedGraphCache,
};

// Built-in LFU policy (evicts least frequently used, breaking ties by least recently used).
let lfu_owned = GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(
    32,
    LfuEviction::new(),
)
.unwrap();
let lfu_shared = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_age_out_and_eviction(
    32,
    256,
    LfuEviction::new(),
)
.unwrap();
assert_eq!(lfu_owned.capacity(), 32);
assert_eq!(lfu_shared.capacity(), 32);

// Custom EvictionPolicy: simple FIFO over unpinned slots.
#[derive(Default)]
struct FifoEviction {
    order: VecDeque<usize>,
}

impl<K> EvictionPolicy<K> for FifoEviction {
    fn reserve_slots(&mut self, capacity: usize) -> Result<(), TryReserveError> {
        self.order.try_reserve(capacity.saturating_sub(self.order.len()))
    }

    fn on_insert(&mut self, slot: usize, _key: &K) {
        self.order.push_back(slot);
    }
    fn on_hit(&mut self, _slot: usize, _key: &K) {}
    fn on_pin(&mut self, slot: usize) {
        self.order.retain(|&s| s != slot);
    }
    fn on_unpin(&mut self, slot: usize) {
        self.order.push_back(slot);
    }
    fn on_remove(&mut self, slot: usize) {
        self.order.retain(|&s| s != slot);
    }
    fn evict_victim(&mut self) -> Option<usize> {
        self.order.pop_front()
    }
}

let custom_shared =
    SharedGraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(16, FifoEviction::default())
        .unwrap();
assert_eq!(custom_shared.capacity(), 16);
```

## Lanes under an ordered work pool

`open_shared_lanes` opens a device's streams as a typed `SharedLanes` pool so any worker can submit through `Lane::submit_marked_after`. Pair it with an ordered `euhedral_graph::WorkPool` (`WorkPoolSpec::with_ordered`) with one partition per lane to order frame submissions; a frame that receives `Err(GpuError::Busy)` leaves nothing on the lane and hands itself back to its caller to re-offer. Thread safe: any thread offers frames and any worker runs them.

```rust,no_run
use std::sync::{Arc, Mutex};
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::impls::FrameFactory;
use euhedral_gpu::fake::{FakeGpu, FakeStream};
use euhedral_gpu::{GpuError, Lane, LaneEnqueue, Stream, StreamOptions, open_shared_lanes};
use euhedral_graph::{Clock, Deferrable, LaneId, LanePool, Wait, WorkPool, WorkPoolSpec};

type FakeLane = <FakeStream as Stream>::Lane;

struct Fill {
    lanes: Arc<LanePool<FakeLane>>,
    at: u64,
    busy: Arc<Mutex<Vec<u64>>>,
}

impl Frame for Fill {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let at = self.at;
        // SAFETY: `at` is a live 4-byte device allocation owned by this frame.
        let submitted = self
            .lanes
            .lane(LaneId(0))
            .unwrap()
            .submit_marked_after(&[], |q| unsafe { q.memset(at, 7, 4) });
        match submitted {
            Ok(_) => Ok(()),
            Err(GpuError::Busy) => {
                self.busy.lock().unwrap().push(at);
                Ok(())
            }
            Err(e) => Err(FrameError::failed(e.to_string())),
        }
    }
}

impl Deferrable for Fill {
    fn wait(&self) -> Option<Wait> {
        None
    }
    fn is_ready(&self, _now: Instant) -> bool {
        true
    }
}

let gpu = FakeGpu::new();
let word = gpu.alloc(4);
let lanes = open_shared_lanes(&gpu, &[("compute", StreamOptions::default())]).unwrap();
let spec = WorkPoolSpec::new(1, 1, Clock::wall(), |_recycler| {
    FrameFactory::without_origin(
        |_, fill: Fill| TypedFrame::new(FrameHeader::new(0), fill),
        |fill, frame| **frame = fill,
    )
})
.with_ordered()
.with_readiness(|_partition, _limit, _release| {});
let work = WorkPool::unattached(spec).unwrap();
let busy = Arc::new(Mutex::new(Vec::new()));
let fill = Fill { lanes: lanes.pool.clone(), at: word, busy: busy.clone() };
assert!(work.offer(0, work.take_frame(fill)).is_ok());
```

## Releasing and re-opening a device

A process can release a CUDA device completely (`Driver::primary_context_active(ordinal)` reports `false`) and reopen it cleanly any number of times by dropping strong `Arc<Device>` holders outward-in:

1. Complete attached sources (`RetirePool`, `WorkPool`, `StageGraph`).
2. Drop streams, shared lanes, `LanePool` / `SharedLanes`, `Mover`, and frames holding them (dropping streams waits for trailing work).
3. Return leased device and pinned blocks to their backends, then drop `PinnedHost`, `DeviceMemory`, `StreamPool`, `Vmm`, `StreamCopier`, and `TexObject`.
4. Drop kernels, modules, graphs, graph caches, and complete then drop any attached `DeferredCalls`.
5. Drop `CudaGpu` and any remaining `Arc<Device>`.

`Block`, `Marker`, `TensorMap`, `Driver::shared()`, and `Nvrtc::shared()` do not hold the context. The one case that retains the context for the process lifetime is an unrun `Continuation` whose stream was intentionally leaked because `RetirePool::complete()` stranded it before retirement arrived without a dead-letter handle (or its dead-letter channel refused the letter).

## Vulkan backend

Under feature `vulkan`, `euhedral_gpu::vulkan` provides a dynamically loaded Vulkan 1.2+ compute and transfer backend (`VulkanGpu`, `VulkanStream`, `VulkanQueue`, `VulkanModule`, `VulkanKernel`, `VulkanGraph`) with no build-time Vulkan SDK link dependency. See [`../docs/euhedral-gpu/06-vulkan-backend.md`](../docs/euhedral-gpu/06-vulkan-backend.md) for architecture and lifecycle diagrams.

- **Non-serializing submissions and explicit barriers:** Consecutive launches, transfers, and fills within one submission can overlap on the device with no automatic barriers. Call `q.barrier()` (or `q.memory_barrier(MemoryBarrier::...)` for stage/access-scoped synchronization2 barriers) wherever a later operation depends on a prior write.
- **Non-blocking retirement polling:** `VulkanGpu` issues no blocking waits on the device. Poll completions via `VulkanGpu::poll_retirements()` (thread safe and non-blocking, intended for `RetirePoolSpec::with_readiness`) to advance `Timeline::completed()`, complete unpinned device-to-host copies before retirement visibility, deliver `RetireSlot` / `RetireNotify` continuations, and reclaim deferred resources.
- **SPIR-V modules and kernel arguments:** Load precompiled SPIR-V via `VulkanModule::from_image` (`from_source` returns `Err(GpuError::Invalid)`) and build compute pipelines via `kernel` or `kernel_vulkan` (`VulkanKernelOptions` for `VulkanArgsMode::{PushConstants, IndirectBuffer}`, `local_size` validation, and specialization constants).
- **Thread safety and teardown:** `VulkanGpu`, `VulkanQueue`, `VulkanModule`, `VulkanKernel`, `RetireQueue`, `CopyBackQueue`, `FillPatternLut`, and `MemoryBarrier` are `Send + Sync`; `VulkanStream`, `VulkanGraph`, `VulkanSequence`, and `VulkanSeqEnqueue` are `Send + !Sync`. `VulkanQueue` submissions are non-reentrant on the same lane. Dropping `VulkanStream`, `VulkanQueue`, `VulkanGraph`, `VulkanModule`, or `VulkanKernel` while work is in flight never blocks on the device; retire submitted work before dropping the last `Arc<VulkanGpu>` and `Arc<VulkanDevice>`.

## Fake device for deterministic tests

Under feature `fake`, `FakeGpu` and `FakeContext` provide a wall-clock-free stepped device (`step`, `run_until_idle`) with residency tracking (`bytes_held`, `peak_bytes`, `free_bytes`, `free_sized`, `set_capacity`), failure injection (`fail_allocs`, `fail_module_loads`), kernel attributes (`define_with_local_bytes`, `set_kernel_occupancy`, `set_attributes`), context hold simulation (`FakeContext::hold`), and submission-time call logs (`FakeGpu::label_caller`, `calls`, `memory_log`).

## Features

| Feature | What it adds |
|---|---|
| `fake` | `FakeGpu` and `FakeContext`: deterministic stepped GPU backend for tests without GPU hardware. |
| `cuda` | `CudaGpu` backend sharing `euhedral-memory`'s `Driver::shared` and primary-context `Device` (Linux and Windows). |
| `vulkan` | `VulkanGpu` backend on `euhedral-memory`'s dynamically loaded Vulkan 1.2+ `VulkanDevice` (no build-time Vulkan SDK link dependency). |

## Build and test

```sh
mise exec -- cargo test -p euhedral-gpu --features fake
mise exec -- cargo test -p euhedral-gpu --features fake,vulkan
mise exec -- cargo test -p euhedral-gpu --features cuda
CUDA_HOME=/path/to/toolkit mise exec -- cargo test -p euhedral-gpu --features cuda
mise exec -- cargo run -p euhedral-gpu --features cuda --example graph_replay
```

Live CUDA, Vulkan, and CUDA-to-Vulkan interop tests run under Bazel with `bazel test //euhedral-gpu/... --config=ci --config=gpu` (used by the `device-bazel` job in `.gitea/workflows/ci.yml`), which sets both `EUHEDRAL_DEVICE_REQUIRED=1` and `EUHEDRAL_VULKAN_REQUIRED=1` (and forwards `VK_ICD_FILENAMES` and `VK_DRIVER_FILES`) so any missing driver, Vulkan loader/ICD, card, or NVRTC fails the test instead of skipping.
