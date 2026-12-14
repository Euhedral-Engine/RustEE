# GPU Streams, Shared Lanes, Kernels, and Graphs (`euhedral-gpu`)

[`euhedral-gpu`](../../../euhedral-gpu/src/lib.rs) exposes backend-neutral GPU traits ([`Gpu`](../../../euhedral-gpu/src/api/device.rs), [`Stream`](../../../euhedral-gpu/src/api/stream.rs), [`Lane`](../../../euhedral-gpu/src/api/lane.rs), [`Module`](../../../euhedral-gpu/src/api/module.rs), [`Kernel`](../../../euhedral-gpu/src/api/module.rs), [`Graph`](../../../euhedral-gpu/src/api/graph.rs)) backed by `cuda::CudaGpu` (`feature = "cuda"`) and deterministic `fake::FakeGpu` (`feature = "fake"`).

## Choosing a Stream Ownership Model

`euhedral-gpu` provides two ways to drive GPU streams:

| Model | Opening Helper | Threading & Ownership | Best Fit |
|---|---|---|---|
| **Owned `Stream` submitter** | `gpu.open_lanes(...)` | A `Sync` query side (`Timeline`) for `LanePool`, and a `Send + !Sync` `&mut` `Stream` submitter (passed across frames via `retire_into`). | Single-owner `GraphCache` or explicit frame chains. |
| **Shared `Lane` handle** | [`open_shared_lanes`](../../../euhedral-gpu/src/lanes/shared.rs) (`SharedLanes`) or `stream.shared()` | `Sync` handle (`CudaQueue` / `FakeQueue`) supporting `&self` `submit`, `submit_marked`, `submit_marked_after`, `mark`, and `LaneControl`. | [`StageGraph<Q, L>`](../dataflow/stage-graphs.md) stages where any worker submits to `cx.lane_handle()` directly, paired with `SharedGraphCache`; and an ordered `WorkPool` over the lanes, where a frame submits to its lane when it runs (see [Lanes](../dataflow/lanes.md)). |

An owned `Stream` (`CudaStream` / `FakeStream`) is a single-owner submitter (`Send + !Sync`, `&mut self`) and cannot be reopened on an existing lane once opened or dropped. Whenever multiple workers, sessions, or overlapping runtimes need to submit to the same lane, use a shared `Lane` (`open_shared_lanes` or `Stream::shared()`, yielding `Arc<CudaQueue>` / `Arc<FakeQueue>`) instead of trying to share, stash, or reopen an owned `Stream`.

### Enqueue Safety and Submitter Drop Rules

- **`unsafe` device memory access:** `Enqueue` / `LaneEnqueue` operations (`launch`, `copy_to_device`, `copy_to_host`, `copy_on_device`, `copy_pitched_on_device`, `memset`) are `unsafe fn`s because kernels and copies use raw device and host pointers until they retire.
- **Keep host buffers alive until retirement:** On an owned `Stream`, pass host staging buffers to `q.keep(value)` inside `submit` so the stream holds them until `confirm_retired`. On a shared `Lane`, store buffers inside the `StageGraph` quantum (or [`GraphHold`](../../../euhedral-gpu/src/lanes/hold.rs)) and drop them in `Stage::retired`.
- **External GPU libraries (`RawStream`):** Inside `Lane::submit*`, call `q.raw_stream()` to borrow a `!Send` [`RawStream`](../../../euhedral-gpu/src/api/stream.rs) (`CUstream`) for third-party libraries (cuBLAS, cuDNN, NCCL).
- **Non-reentrancy under exclusive lane access:** Inside `Lane::submit_marked_after` with non-empty `waits`, or after calling `raw_stream()` on a shared lane, do not re-enter the same lane before the closure returns. When pairing `SharedGraphCache` with cross-lane waits, call `submit_marked` (empty waits) and pass `waits` to `SharedGraphCache::run_after`.
- **Never drop an owned `Stream` inside a frame:** Dropping a `Stream` waits for in-flight device work. Hand it back to its owning source (`retire_into` passes it to the continuation) and drop it only at shutdown.

## Cross-Stream Markers (`mark` and `await_marker`)

- **Open interdependent lanes in one call:** Each stream has its own `QueueId`; opening streams together in one `open_lanes`, `open_lanes_at`, or `open_shared_lanes` call lets them order against one another on the device via `Stream::await_marker`, `Lane::submit_marked_after`, or `LaneControl::await_marker` (enqueuing a device-side event wait, `cuStreamWaitEvent` on CUDA, without waiting on the host). Markers from lanes opened in a different call are rejected with `Err(GpuError::Invalid)` (`ControlError::Invalid` on `LaneControl`).
- **Foreign and host-advanced timelines:** Device-side waits accept only markers from lanes in the same opening call and return `Err(GpuError::Invalid)` for markers from other pools or foreign timelines (such as a host-advanced `Timeline` that has no GPU event).
  - **Host-advanced or foreign `Timeline`:** Wait on the host before submitting to the GPU lane. In `StageGraph`, use a completion edge (`EdgeKind::Completion`, which waits on `Timeline::completed()` before running the downstream stage) rather than `EdgeKind::Submission` with `await_marker`.
  - **External GPU library work:** Open that stream in the same `open_lanes`, `open_lanes_at`, or `open_shared_lanes` call as your compute lanes and lend it to the library via `LaneStream::raw_stream()`.
- **`StreamOptions::markers` and `Err(Busy)`:** Each stream has `StreamOptions::markers` marker slots (default `256`). When all are in use, `mark()`, `submit_marked` and `submit_marked_after` return `Err(GpuError::Busy)` at once. `submit_marked_after(waits, f)` has no side effect on `Err(Invalid)` or `Err(Busy)`, so a `StageGraph` stage can return `StageError::Retry`.

## Retirement and Sticky Device Faults (`Poison`)

Submitting work never means completion. Arm explicit retirements when the host needs post-execution confirmation or error status:

- **Exactly-once delivery:** Every armed retirement (`arm_retirement_into` / `retire_into` on `Stream`, or `LaneControl::notify_retired(&Arc<RetireSlot>)` on a shared `Lane`) delivers **exactly one** completion: `0` on success, a non-zero status on a stream or context fault. The one exception is a wait the caller released with `LanePool::declare_dead` (a device fault no callback reports): its frame finds the retirement slot empty (`RetireSlot::status` is `None`) and must treat that as failed. A `retire_into` continuation released this way gets a ticket that `confirm_retired` answers with `GpuError::DeclaredDead`.
- **`retire_into` contract:** `retire_into(stream, &pool, dead_letters, then)` (`retire_into_with` adds a `state` argument after `stream`) takes `stream` by value and a [`RetirePool`](../../../euhedral-gpu/src/retire/pool.rs) (`LatticeSource`, `Send + Sync`) built with `RetirePool::attached` or `RetirePool::unattached` from `RetirePoolSpec::new(lanes)`. The continuation runs on a worker once the device's callback fires or your health check declares the device dead. `then(stream, ticket, &pool)` returns nothing; arm the next retirement with the pool it is given. Call `pool.complete_gracefully()` to stop admitting new retirements and fire `on_complete` once in-flight retirements drain, or `pool.complete()` to abandon them immediately. The call refuses (returning `Err(RetireError { stream, .. })`, nothing armed) a stream of another lane pool or a closing/completed pool. A continuation that never ran goes to the dead-letter handler, or is dropped without one. Thread safe. Inside the continuation, call `let err: Option<GpuError> = stream.confirm_retired(ticket);` to release `keep(...)` buffers and inspect device errors.
- **Process-sticky `Poison`:** An asynchronous device fault (illegal memory access, launch failure) records the first cause in [`Poison`](../../../euhedral-gpu/src/lanes/poison.rs) (`gpu.poisoned()`). Nothing in RustEE looks for a fault that no callback reports: the caller's health check (run from a pool's readiness closure) calls `declare_dead` on the pool, which releases every frame waiting on that device's retirements or markers, whichever pool view it reads. Later submissions fail with `Err(GpuError::Poisoned(cause))`, all markers count as reached so no waiting frame hangs, and outstanding retirements confirm as `Poisoned(cause)`. CUDA context faults are unrecoverable in-process; restart the worker process to recover.

## Runtime Kernels, Arguments, and Launch Descriptors

RustEE ships no application kernels. Load kernels at setup time, never per frame (module loading blocks):

- **From source (`Module::from_source`) or prebuilt image (`Module::from_image`):** `from_source` compiles CUDA C via runtime-loaded NVRTC (the NVRTC path comes from `CompileOptions::compiler`, then `EUHEDRAL_NVRTC`, then the system, `CUDA_HOME` or `CUDA_PATH`; `arch_specific: true` targets `sm_XYa` with no PTX fallback). `CompileOptions::cache_dir` (or [`ModuleCache`](../../../euhedral-gpu/src/module_cache.rs)) caches compiled binaries. `from_image` loads PTX, cubin or fatbin without NVRTC.
- **Lookup and occupancy:** Declare CUDA entry points `extern "C"` and look them up via `module.kernel("name")` or `module.kernel_with("name", KernelOptions { max_dynamic_shared_bytes })` (bounded by `gpu.attributes().max_shared_memory_per_block_optin`). Query `kernel.occupancy(block_threads, dynamic_shared_bytes)` and `kernel.local_bytes_per_thread()` during planning, not per launch.
- **Typed arguments and Hopper+ descriptors:** Pack parameters with [`Args`](../../../euhedral-gpu/src/args.rs) (`Args::new().device(ptr).arg(scalar)`), which checks alignment and argument sizes before launch (`Err(GpuError::Args)`). Compute capability 9.0+ supports `Launch::programmatic` and TMA [`TensorMap::tiled`](../../../euhedral-gpu/src/tensor_map.rs) descriptors; pitched 2D textures use [`cuda::texture::TexObject`](../../../euhedral-gpu/src/cuda/texture.rs).

## Graph Record, Update, and Replay

Capture a recurring multi-kernel, multi-stream sequence once and replay it as one submission:

- **Direct `Graph` API:** `gpu.record(&mut [&mut s0, &mut s1], |seq| ...)` runs and records the sequence. Later passes call `gpu.update(&mut graph, |seq| ...)` to change kernel arguments and `graph.replay(&mut stream)`. If control flow, geometry or kernel topology changed, `update` returns `Err(GpuError::ShapeChanged)` and leaves the graph as it was; call `gpu.rerecord(...)`. Host buffers read during replay must reside in **pinned memory** and be registered via `Enqueue::keep`, with a retirement armed after every replay.
- **Single-lane [`GraphCache`](../../../euhedral-gpu/src/graph_cache/owned.rs) vs. multi-worker [`SharedGraphCache`](../../../euhedral-gpu/src/graph_cache/shared.rs):**
  - `GraphCache` (`&mut self`, default capacity `128`, default `LruEviction`) serves one owned `Stream`.
  - `SharedGraphCache` (`&self`, `Send + Sync`, default `LruEviction`) serves concurrent `StageGraph` workers over shared `Lane`s. Stages hold the returned [`GraphHold`](../../../euhedral-gpu/src/lanes/hold.rs) inside the quantum and drop it in `Stage::retired`. Enable `set_replay_as_recorded(true)` only when the cache key uniquely determines every argument and shape.
  - Both caches accept `LfuEviction` or any custom [`EvictionPolicy`](../../../euhedral-gpu/src/graph_cache/eviction/mod.rs) via `with_eviction`, `with_capacity_and_eviction`, or `SharedGraphCache::with_capacity_age_out_and_eviction`.
