# GPU Streams, Shared Lanes, Kernels, and Graphs (`euhedral-gpu`)

[`euhedral-gpu`](../../../euhedral-gpu/src/lib.rs) exposes backend-neutral GPU traits ([`Gpu`](../../../euhedral-gpu/src/api.rs), [`Stream`](../../../euhedral-gpu/src/api.rs), [`Lane`](../../../euhedral-gpu/src/api.rs), [`Module`](../../../euhedral-gpu/src/api.rs), [`Kernel`](../../../euhedral-gpu/src/api.rs), [`Graph`](../../../euhedral-gpu/src/api.rs)) backed by `cuda::CudaGpu` (`feature = "cuda"`) and deterministic `fake::FakeGpu` (`feature = "fake"`).

## Choosing a Stream Ownership Model

`euhedral-gpu` provides two lock-free ways to drive GPU streams:

| Model | Opening Helper | Threading & Ownership | Best Fit |
|---|---|---|---|
| **Owned `Stream` submitter** | `gpu.open_lanes(...)` or [`open_lane_sources`](../../../euhedral-gpu/src/lanes.rs) | Split into a `Sync` query side (`DeviceQueue`) for `LanePool`/`Completions` and a `Send + !Sync` `&mut` `Stream` submitter owned by one `LaneSource` (or passed across frames via `retire_into`). | Per-lane `LaneSource` pipelines, single-owner `GraphCache`, or explicit frame chains. |
| **Shared `Lane` handle** | [`open_shared_lanes`](../../../euhedral-gpu/src/lanes.rs) (`SharedLanes`) or `stream.shared()` | `Sync` handle (`CudaQueue` / `FakeQueue`) supporting `&self` `submit`, `submit_marked`, `submit_marked_after`, `mark`, and `LaneControl`. | [`StageGraph<Q, L>`](../dataflow/stage-graphs.md) stages where any worker submits to `cx.lane_handle()` directly, paired with `SharedGraphCache`. |

### Enqueue Safety and Submitter Drop Rules

- **`unsafe` device memory access:** `Enqueue` / `LaneEnqueue` operations (`launch`, `copy_to_device`, `copy_to_host`, `copy_device_to_device`, `copy_2d`, `memset`) are `unsafe fn`s because kernels and DMA engines read/write raw device and host pointers asynchronously until retirement.
- **Keep host buffers alive until retirement:** On an owned `Stream`, pass host staging buffers to `q.keep(value)` inside `submit` so the stream holds them until `confirm_retired` settles. On a shared `Lane`, store buffers inside the `StageGraph` quantum (or [`GraphHold`](../../../euhedral-gpu/src/hold.rs)) and drop them in `Stage::retired` -- never rely on an unrelated party's retirement on a shared lane.
- **External GPU libraries (`RawStream`):** Inside `Lane::submit*`, call `q.raw_stream()` to borrow a `!Send` [`RawStream`](../../../euhedral-gpu/src/api.rs) (`CUstream`) for third-party libraries (cuBLAS, cuDNN, NCCL) while keeping the marker claim ordered before the closure.
- **Never drop an owned `Stream` inside a frame:** Dropping a `Stream` submitter synchronizes in-flight device work and callbacks. Always hand `Stream` back to its owning source (`retire_into` carries `Stream` by value into its continuation closure) and drop it only in the cold shutdown path.

## Cross-Stream Markers (`mark` and `await_marker`)

- **Open interdependent lanes in one call:** All streams that order against one another on the device via `await_marker` **must** come from the same `open_lanes`, `open_lanes_at`, `open_lane_sources`, or `open_shared_lanes` call so they share one `QueueId`. Streams from separate open calls reject each other's markers with `Err(GpuError::Invalid)` (on `LaneSource`, foreign markers are surfaced in `LaneCx::bridges` for host-bridged synchronization instead).
- **Ring backpressure (`Err(Busy)`):** Each stream preallocates `StreamOptions::markers` event slots (default `256`). If all slots have uncompleted markers (or a slot is pinned by a concurrent `await_marker`), `mark()`, `submit_marked`, and `submit_marked_after` return `Err(GpuError::Busy)` immediately without waiting. `submit_marked_after(waits, f)` validates all `waits` and claims the marker slot *before* enqueuing waits or running `f`, guaranteeing zero side effects on `Err(Invalid)` or `Err(Busy)` so `StageGraph` stages can safely return `StageError::Retry`.

## Retirement and Sticky Device Faults (`Poison`)

Submitting work never means completion. Arm explicit retirements when the host needs post-execution confirmation or error status:

- **Exact-once fault-safe delivery:** Every armed retirement -- via `notify_retired` / `retire_into` on `Stream`, or `LaneControl::notify_retired(&RetireCell)` + `Completions::after_retired` on shared `Lane` -- delivers **exactly one** completion carrying `0` on success or a non-zero status on stream/context fault (backed on CUDA by `cuStreamAddCallback`, never `cuLaunchHostFunc`).
- **`retire_into` contract:** `retire_into(stream, &completions, |mut stream, ticket| ...)` takes `stream` by value and refuses (returning `Err(RetireError { stream, .. })`) if `stream.outstanding_tickets() > 0` from an earlier listener-free `arm_retirement`. Inside the continuation, call `let err: Option<GpuError> = stream.confirm_retired(ticket);` to release `keep(...)` buffers and inspect device errors.
- **Process-sticky `Poison`:** An asynchronous device fault (illegal memory access, launch failure) records the first cause in [`Poison`](../../../euhedral-gpu/src/poison.rs) (`gpu.poisoned()`). Subsequent submissions fail fast with `Err(GpuError::Poisoned(cause))`, all markers report reached so no `Completions` entry hangs, and outstanding retirements confirm as `Poisoned(cause)`. CUDA context faults are unrecoverable in-process; restart the worker process to recover.

## Runtime Kernels, Arguments, and Launch Descriptors

RustEE embeds zero application kernels. Load kernels at setup/build time (never on per-frame hot paths, as module loading blocks and stalls running context kernels):

- **From source (`Module::from_source`) or prebuilt image (`Module::from_image`):** `from_source` compiles CUDA C via runtime-loaded NVRTC (`CompileOptions::compiler` -> `EUHEDRAL_NVRTC` -> system/`CUDA_HOME`/`CUDA_PATH` search paths; `arch_specific: true` targets `sm_XYa` without PTX fallback). Setting `CompileOptions::cache_dir` (or using [`ModuleCache`](../../../euhedral-gpu/src/module_cache.rs)) caches compiled binaries atomically by a 128-bit hash of source, headers, flags, target arch, and NVRTC version. `from_image` loads PTX, cubin, or fatbin directly without NVRTC.
- **Lookup and occupancy:** Declare CUDA entry points `extern "C"` and look them up via `module.kernel("name")` or `module.kernel_with("name", KernelOptions { max_dynamic_shared_bytes })` (bounded by `gpu.attributes().max_shared_memory_per_block_optin`). Query `kernel.occupancy(block_threads, dynamic_shared_bytes)` and `kernel.local_bytes_per_thread()` during planning, not per launch.
- **Typed arguments and Hopper+ descriptors:** Pack parameters with [`Args`](../../../euhedral-gpu/src/args.rs) (`Args::new().device(ptr).arg(scalar)`), which enforces natural alignment and validates argument byte sizes against CUDA's parameter reflection before launch (`Err(GpuError::Args)`). Compute capability 9.0+ supports `Launch::programmatic` (`cuLaunchKernelEx` programmatic stream serialization) and 64-byte-aligned TMA [`TensorMap::tiled`](../../../euhedral-gpu/src/tensor_map.rs) descriptors; pitched 2D textures use [`cuda::texture::TexObject`](../../../euhedral-gpu/src/cuda/texture.rs).

## Graph Record, Update, and Replay

Capture recurring multi-kernel/multi-stream sequences once (using shadow capture streams so real streams never enter capture mode) and replay them as a single submission:

- **Direct `Graph` API:** `gpu.record(&mut [&mut s0, &mut s1], |seq| ...)` executes and records the sequence. Subsequent passes call `gpu.update(&mut graph, |seq| ...)` to patch kernel arguments in place and `graph.replay(&mut stream)`; if control flow, geometry, or kernel topology changed, `update` returns `Err(GpuError::ShapeChanged)` without mutating the graph -- call `gpu.rerecord(...)` to update or re-instantiate. Host buffers read during replay must reside in **pinned memory** and be registered via `Enqueue::keep`, with a retirement armed after every replay.
- **Single-lane [`GraphCache`](../../../euhedral-gpu/src/graph_cache.rs) vs. multi-worker [`SharedGraphCache`](../../../euhedral-gpu/src/graph_cache.rs):**
  - `GraphCache` (`&mut self`, default capacity `128`) serves a single owned `Stream` in O(1) with zero allocations after first record.
  - `SharedGraphCache` (`&self`) serves concurrent `StageGraph` workers over shared `Lane`s using a lock-free set-associative instance table (recording on second sighting, aging out unrecordable keys after `failed_age_out_uses`, and forking private streams around `cuGraphLaunch`). Stages hold the returned [`GraphHold`](../../../euhedral-gpu/src/hold.rs) inside the quantum and drop it in `Stage::retired`. Enable `set_replay_as_recorded(true)` only when the cache key uniquely determines every argument and shape (debug builds verify this invariant on every hit).
