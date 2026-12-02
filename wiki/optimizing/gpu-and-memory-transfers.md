# GPU Submission Overhead, Context Stalls, and Tiered DMA

Sustaining high GPU utilization from non-blocking lattice workers requires eliminating hidden CUDA context synchronizations, keeping inter-kernel dependencies on device timelines, amortizing launch CPU overhead with recorded graphs, and overlapping PCIe transfers through planned pinned staging.

## Eliminating Context-Wide CUDA Driver Stalls (`DeferredCalls`)

On NVIDIA's CUDA driver, several host API calls synchronize active kernels across the **entire primary context** -- stalling `cuEventRecord` (`Marker` recording) on every unrelated stream for the duration of the longest running kernel (measured at 249 ms to 1.25 s under long compute kernels):

| CUDA Driver Operation | Stalls Unrelated Streams' `cuEventRecord`? | Mitigation in RustEE |
|---|---|---|
| `cuMemFree`, `cuMemFreeHost`, `cuMemHostUnregister`, `cuModuleLoadDataEx` | **Yes** (context-wide synchronization) | Attach [`DeferredCalls`](../../euhedral-memory/src/deferred.rs) via [`Device::attach_deferral`](../../euhedral-memory/src/cuda/mod.rs) so frees and module unloads wait until `LanePool::idle()` (`0` markers in flight). Preload all `Module`s before steady-state traffic starts. |
| `cuMemHostAlloc`, `cuMemHostRegister` | Holds driver lock for call duration (~14.5 ms / 64 MiB; ~180 ms / 1 GiB) | Allocate pinned pools once at session startup (`SlotArena` or `PinnedHost` capacity cache); never allocate pinned memory per frame. |
| `cuMemAlloc`, `cuMemAllocAsync` / `cuMemFreeAsync`, `cuMemCreate` (VMM), stream/event/graph/texture create & destroy | **No** (measured non-stalling across sibling streams) | Safe alongside active streams; prefer [`StreamPool`](../../euhedral-memory/src/cuda/backends.rs) (`cuMemAllocAsync`) when dynamic device-side lifetimes cannot fit a static `SlotArena`. |

### Tuning `DeferredCalls` Bounds

[`Bounds`](../../euhedral-memory/src/deferred.rs) defaults to `max_bytes = 512 MiB` and `max_age = 1 s`:
- When the GPU runs continuous overlapping pipelines (`LanePool::idle()` rarely becomes `true`), exceeding `max_bytes` (queued device bytes) or `max_age` forces a drain key frame -- stalling markers once for the currently running kernels so VRAM is reclaimed.
- Raise `max_bytes` and `max_age` when VRAM headroom allows waiting until natural batch/epoch boundaries (or trigger explicit drains at known quiet points with `DeferredCalls::drain_soon()`). Route `DeferredCalls` to a poll-mode lattice or dedicated maintenance CPU set so a forced drain never blocks a greedy worker partition.

## Device-Side Pipelining and Launch Knobs

| Knob | Source | Default | Trade-Off & Guidance |
|---|---|---|---|
| `EdgeKind::Submission` vs. `EdgeKind::Completion` | [`stage_graph.rs`](../../euhedral-graph/src/stage_graph.rs) | Per edge | Always prefer `Submission` edges between consecutive GPU/DMA stages: the successor submits immediately behind `await_marker` without waiting for a worker `Completions` poll (`lateness_us()`). Use `Completion` edges only when host code must inspect device outputs before choosing the next step. |
| `StreamOptions::markers` | [`euhedral-gpu/src/api.rs`](../../euhedral-gpu/src/api.rs) | `256` | Event ring slots per stream. Deeply pipelined micro-kernels that outrun event completion hit `Err(GpuError::Busy)` (`StageError::Retry`); raise `markers` (for example `1024` to `4096`) to match maximum in-flight submissions per lane. |
| `StreamOptions::priority` | [`euhedral-gpu/src/api.rs`](../../euhedral-gpu/src/api.rs) | `StreamPriority::Normal` | Set `StreamPriority::High` on latency-critical compute or small control/copy lanes so hardware block schedulers preempt bulk background streams at block boundaries. |
| `GraphRuntime::retry_backstop` | [`stage_graph.rs`](../../euhedral-graph/src/stage_graph.rs) | `20 ms` (`DEFAULT_RETRY_BACKSTOP`) | Fallback timer waking `StageError::Retry` stages when zero pool lanes advance. Set slightly longer than your longest single kernel pass so normal long kernels wake retries via marker advancement rather than redundant timer polls. |
| `Launch::programmatic` | [`euhedral-gpu/src/args.rs`](../../euhedral-gpu/src/args.rs) | `false` | Compute capability 9.0+ (`cuLaunchKernelEx`): overlaps dependent kernel preambles on the same stream before the predecessor finishes its tail blocks (kernel must execute `griddepcontrol.wait`). |
| `TensorMap::tiled` (`L2Promotion`, `Swizzle`) | [`euhedral-gpu/src/tensor_map.rs`](../../euhedral-gpu/src/tensor_map.rs) | Caller-specified | Encode 128-byte TMA descriptors once during preparation (never per launch) and configure `Swizzle` (`B32`/`B64`/`B128`) + `L2Promotion` to eliminate shared-memory bank conflicts and maximize Hopper+ async tensor tile bandwidth. |
| `CompileOptions::cache_dir` & `ModuleCache` | [`module_cache.rs`](../../euhedral-gpu/src/module_cache.rs) | `None` | Always configure `cache_dir` when using `Module::from_source` so NVRTC compilation runs only on cold cache misses; pair with `ModuleCache` in memory and query `Kernel::occupancy` once during setup rather than on launch paths. |

## Amortizing Host Launch Cost with CUDA Graphs

When submitting dozens of small kernels per quantum, individual `cuLaunchKernel` calls bottleneck host workers (~2-5 us per launch). Capture recurring sequences into [`Graph`](../../euhedral-gpu/src/api.rs):

- **Single-owner lanes (`GraphCache` in [`graph_cache.rs`](../../euhedral-gpu/src/graph_cache.rs)):** Pre-populate known shapes at startup via `cache.warm(key, ...)` so first live requests avoid shadow-stream capture overhead. Size `capacity` (default `128`) above your active shape working set to avoid LRU eviction and call `free_stale()` on cold paths.
- **Multi-worker shared lanes (`SharedGraphCache`):** Partitions capacity into lock-free set-associative buckets of at most 8 slots (`capacity <= 8` gives a single set with exact global LRU). Workers acquire an idle `CudaGraph` instance for their key in O(1) via CAS (recording a second instance rather than waiting if concurrent workers execute the same key simultaneously) and replay on a pooled private fork/join stream (preventing concurrent multi-threaded `cuGraphLaunch` from overtaking `cuStreamWaitEvent`).
- **Zero-pass replay (`set_replay_as_recorded(true)`):** By default, a cache hit runs your closure in `update` mode to patch changed scalar/pointer arguments. When the cache key encodes *every* kernel argument and geometry parameter (for example fixed arena addresses per slot index), enable `set_replay_as_recorded(true)` on `GraphCache` or `SharedGraphCache` to skip the closure pass completely and enqueue `cuGraphLaunch` in O(1).

## Planned Residency and Multi-Tier DMA (`Mover`)

- **Spill to `HostPinned`, never pageable RAM:** CUDA DMA (`copy_to_device` / `copy_to_host`) over pageable host pointers forces the driver through an internal staging copy and blocks stream overlap. Model spill targets in [`PlanItem::spills_to`](../../euhedral-memory/src/admission.rs) and [`PlanItem::tiered`](../../euhedral-memory/src/admission.rs) over `LocationKind::HostPinned` backed by `PinnedHost` or `SlotArena`.
- **Dedicated copy lanes for [`Mover`](../../euhedral-memory/src/tiers.rs):** Give [`StreamCopier`](../../euhedral-memory/src/cuda/copier.rs) dedicated DMA copy streams (excluded from `StageGraph` compute home-lane rotation via [`LanePool::with_reserved_lanes`](../../euhedral-graph/src/lanes.rs)) so background resident spills and bring-backs overlap compute kernels across independent PCIe copy engines.
