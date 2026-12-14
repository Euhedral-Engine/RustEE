# Modules, Graph Capture/Cache & `FakeGpu`

## Runtime NVRTC, `ModuleCache`, Kernels, Textures & TMA `TensorMap`

- **Runtime NVRTC loading & search order ([`src/cuda/nvrtc.rs`](../../../../euhedral-gpu/src/cuda/nvrtc.rs)):** Loaded dynamically without build-time linking (processes without NVRTC still load prebuilt PTX/cubin/fatbin via `Module::from_image`):
  - **Linux:** `CompileOptions::compiler` -> `EUHEDRAL_NVRTC` -> dynamic linker default -> `$CUDA_HOME/lib64`, `$CUDA_PATH/lib64`, `/usr/local/cuda/lib64`, `/usr/local/cuda-*/lib64`.
  - **Windows:** `CompileOptions::compiler` -> `EUHEDRAL_NVRTC` -> `nvrtc64_130_0.dll` / `nvrtc64_120_0.dll` across **absolute** entries of `PATH` (**never** searching the current working directory!) -> `bin\x64` and `bin` under `%CUDA_HOME%` and `%CUDA_PATH%`. Absolute library paths search their own parent directory first so NVRTC locates its companion builtins library.
  - **Architecture target (`arch_specific`):** Compiles for the device's exact `compute_XY`/`sm_XY` (or PTX for the newest architecture NVRTC knows when the GPU is newer than NVRTC). Setting `CompileOptions::arch_specific = true` requests architecture-accelerated `sm_XYa` machine code and **fails explicitly naming the architecture** if NVRTC lacks it (never silently falling back to non-`a` cubin or PTX, which cannot assemble `sm_90a` TMA/WGMMA instructions).
- **Atomic `ModuleCache` ([`src/module_cache.rs`](../../../../euhedral-gpu/src/module_cache.rs)):** Keys compiled artifacts by a **128-bit content hash** covering CUDA C source, options, in-memory headers, include-path file contents, target architecture, and NVRTC version. Cache writes use atomic temp-file renames, and corrupted cache entries that fail driver load are automatically rebuilt. Module loads and unloads block (and `cuModuleLoadDataEx` stalls peer streams' markers; `CudaModule::drop` routes `cuModuleUnload` through `DeferredCalls` when attached).
- **`Args`, `KernelOptions`, and `occupancy` ([`src/args.rs`](../../../../euhedral-gpu/src/args.rs), [`src/cuda/module.rs`](../../../../euhedral-gpu/src/cuda/module.rs)):**
  - `Args` aligns each scalar/pointer argument (`KernelArg`) and checks total/per-parameter sizes against driver metadata where reported, returning `Err(GpuError::Args)` before invoking the driver.
  - `Module::kernel_with(name, KernelOptions { max_dynamic_shared_bytes })` calls `cuFuncSetAttribute` once at lookup (monotonically raising the per-module kernel limit; launches exceeding the limit fail upfront with `Err(Invalid)`). `local_bytes_per_thread()` caches `CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES` at lookup (`0` hot-path driver calls).
  - `Kernel::occupancy(block_threads, dynamic_shared_bytes)` calls `cuOccupancyMaxActiveBlocksPerMultiprocessor` (entering the device context -- call at planning/setup time, not per launch; returns `Ok(0)` for unachievable block/shared sizes and `Err(Invalid)` for `0` or `> i32::MAX` threads).
- **`TexObject` & Hopper+ `TensorMap` ([`src/cuda/texture.rs`](../../../../euhedral-gpu/src/cuda/texture.rs), [`src/tensor_map.rs`](../../../../euhedral-gpu/src/tensor_map.rs)):** `TexObject` validates base/pitch alignment and `pitch >= row_bytes` before calling `cuTexObjectCreate` (borrows memory conceptually without owning it). `TensorMap` (`128` bytes, `#[repr(align(64))]` `CUtensorMap` passed to kernels by value on `sm_90+` for Tensor Memory Accelerator tile transfers) validates rank/strides/box bounds in `TiledMap::check` before calling `cuTensorMapEncodeTiled` (`TensorMap::fake` stands in without a driver). `Launch::programmatic` (`sm_90+`) invokes `cuLaunchKernelEx` with programmatic stream serialization (captured as programmatic graph edges).

---

## Three-Pass `Sequence` Capture, `GraphCache`, and `SharedGraphCache`

### Shadow-Stream `Sequence` Recording & `ShapeHasher` (`src/shape.rs`, `src/cuda/graph.rs`)

`Gpu::record(&mut [&mut s0, &mut s1], |seq| ...)` executes the closure once for real while simultaneously capturing onto **shadow streams** forked from and joined back to the real streams via events:
- Real streams **never** enter CUDA stream-capture mode, so a failed capture (`Err(GpuError::Capture)`) or closure panic ends capture cleanly without disturbing the real streams or stranding kept buffers.
- The exact same closure drives **probe** (`fingerprint`: computes a 128-bit [`Fingerprint`](../../../../euhedral-gpu/src/shape.rs) over operation order, stream indices, cross-stream `order` edges, kernel identities, launch geometry, `programmatic` flag, argument layouts, and copy/memset shapes with zero driver calls) and **update** (`Gpu::update`: patches kernel parameters launch `n` -> launch `n` in place, returning `Err(GpuError::ShapeChanged)` with zero side effects on any shape mismatch; `Gpu::rerecord` updates the `CUgraphExec` in place via `cuGraphExecUpdate` when supported or instantiates a new executable).

### Owned `GraphCache` and Shared `SharedGraphCache` (`src/graph_cache/`)

The `graph_cache` module is public and modular so callers can swap eviction policies or build custom wrappers from its pieces (`EvictionPolicy`, `LruEviction`, `LfuEviction`, `CacheCore`, `KeyStates`, `SeeOutcome`, `FailedOutcome`, and `MarkOutcome` are exported from both `euhedral_gpu::graph_cache` and the crate root; internal entry/bucket types remain private). Both [`GraphCache`](../../../../euhedral-gpu/src/graph_cache/owned.rs) and [`SharedGraphCache`](../../../../euhedral-gpu/src/graph_cache/shared.rs) share one plain `CacheCore<G, K, E = LruEviction<K>>` ([`src/graph_cache/core.rs`](../../../../euhedral-gpu/src/graph_cache/core.rs)) backed by a `Slab`, per-key intrusive free lists, bounded key-state tracking ([`src/graph_cache/key_state.rs`](../../../../euhedral-gpu/src/graph_cache/key_state.rs)), and a pluggable [`EvictionPolicy`](../../../../euhedral-gpu/src/graph_cache/eviction/mod.rs):

- **Built-in eviction policies:**
  - [`LruEviction`](../../../../euhedral-gpu/src/graph_cache/eviction/lru.rs) (default): exact global `O(1)` LRU over dense slab slot indices via `ListHead` / `ListLink`.
  - [`LfuEviction`](../../../../euhedral-gpu/src/graph_cache/eviction/lfu.rs): exact global `O(log n)` LFU with exact LRU tie-breaking via `IndexedHeap<(u64, u64)>` (`(freq, seq)`), preserving frequency and recency across `on_pin` / `on_unpin` (including hits while pinned).
- **Owned `GraphCache<G, K, E = LruEviction<K>>`:** Single-owner (`&mut self`, not thread safe) wrapper directly over `CacheCore` (`capacity = 128` default; `with_eviction`, `with_capacity_and_eviction`, `capacity`, `eviction`, `eviction_mut`). Replayed and re-recorded hits notify the policy; evicted and `retain`-removed graphs move to a stale list freed on `free_stale`.
- **Multi-worker `SharedGraphCache<G, K, E = LruEviction<K>>`:** Thread-safe (`&self`, `Send + Sync`, requiring `E: EvictionPolicy<K> + Send`) wrapper guarding `CacheCore` and `GraphStats` with `ClaimCell` (`euhedral-data-structures`) and `spin_wait::await_while` (`euhedral-core`). Supports `with_eviction`, `with_capacity_and_eviction`, and `with_capacity_age_out_and_eviction`. Every device call (`update`, `unchanged`, `fingerprint`, `record_on`, `rerecord_on`, `replay_on`, `submit_held`), `retain` predicate call, and `G::Graph` drop executes strictly outside the claim guard.
  - Because a `CUgraphExec` can only be updated/launched by one thread at a time, concurrent workers running the same key check out distinct graph instances via an RAII `Lease` (pinning the slot against eviction while in use) and move kept host buffers into the caller's [`GraphHold`](../../../../euhedral-gpu/src/lanes/hold.rs) (dropped in `Stage::retired`).
  - Keys record on their **second sighting**; if no idle instance of the key is available, a worker reserves capacity via an RAII `Reservation` (evicting the policy's chosen unpinned idle instance when at capacity, or running directly if every slot is checked out or recording) and records its own instance without waiting on peers.
  - Keys failing capture `MAX_FAILED_RECORDINGS` times consecutively (or requesting `raw_stream()`) are marked unrecordable and automatically age out after `failed_age_out_uses` completed cache uses (`GraphStats::aged_out_unrecordable`). Plain sighting records are bounded separately so sighting churn never forgets a live unrecordable key.
  - `set_replay_as_recorded(true)` skips running the body closure on hits in release builds when `K` completely determines all arguments, while still running a verification pass in debug builds and panicking on any mismatch.

### `SubmitGate` Serialization on Shared CUDA Lanes (`src/lanes/submit_gate.rs`, `src/cuda/lane.rs`, `src/cuda/graph.rs`)

Under multi-threaded concurrent submission to a single `CUstream`, NVIDIA's CUDA 13.4 driver exhibits an ordering hazard where `cuGraphLaunch` can overtake a `cuStreamWaitEvent` issued immediately before it on the **same OS thread**.

Each shared `CudaQueue` guards `lane.raw` with a public, zero-`unsafe`, writer-prioritized shared/exclusive atomic [`SubmitGate`](../../../../euhedral-gpu/src/lanes/submit_gate.rs):
1. Plain shared-lane kernel launches, copies, and memsets acquire a short `SharedSubmitGuard`, running concurrently across workers.
2. `CudaGraph::replay_on` acquires an `ExclusiveSubmitGuard` across cross-lane marker waits (`cuStreamWaitEvent`) and `cuGraphLaunch` directly on `lane.raw`.
3. `Lane::submit_marked_after` pre-acquires `ExclusiveSubmitGuard` when `waits` is non-empty, and `LaneStream::raw_stream()` acquires `ExclusiveSubmitGuard` for the remainder of the submission closure so library calls serialize safely on `lane.raw`.
4. Shared-lane graph capture (`record_on` / `rerecord_on`) creates a temporary non-blocking capture shadow stream and destroys it when `CudaSequence` drops after `cuStreamEndCapture`.

---

## `FakeGpu`, `FakeContext`, and `FakeCaller` (`src/fake/`)

[`FakeGpu`](../../../../euhedral-gpu/src/fake/mod.rs) (feature `fake`; exempt in `lock_scanner.rs` because its internal `Mutex` models physical GPU hardware serialization rather than a host hot path) executes registered host-closure kernels deterministically when stepped (`step` / `run_until_idle`) with zero wall-clock dependencies:
- **Residency & fault injection:** `bytes_held()`, `peak_bytes()`, `free_sized(addr, bytes)` (panics on live/size mismatch without mutating state), `set_capacity(Some(bytes))` (`try_alloc` fails with code `2`, `"OUT_OF_MEMORY"`), `fail_allocs(skip, count)`, and `fail_module_loads(skip, count)`.
- **Caller attribution (`calls()`, `memory_log()`):** Records `FakeCaller` (thread ID/name, logical CPU ID via `euhedral-hardware-utils`, and nested thread-local `FakeGpu::label_caller("stage")` guards) at **submission** time rather than step time.
- **`FakeContext` vs. real CUDA primary context:** Counts retains/releases across re-opens (`FakeContext::hold() -> FakeContextHold` simulates a `PinnedHost` / `DeviceMemory` backend holding `Arc<Device>` after `FakeGpu` drops). Note one intentional difference: two simultaneous `FakeContext::open` calls get isolated address spaces, whereas two simultaneous `Device::open` retains on real CUDA share one primary context's memory.
