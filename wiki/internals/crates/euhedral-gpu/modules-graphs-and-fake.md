# Modules, Graph Capture/Cache & `FakeGpu`

For full diagrams and cache flows, see [`docs/euhedral-gpu/03-graph-capture-and-cache.md`](../../../../docs/euhedral-gpu/03-graph-capture-and-cache.md).

## Runtime NVRTC, `ModuleCache`, Kernels, Textures & TMA `TensorMap`

- **Runtime NVRTC loading & search order ([`src/cuda/nvrtc.rs`](../../../../euhedral-gpu/src/cuda/nvrtc.rs)):** Loaded dynamically at run time without build-time linking (`Module::from_image` loads prebuilt PTX, cubin, or fatbin without NVRTC):
  - **Linux:** `CompileOptions::compiler` -> `EUHEDRAL_NVRTC` -> dynamic linker default -> `$CUDA_HOME/lib64`, `$CUDA_PATH/lib64`, `/usr/local/cuda/lib64`, `/usr/local/cuda-*/lib64`.
  - **Windows:** `CompileOptions::compiler` -> `EUHEDRAL_NVRTC` -> `nvrtc64_130_0.dll` / `nvrtc64_120_0.dll` across absolute entries of `PATH` (never searching the current working directory) -> `bin\x64` and `bin` under `%CUDA_HOME%` and `%CUDA_PATH%`.
  - **Architecture target (`arch_specific`):** Compiles for the device's architecture (or PTX for the newest architecture NVRTC knows). Setting `CompileOptions::arch_specific = true` targets architecture-specific `sm_XYa` machine code and fails explicitly naming the architecture if NVRTC lacks it.
- **Atomic `ModuleCache` ([`src/module_cache.rs`](../../../../euhedral-gpu/src/module_cache.rs)):** Keys compiled artifacts by a 128-bit content hash covering CUDA C source, options, in-memory headers, include path strings (not the files under include paths), target architecture, and compiler version/build. Writes use atomic temp-file renames, and corrupted entries that fail load are rebuilt. Module loads and unloads block (`CudaModule::drop` routes `cuModuleUnload` through `DeferredCalls` when attached).
- **`Args`, `KernelOptions`, and `occupancy` ([`src/args.rs`](../../../../euhedral-gpu/src/args.rs), [`src/cuda/module.rs`](../../../../euhedral-gpu/src/cuda/module.rs)):**
  - `Args` packs and aligns scalar/pointer parameters (`KernelArg`) and checks sizes against driver metadata where reported, returning `Err(GpuError::Args)` before launch.
  - `Module::kernel_with(name, KernelOptions { max_dynamic_shared_bytes })` raises a kernel's dynamic shared-memory opt-in once at lookup; launches exceeding the limit fail with `Err(GpuError::Invalid)`. `local_bytes_per_thread()` caches static per-thread local memory at lookup.
  - `Kernel::occupancy(block_threads, dynamic_shared_bytes)` queries resident blocks per multiprocessor at setup/planning time (`Ok(0)` if unachievable; `Err(GpuError::Invalid)` for `0` or `> i32::MAX` threads).
- **`TexObject` & TMA `TensorMap` ([`src/cuda/texture.rs`](../../../../euhedral-gpu/src/cuda/texture.rs), [`src/tensor_map.rs`](../../../../euhedral-gpu/src/tensor_map.rs)):** `TexObject` validates base/pitch alignment and `pitch >= row_bytes` before `cuTexObjectCreate`. `TensorMap` (`128` bytes, 64-byte aligned, compute capability 9.0+) validates `TiledMap` rank/strides/box bounds before `cuTensorMapEncodeTiled` (`TensorMap::fake` stands in without a driver). `Launch::programmatic` uses `cuLaunchKernelEx` for dependent launches.

---

## Three-Pass `Sequence` Capture, `GraphCache`, and `SharedGraphCache`

### Shadow-Stream `Sequence` Recording (`src/shape.rs`, `src/cuda/graph.rs`)

`Gpu::record` and `Gpu::record_on` execute the closure once for real while simultaneously capturing onto shadow streams forked from and joined back to stream `0`:
- Real streams never enter CUDA capture mode, so a failed capture (`Err(GpuError::Capture)`) or closure panic leaves the real work intact.
- Owned `CudaStream` reuses a persistent shadow stream; shared `CudaQueue` creates a temporary non-blocking capture shadow stream destroyed when `CudaSequence` drops after `cuStreamEndCapture`.
- The same closure drives `fingerprint` (128-bit [`Fingerprint`](../../../../euhedral-gpu/src/shape.rs), zero driver calls) and `update` (patches changed kernel parameters in place, returning `Err(GpuError::ShapeChanged)` unchanged on shape mismatch; `rerecord` / `rerecord_on` returns `Rerecorded::Updated` or `Rerecorded::Instantiated`).

### Unified `GraphCache` and `SharedGraphCache` (`src/graph_cache/`)

The public [`graph_cache`](../../../../euhedral-gpu/src/graph_cache/mod.rs) module exports `EvictionPolicy`, `LruEviction` (default), `LfuEviction`, `CacheCore`, `KeyStates`, `SeeOutcome`, `FailedOutcome`, `MarkOutcome`, `GraphCache`, and `SharedGraphCache`:

- **Pluggable eviction (`EvictionPolicy<K>`):**
  - [`LruEviction`](../../../../euhedral-gpu/src/graph_cache/eviction/lru.rs) (default): exact global LRU over dense slab slot indices.
  - [`LfuEviction`](../../../../euhedral-gpu/src/graph_cache/eviction/lfu.rs): exact global LFU with LRU tie-breaking, preserving frequency and recency across pinning and unpinning.
  - Custom `EvictionPolicy<K>` implementations plug into `with_eviction`, `with_capacity_and_eviction`, or `SharedGraphCache::with_capacity_age_out_and_eviction`.
- **Owned [`GraphCache`](../../../../euhedral-gpu/src/graph_cache/owned.rs):** Plain single-owner (`&mut self`, not thread safe; `DEFAULT_GRAPHS = 128`). Evicted and `retain`-removed graphs move to a stale list freed on `free_stale()`.
- **Multi-worker [`SharedGraphCache`](../../../../euhedral-gpu/src/graph_cache/shared.rs):** Thread safe (`&self`, `Send + Sync`, requires `K: Send`, `E: Send`). Concurrent workers running the same key check out distinct idle graph instances (pinning them against eviction while in use) or reserve capacity and record their own instance without waiting on peers. Every device call, `retain` predicate, and `G::Graph` drop executes outside metadata coordination.
  - Records on second sighting (or immediately via `warm`); keys failing capture `MAX_FAILED_RECORDINGS` (`3`) times consecutively or requesting `raw_stream()` are marked unrecordable and age out after `failed_age_out_uses` (`DEFAULT_FAILED_AGE_OUT_USES = 1024`) completed uses.
  - `run_after(gpu, lane, waits, key, body, hold)` serializes cross-lane waits and `cuGraphLaunch` exclusively on `lane` through [`SubmitGate`](../../../../euhedral-gpu/src/lanes/submit_gate.rs).
  - `set_replay_as_recorded(true)` skips the update pass on hits in release builds when `K` determines all arguments and shapes, while verifying in debug builds.

---

## `FakeGpu`, `FakeContext`, and `FakeCaller` (`src/fake/`)

[`FakeGpu`](../../../../euhedral-gpu/src/fake/mod.rs) (feature `fake`, thread safe `Send + Sync`) executes registered host-closure kernels deterministically when stepped (`step` / `run_until_idle`) with zero wall-clock dependencies:
- **Residency & fault injection:** `bytes_held()`, `peak_bytes()`, `free_bytes()`, `free_sized(addr, bytes)`, `set_capacity(Some(bytes))` (`try_alloc` fails with code `2`, `"OUT_OF_MEMORY"`), `fail_allocs(skip, count)`, and `fail_module_loads(skip, count)`.
- **Caller attribution (`calls()`, `memory_log()`):** Records `FakeCaller` (thread ID/name, logical CPU ID, and thread-local `FakeGpu::label_caller` labels) at submission time.
- **Reentrancy parity:** `FakeQueue` detects same-thread re-entry under exclusive lane access (`submit_marked_after` with non-empty waits, `raw_stream()`, or `replay_on`) and panics deterministically where `CudaQueue` would deadlock.
- **`FakeContext` vs. CUDA primary context:** Counts retains and releases across re-opens (`FakeContext::hold` simulates an external `Arc<Device>` holder). Two simultaneous `FakeContext::open` handles have isolated address spaces, whereas two simultaneous CUDA opens share one primary context.
