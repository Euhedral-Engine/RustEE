# System architecture

This page explains the role of `euhedral-gpu` in the workspace layer hierarchy, its subsystem folder layout, why its core building blocks are public and swappable, and how backend traits unify the CUDA, Vulkan, and fake implementations. Arrows in the first diagram show allowed crate dependencies. Arrows in the second diagram show module composition inside `euhedral-gpu`.

## Crate role and downward-only dependency graph

`euhedral-gpu` provides asynchronous, backend-neutral GPU access on the RustEE control plane. Lattice workers submit kernels, memory copies, cross-stream markers, graph captures, graph replays, and retirements without waiting for the device.

`tests/layering.rs` enforces a strict directed acyclic graph across workspace manifests. `euhedral-gpu` sits at Layer 6 alongside `euhedral-io` and depends only on lower layers.

```mermaid
flowchart TB
    Gpu["Layer 6: euhedral-gpu (cuda, vulkan, fake features)"] --> Mem["Layer 5: euhedral-memory (Driver, Device, DeferredCalls, VulkanDevice, BufferTable, StagingRing)"]
    Gpu --> Graph["Layer 4: euhedral-graph (Timeline, Marker, LanePool, RetireSlot)"]
    Gpu --> Core["Layer 3: euhedral-core (ControlPlaneLattice, Frame, LatticeSource)"]
    Gpu -.->|"optional under feature = fake"| Hw["Layer 2: euhedral-hardware-utils (CPU id)"]
    Gpu --> Ds["Layer 1: euhedral-data-structures (Slab, IndexedHeap, FreeIndexStack, ClaimCell, queues)"]
    Gpu --> Hash["Layer 0: euhedral-hashing (xxHash64)"]

    Mem --> Graph
    Mem --> Core
    Graph --> Core
    Core --> Hw
    Hw --> Ds
    Ds --> Hash
```

Solid arrows mark unconditional dependencies. The dashed arrow marks the optional `euhedral-hardware-utils` dependency enabled only by the `fake` feature.

Under the `cuda` feature, `euhedral-gpu` reuses `euhedral-memory`'s shared runtime-loaded CUDA driver (`Driver::shared`) and primary-context `Device`. Under the `vulkan` feature, `euhedral-gpu` wraps `euhedral-memory`'s runtime-loaded `VulkanDevice`, lock-free `BufferTable`s, and `StagingRing`. Neither backend requires a GPU toolkit or SDK at build time.

## Subsystem folder layout

`euhedral-gpu/src/` groups cohesive responsibilities into public subsystem folders (`api/`, `lanes/`, `event_pool/`, `graph_cache/`, `retire/`) alongside private root support modules (`args.rs`, `error.rs`, `module_cache.rs`, `shape.rs`, `tensor_map.rs`). All public items from these backend-neutral modules (plus `OnceFrame` from `euhedral-core`) are re-exported from the crate root (`euhedral-gpu/src/lib.rs`). Feature-gated backend types live only under `euhedral_gpu::cuda` (`feature = "cuda"`), `euhedral_gpu::vulkan` (`feature = "vulkan"`), and `euhedral_gpu::fake` (`feature = "fake"`) and are not re-exported at the crate root.

```mermaid
flowchart LR
    Lib["src/lib.rs (public re-exports)"]
    Api["api/ (traits and options)"]
    Lanes["lanes/ (SharedLanes, SubmitGate, Poison, SpanBook, GraphHold)"]
    Events["event_pool/ (EventPool, SlotReservation, EventPin)"]
    Cache["graph_cache/ (EvictionPolicy, CacheCore, KeyStates, GraphCache, SharedGraphCache)"]
    Retire["retire/ (RetirePool, RetirePoolSpec, RetireNotify, Continuation)"]
    Support["args.rs, error.rs, module_cache.rs, shape.rs, sync.rs, tensor_map.rs"]
    Cuda["cuda/ (CudaGpu, CudaStream, CudaQueue, CudaGraph, CudaModule, Nvrtc)"]
    Vulkan["vulkan/ (VulkanGpu, VulkanStream, VulkanQueue, VulkanGraph, VulkanModule, VulkanKernel)"]
    Fake["fake/ (FakeGpu, FakeContext, FakeStream, FakeQueue, FakeGraph, FakeModule)"]

    Lib --> Api
    Lib --> Lanes
    Lib --> Events
    Lib --> Cache
    Lib --> Retire
    Lib --> Support
    Lib -.->|"feature = cuda"| Cuda
    Lib -.->|"feature = vulkan"| Vulkan
    Lib -.->|"feature = fake"| Fake
```

| Folder or file | Main public types | Responsibility |
|---|---|---|
| `api/` | `Gpu`, `Stream`, `Lane`, `LaneEnqueue`, `LaneStream`, `Enqueue`, `Sequence`, `Graph`, `Module`, `Kernel`, `RetireTicket`, `DeviceAttributes`, `StreamOptions`, `CompileOptions`, `KernelOptions`, `Rerecorded` | Backend-neutral traits, option structs, and error/ticket value types. |
| `event_pool/` | `EventPool`, `EventQuery`, `SlotReservation`, `EventPin` | Lock-free pool of reusable event slots with monotonic marker numbers and reference-counted pins. |
| `graph_cache/` | `EvictionPolicy`, `LruEviction`, `LfuEviction`, `CacheCore`, `KeyStates`, `GraphCache`, `SharedGraphCache`, `GraphBody`, `GraphStats`, `Ran` | Plain single-owner cache core, pluggable eviction policies, bounded key-state tracking, and single-owner / multi-worker cache wrappers. |
| `lanes/` | `SharedLanes`, `open_shared_lanes`, `SubmitGate`, `SharedSubmitGuard`, `ExclusiveSubmitGuard`, `Poison`, `Span`, `SpanBook`, `GraphHold` | Shared lane opening, writer-prioritized submission gating, sticky device poison, timed span bookkeeping, and caller-owned buffer holds. |
| `retire/` | `RetirePool`, `RetirePoolSpec`, `RetireNotify`, `SlotNotify`, `Continuation`, `Parcel`, `RetireError`, `Retirements`, `retire_into`, `retire_into_with` | Callback-fed pullable `LatticeSource` for retirement continuations with forced and graceful completion. |
| `cuda/` | `CudaGpu`, `CudaStream`, `CudaQueue`, `CudaEnqueue`, `CudaLaneEnqueue`, `CudaGraph`, `CudaSequence`, `CudaModule`, `CudaKernel`, `Nvrtc`, `TexObject` | CUDA driver backend (`feature = "cuda"`), runtime NVRTC compilation, textures, and Hopper+ TMA descriptors. |
| `vulkan/` | `VulkanGpu`, `VulkanGpuOptions`, `VulkanStream`, `VulkanQueue`, `VulkanEnqueue`, `VulkanLaneEnqueue`, `VulkanGraph`, `VulkanSequence`, `VulkanSeqEnqueue`, `VulkanModule`, `VulkanKernel`, `MemoryBarrier`, `RetireQueue`, `CopyBackQueue`, `FillPatternLut` | Vulkan 1.2+ compute and transfer backend (`feature = "vulkan"`), explicit synchronization2 barriers, timeline semaphores, SPIR-V pipelines, and pooled pre-recorded command-buffer graphs. |
| `fake/` | `FakeGpu`, `FakeContext`, `FakeStream`, `FakeQueue`, `FakeGraph`, `FakeModule`, `FakeKernel`, `FakeCaller` | Deterministic stepped device (`feature = "fake"`) with no wall clock, capacity limits, fault injection, and call logs. |
| Root modules | `Args`, `Launch`, `Dim3`, `GpuError`, `ModuleCache`, `Fingerprint`, `ShapeHasher`, `TensorMap`, `TiledMap` | Typed kernel arguments, unified error type, content-hashed disk module cache, shape fingerprinting, and TMA descriptor validation. |

## Public, modular, swappable building blocks

Every reusable coordination primitive in `euhedral-gpu` is public rather than hidden inside backend internals. Callers building custom backends, specialized caches, or alternative schedulers can compose or replace individual pieces directly:

- **`EvictionPolicy<K>` (`LruEviction`, `LfuEviction`)**: Swappable eviction strategy over dense slab indices. Both `GraphCache` and `SharedGraphCache` default to `LruEviction<K>` and accept `LfuEviction<K>` or any custom `EvictionPolicy<K>`. `CacheCore` and `KeyStates` are also public for custom cache wrappers.
- **`EventPool` (`SlotReservation`, `EventPin`, `EventQuery`)**: Reusable lock-free event slot allocator and sequence tracker usable by any backend that maps monotonic markers onto a fixed ring of reusable device events.
- **`SubmitGate` (`SharedSubmitGuard`, `ExclusiveSubmitGuard`)**: Zero-`unsafe`, writer-prioritized shared/exclusive atomic gate usable wherever concurrent plain operations must yield to serialized composite operations.
- **`RetirePool` (`RetirePoolSpec`, `RetireNotify`, `SlotNotify`, `Retirements`)**: Callback-fed `LatticeSource` decoupled from the backend through the narrow `RetireNotify` trait.
- **`SpanBook` (`Span`)**: Plain `O(1)` generation-checked timed-span slot book built on `IndexPool`.

## Backend traits and CUDA, Vulkan, and fake parity

All application and graph code targets the traits in `api/`:

- **`Gpu`**: Opens streams as lanes (`open_lanes`, `open_lanes_at`), reports fixed `DeviceAttributes` (`attributes`), reports sticky faults (`poisoned`), and drives `Sequence` passes (`record`, `rerecord`, `record_on`, `rerecord_on`, `fingerprint`, `update`, `unchanged`).
- **`Stream`**: Single-owner (`Send + !Sync`, `&mut self`) ordered queue submitter supporting `submit`, `mark`, `await_marker`, `arm_retirement_into`, `arm_retirement_notify`, `confirm_retired`, timed spans, `quiesce`, and `shared()`.
- **`Lane`**: Shared (`Send + Sync`, `&self`) handle extending `Timeline` and `LaneControl` with `submit`, `submit_marked`, `submit_marked_after`, `submit_held`, and `mark`.
- **`LaneEnqueue`, `LaneStream`, `Enqueue`**: Core device operations (`launch`, copies, `memset`, explicit `barrier`), lent driver stream or command buffer access (`raw_stream`), and value retention (`keep`, `keep_with`).
- **`Sequence` and `Graph`**: Multi-stream recurring capture closure and executable replay (`replay`, `replay_on`).
- **`Module` and `Kernel`**: Runtime loading from source or prebuilt image, kernel lookup with dynamic shared-memory opt-in (or Vulkan pipeline options via `VulkanModule::kernel_vulkan`), static local memory query, and occupancy query.
- **`RetireNotify`**: Narrow callback target delivered once per armed retirement with a backend status code.

`VulkanGpu` implements the full `Gpu`, `Stream`, `Lane`, `Module`, `Kernel`, `Sequence`, and `Graph` trait set over Vulkan 1.2+ with two deliberate backend differences:

- Independent operations within one submission never insert automatic barriers; callers insert explicit `LaneEnqueue::barrier()` or `memory_barrier(MemoryBarrier::...)` calls where data dependencies exist.
- Retirement delivery is driven non-blockingly by `VulkanGpu::poll_retirements()` (typically wired into `RetirePoolSpec::with_readiness`) querying timeline semaphores rather than by a driver-spawned callback thread. See [Vulkan backend](06-vulkan-backend.md).

`FakeGpu` mirrors `CudaGpu` semantics deterministically without GPU hardware or wall-clock timing:

- Enqueues operations into per-lane queues advanced explicitly by `step` or `run_until_idle`.
- Enforces the same marker-pool membership (`QueueId`), marker slot limits (`Err(GpuError::Busy)`), `DeviceAttributes` opt-in limits, `Poison` stickiness, and `LanePool::declare_dead` release behavior.
- Mirrors `CudaQueue`'s non-reentrancy rule with a thread-local `FakeExclusiveGuard` that panics deterministically if a closure re-enters the same lane while holding exclusive access (where `CudaQueue` would deadlock on `SubmitGate`).
- Tracks context retains/releases across re-opens through `FakeContext` (with one intentional difference: two concurrent `FakeContext::open` handles get separate memory spaces, whereas two concurrent CUDA opens share one primary context).

## Implementation anchors

- [crate root](../../euhedral-gpu/src/lib.rs): module declarations, public re-exports, and README doctest harness.
- [api/device.rs](../../euhedral-gpu/src/api/device.rs): `Gpu`, `DeviceAttributes`, `StreamOptions`, `StreamPriority`, `CompileOptions`, and `KernelOptions`.
- [api/stream.rs](../../euhedral-gpu/src/api/stream.rs): `Stream`, `Enqueue`, `RawStream`, `RetireTicket`, and `POISONED_STATUS`.
- [api/lane.rs](../../euhedral-gpu/src/api/lane.rs): `Lane`, `LaneEnqueue`, `LaneStream`, and `Lanes`.
- [api/graph.rs](../../euhedral-gpu/src/api/graph.rs) and [api/module.rs](../../euhedral-gpu/src/api/module.rs): `Sequence`, `Graph`, `Rerecorded`, `Module`, and `Kernel`.
- [cuda/mod.rs](../../euhedral-gpu/src/cuda/mod.rs), [vulkan/mod.rs](../../euhedral-gpu/src/vulkan/mod.rs), and [fake/mod.rs](../../euhedral-gpu/src/fake/mod.rs): backend roots.

This page omits stream gating protocols, event slot reclamation, graph caching internals, retirement shutdown mechanics, and Vulkan backend lifecycles. See [lanes and events](02-lanes-and-events.md), [graph capture and cache](03-graph-capture-and-cache.md), [retirement and faults](04-retirement-and-faults.md), [concurrency and ownership](05-concurrency-and-ownership.md), and [Vulkan backend](06-vulkan-backend.md).
