# System architecture

This page explains the role of `euhedral-memory` at Layer 5 of the workspace hierarchy, its downward-only crate dependencies, its module layout, and its Cargo feature gates. Arrows in the first diagram show allowed workspace crate dependencies. Arrows in the second diagram show module composition inside `euhedral-memory`.

## Layer 5 role and downward-only dependency graph

`euhedral-memory` provides location-agnostic memory planning, admission control, arena reuse, multi-tier residency movement, and dynamically loaded device memory backends for the RustEE control plane. Higher crates build on its `Planner`, `Backend`, `IoMemory`, and device handles (`cuda::Device` and `vulkan::VulkanDevice`) without duplicating budgeting or allocator machinery.

`tests/layering.rs` enforces a strict directed acyclic graph across workspace manifests. `euhedral-memory` sits at Layer 5 and depends only on Layers 0 through 4.

```mermaid
flowchart TB
    Mem["Layer 5: euhedral-memory (default, fake, cuda, vulkan, io features)"] --> Graph["Layer 4: euhedral-graph (Marker, Timeline, LanePool)"]
    Mem --> Core["Layer 3: euhedral-core (ControlPlaneLattice, Frame, LatticeSource)"]
    Mem --> Hw["Layer 2: euhedral-hardware-utils (host memory probe, topology)"]
    Mem --> Ds["Layer 1: euhedral-data-structures (PlainQueue, MpscQueue, SizeClassPool, LifecycleMutex)"]
    Mem --> Hash["Layer 0: euhedral-hashing (xxHash64 owner routing)"]

    Graph --> Core
    Core --> Hw
    Hw --> Ds
    Ds --> Hash
```

Solid arrows mark unconditional workspace dependencies. External platform bindings are feature-gated: `cuda` enables optional `libc` (Unix) or `windows-sys` (Windows) for dynamic library loading, and `vulkan` enables optional `ash` for dynamic Vulkan 1.2+ dispatch. Neither backend links a GPU toolkit or SDK at build time.

## Module layout

`euhedral-memory/src/lib.rs` re-exports the core planning, admission, arena, tier, backend, deferred-call, host-probe, and host-I/O types at the crate root. Feature-gated backend modules live under `euhedral_memory::fake`, `euhedral_memory::cuda`, and `euhedral_memory::vulkan`.

```mermaid
flowchart LR
    Lib["src/lib.rs (crate root re-exports)"]
    Planner["planner.rs"]
    Admission["admission.rs"]
    Arena["arena.rs"]
    Tiers["tiers.rs"]
    Backend["backend.rs"]
    Deferred["deferred.rs"]
    Host["host.rs"]
    Io["io.rs"]
    Fake["fake.rs (feature = fake)"]
    Cuda["cuda/ (feature = cuda)"]
    Vulkan["vulkan/ (feature = vulkan)"]

    Lib --> Planner
    Lib --> Admission
    Lib --> Arena
    Lib --> Tiers
    Lib --> Backend
    Lib --> Deferred
    Lib --> Host
    Lib --> Io
    Lib -.->|"feature = fake"| Fake
    Lib -.->|"feature = cuda"| Cuda
    Lib -.->|"feature = vulkan"| Vulkan
```

Solid arrows show modules compiled unconditionally. Dashed arrows show feature-gated backend modules.

| Module | Main public types | Responsibility |
|---|---|---|
| `planner` | `Planner`, `LocationSpec`, `LocationKind`, `LocationId`, `OwnerSpec`, `OwnerId`, `Priority`, `Scope`, `Claim`, `Elastic`, `ClaimResult`, `GiveBack`, `GiveBacks`, `Snapshot`, `LeakReport` | Atomic budget tracking per location, owner lifetime trees, elastic reclamation through a pullable `LatticeSource`, and leak detection. |
| `admission` | `PlanRequest`, `PlanItem`, `Admission`, `Placed`, `Reservation`, `Tiers` | Up-front placement of required, spillable, optional, and tiered working sets before any backend allocation runs. |
| `arena` | `SlotArena`, `SlotLease`, `ScratchArena`, `ScratchLease`, `BackendCalls` | Lock-free sub-allocation of pre-admitted slot pools and scratch regions so steady-state work avoids backend allocation calls. |
| `tiers` | `TierPool`, `Mover`, `MoverOptions`, `Moves`, `ResidentId`, `MoveDone`, `Copier`, `PitchedCopy`, `HostCopier`, `MarkerRetired` | Priority-ordered placement across tiered locations, spill and promotion scheduling, and completion delivery as frames of the `Moves` source. |
| `backend` | `Backend`, `Block`, `Allocation`, `AllocError`, `Reaper`, `Retired` | Uniform allocation seam implemented by device and host backends, plus ordered retirement-gated freeing via `Reaper`. |
| `deferred` | `DeferredCalls`, `Deferral`, `WeakDeferral`, `Ticket`, `Place`, `Bounds` | Pullable `LatticeSource` holding blocking driver frees and unloads until lanes are idle or configured byte/age bounds trigger. |
| `host` | `HostMemory`, `probe_host_memory` | Queries effective physical host memory capacity and availability through `euhedral-hardware-utils`. |
| `io` | `IoMemory`, `HostSlotLease`, `HostAllocation`, `IoLoanError` | Caller-owned host memory contract (stable address and length, safe to leak on transport fault) for zero-copy direct I/O and DMA. |
| `fake` | `FakePinnedHost`, `PINNED_MIN_CLASS` | Deterministic pinned-host `Backend` backed by real host memory with size-class rounding, capacity limits, and failure injection. |
| `cuda` | `Driver`, `Device`, `DeviceMemory`, `StreamPool`, `Vmm`, `VmmBlock`, `PinnedHost`, `StreamCopier`, `ShareableHandle`, `Imported` | Runtime-loaded CUDA driver lifecycle, device and pinned-host `Backend` implementations, VMM handle export/import, and stream-copy `Copier`. |
| `vulkan` | `VulkanDevice`, `VulkanDeviceOptions`, `BufferTable`, `BufferRegion`, `VulkanDeviceMemory`, `VulkanPinnedHost`, `StagingRing`, `StagingChunk`, `ExternalVulkanBuffer`, `ShareableHandle`, `import_external_memory`, `VulkanError` | Runtime-loaded Vulkan 1.2+ device lifecycle, lock-free address-to-buffer tables, device/pinned-host `Backend` slab allocators, non-blocking host staging rings, and cross-API external memory import. |

## Feature gates

| Feature | Default | Dependencies enabled | What it exposes |
|---|---|---|---|
| `default` | Enabled | None beyond core workspace layers | Planning, admission, arenas, tiers, `Backend`/`Reaper`, `DeferredCalls`, `HostMemory`, and `IoMemory`. |
| `fake` | Off | None | `euhedral_memory::fake` (`FakePinnedHost`) for deterministic tests without GPU hardware. |
| `cuda` | Off | `libc` (Unix) / `windows-sys` (Windows) | `euhedral_memory::cuda` loaded dynamically at run time (`dlopen` / `LoadLibrary`). |
| `vulkan` | Off | `ash` | `euhedral_memory::vulkan` loaded dynamically at run time via `ash::Entry::load`. |
| `io` | Off | None | Backwards-compatible no-op feature; `euhedral_memory::io` is always compiled. |

Both `cuda` and `vulkan` can be enabled together in one build. When both are active, `cuda::Vmm::export_fd` and `vulkan::import_external_memory` share the same physical device memory through platform `ShareableHandle` values.

## Seams for higher layers

`euhedral-memory` exposes narrow seams so higher crates can build asynchronous execution, transfer, and I/O layers without circular dependencies:

- **Device handle sharing:** `cuda::Device` and `vulkan::VulkanDevice` expose raw handles, queue families, queried limits, and lock-free `BufferTable` lookups so higher layers share one logical device and address registry.
- **Retirement tokens:** `backend::Retired` and `tiers::MarkerRetired` build on `euhedral-graph`'s `Timeline` and `Marker` traits so higher layers plug in any queue completion signal without coupling `euhedral-memory` to a specific execution scheduler.
- **Host I/O loans:** `io::IoMemory` decouples pinned host allocations (`HostAllocation`, `HostSlotLease`) from any transport layer that needs stable host pointers across asynchronous transfers.

## Implementation anchors

- [src/lib.rs](../../euhedral-memory/src/lib.rs): module declarations, crate-root re-exports, and README doctest harness.
- [Cargo.toml](../../euhedral-memory/Cargo.toml): Layer 5 dependency declarations and feature flags.
- [src/planner.rs](../../euhedral-memory/src/planner.rs) and [src/admission.rs](../../euhedral-memory/src/admission.rs): atomic budgeting, elastic `GiveBacks`, and up-front admission.
- [src/arena.rs](../../euhedral-memory/src/arena.rs) and [src/tiers.rs](../../euhedral-memory/src/tiers.rs): arena leases and tiered residency movement.
- [src/backend.rs](../../euhedral-memory/src/backend.rs) and [src/deferred.rs](../../euhedral-memory/src/deferred.rs): `Backend` trait, `Reaper`, and `DeferredCalls`.
- [src/host.rs](../../euhedral-memory/src/host.rs), [src/io.rs](../../euhedral-memory/src/io.rs), and [src/fake.rs](../../euhedral-memory/src/fake.rs): host probe, `IoMemory` seam, and fake pinned-host backend.
- [src/cuda/mod.rs](../../euhedral-memory/src/cuda/mod.rs) and [src/vulkan/mod.rs](../../euhedral-memory/src/vulkan/mod.rs): CUDA and Vulkan backend roots.

This page omits internal Vulkan device lifecycles, slab allocation internals, `BufferTable` sequence synchronization, staging ring mechanics, and external memory import details. See [Vulkan memory and staging](02-vulkan-memory-and-staging.md).
