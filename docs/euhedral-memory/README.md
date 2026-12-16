# `euhedral-memory` architecture

Start with the system architecture overview, then open the Vulkan memory and staging page for backend allocation, address translation, staging rings, and cross-API external memory lifecycles. These pages describe the contracts, ownership domains, synchronization boundaries, and runtime flows of `euhedral-memory`.

## Reading order

| Order | Document | Main question |
|---|---|---|
| 1 | [System architecture](01-system-architecture.md) | How do Layer 5 crate dependencies, planner and residency modules, backend seams, and optional feature gates (`fake`, `cuda`, `vulkan`, `io`) fit together? |
| 2 | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) | How do `VulkanDevice` ownership, queue selection, slab allocators, lock-free `BufferTable` lookups, `StagingRing` chunk recycling, and external memory import work? |

## Subsystem map

Arrows show how planning, allocation, movement, and device-memory lookup operations flow across `euhedral-memory` subsystems and into `ControlPlaneLattice`. Dashed arrows show optional feature-gated backends or cold-path interactions.

```mermaid
flowchart TB
    Planner["planner.rs (Planner, Claim, GiveBacks)"]
    Admission["admission.rs (PlanRequest, Admission, Reservation)"]
    Arena["arena.rs (SlotArena, ScratchArena)"]
    Tiers["tiers.rs (TierPool, Mover, Moves, Copier)"]
    Backend["backend.rs (Backend trait, Block, Allocation, Reaper)"]
    Deferred["deferred.rs (DeferredCalls, Deferral)"]
    HostIo["host.rs and io.rs (HostMemory, IoMemory)"]
    Cuda["cuda/ (Driver, Device, Vmm, PinnedHost)"]
    Vulkan["vulkan/ (VulkanDevice, BufferTable, VulkanDeviceMemory, VulkanPinnedHost, StagingRing, ExternalVulkanBuffer)"]
    Fake["fake.rs (FakePinnedHost)"]
    Lattice["ControlPlaneLattice workers"]

    Admission -->|"reserves budgets"| Planner
    Arena -->|"holds"| Planner
    Tiers -->|"moves slots and claims"| Planner
    Tiers -->|"allocates backing slabs"| Backend
    Backend -.->|"feature = fake"| Fake
    Backend -.->|"feature = cuda"| Cuda
    Backend -.->|"feature = vulkan"| Vulkan
    Cuda -.->|"defers blocking frees"| Deferred
    Cuda -.->|"ShareableHandle export/import"| Vulkan
    HostIo -.->|"wraps pinned allocations"| Arena
    Planner <-->|"GiveBacks pull / request"| Lattice
    Tiers <-->|"Moves pull / request"| Lattice
    Deferred <-->|"DeferredCalls pull / request"| Lattice
```

## Quick lookup

| If you need to know... | Read |
|---|---|
| Which crates `euhedral-memory` can depend on, or what each module and feature gate provides | [System architecture](01-system-architecture.md) |
| How `VulkanDevice::open` and `VulkanDevice::from_raw` differ in handle ownership and teardown | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) |
| How `VulkanDeviceMemory` and `VulkanPinnedHost` pool sub-allocations and register slabs | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) |
| How `BufferTable::lookup` resolves device and host addresses lock-free inside a `HotScope` | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) |
| How `StagingRing` recycles mapped chunks on `PlainQueue` without blocking waits | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) |
| How CUDA VMM allocations cross into Vulkan via `ShareableHandle` and `import_external_memory` | [Vulkan memory and staging](02-vulkan-memory-and-staging.md) |

Every page defines its own boundary and links to its implementation anchors in `euhedral-memory/src/`. Mermaid source stays inline in Markdown so compatible viewers render each diagram directly.

For application usage, public API contracts, and runnable examples, see [`euhedral-memory/README.md`](../../euhedral-memory/README.md).

## Maintaining the diagrams

Update the matching page in the same change whenever you modify module boundaries, feature gates, backend traits, `VulkanDevice` queue or handle rules, `BufferTable` synchronization, `StagingRing` reclamation, or external memory interop contracts.

Trace each changed arrow through its implementation anchor. State on every page whether arrows represent dependencies, ownership, callbacks, or state transitions. Keep optional and conditional paths visibly labeled.

Do not add measured speeds, hardware figures, file line counts, or delivery schedules to these pages. Use the source code for exact numeric defaults and branch conditions.
