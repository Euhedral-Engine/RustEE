# `euhedral-gpu` architecture

Start with the system architecture overview, then open the page for the subsystem you are changing. These pages describe the contracts, ownership domains, synchronization boundaries, and runtime flows of `euhedral-gpu`.

## Reading order

| Order | Document | Main question |
|---|---|---|
| 1 | [System architecture](01-system-architecture.md) | How do crate layers, subsystem folders, modular public building blocks, and backend traits (`CudaGpu`, `VulkanGpu`, and `FakeGpu`) fit together? |
| 2 | [Lanes and events](02-lanes-and-events.md) | How do owned `Stream` submitters, shared `Lane` handles, `SubmitGate`, and lock-free `EventPool` coordinate work and cross-lane markers? |
| 3 | [Graph capture and cache](03-graph-capture-and-cache.md) | How do shadow-stream `Sequence` capture, `GraphCache`, `SharedGraphCache`, `CacheCore`, `KeyStates`, and pluggable `EvictionPolicy` work? |
| 4 | [Retirement and faults](04-retirement-and-faults.md) | How do callback-fed `RetirePool`, `RetireNotify`, graceful and forced shutdown, sticky `Poison`, `declare_dead`, and context reopen work? |
| 5 | [Concurrency and ownership](05-concurrency-and-ownership.md) | Which threads touch each piece of state, what atomics and orderings guard every boundary, and what structural checks enforce safety? |
| 6 | [Vulkan backend](06-vulkan-backend.md) | How do `VulkanGpu`, timeline semaphores, `RetireQueue`, explicit synchronization2 barriers, staging/copy-back transfers, SPIR-V kernels, pooled `VulkanGraph` replay, and deferred teardown work? |

## Subsystem map

Arrows show how runtime operations flow across `euhedral-gpu` subsystems and into `ControlPlaneLattice`. Dashed arrows show optional or cold-path interactions.

```mermaid
flowchart TB
    Api["api/ (Gpu, Stream, Lane, Sequence, Graph, Module, Kernel)"]
    Lanes["lanes/ (SharedLanes, SubmitGate, Poison, SpanBook, GraphHold)"]
    Events["event_pool/ (EventPool, SlotReservation, EventPin)"]
    Cache["graph_cache/ (GraphCache, SharedGraphCache, CacheCore, EvictionPolicy)"]
    Retire["retire/ (RetirePool, RetireNotify, Continuation)"]
    Backends["cuda/, vulkan/, and fake/ (CudaGpu, VulkanGpu, FakeGpu)"]
    Lattice["ControlPlaneLattice workers"]

    Api -->|"implemented by"| Backends
    Backends -->|"marker slots (cuda/fake)"| Events
    Backends -->|"shared-lane gate and fault state"| Lanes
    Cache -->|"record, update, replay"| Api
    Cache -.->|"kept buffers on shared lanes"| Lanes
    Backends -->|"callback or timeline poll via RetireNotify"| Retire
    Retire <-->|"pull / request"| Lattice
```

## Quick lookup

| If you need to know... | Read |
|---|---|
| Which crates `euhedral-gpu` can depend on, or where a type lives | [System architecture](01-system-architecture.md) |
| Why `SubmitGate` exists, or why re-entering a lane under waits or `raw_stream()` fails | [Lanes and events](02-lanes-and-events.md) |
| How `EventPool` avoids skipped sequence holes and protects cross-lane `await_marker` calls | [Lanes and events](02-lanes-and-events.md) |
| How to plug a custom `EvictionPolicy` or `LfuEviction` into `GraphCache` / `SharedGraphCache` | [Graph capture and cache](03-graph-capture-and-cache.md) |
| Why `cuStreamAddCallback` is required and how `complete_gracefully` drains in-flight frames | [Retirement and faults](04-retirement-and-faults.md) |
| Every atomic ordering, Dekker fence, cold-path lock, and refusal contract in the crate | [Concurrency and ownership](05-concurrency-and-ownership.md) |
| How `VulkanGpu` handles timeline semaphores, explicit barriers, unpinned copy-backs, SPIR-V pipelines, pooled `VulkanGraph` replays, and deferred teardown | [Vulkan backend](06-vulkan-backend.md) |

Every page defines its own boundary and links to its implementation anchors in `euhedral-gpu/src/`. Mermaid source stays inline in Markdown so compatible viewers render each diagram directly.

For application usage, public configuration defaults, and runnable examples, see [`euhedral-gpu/README.md`](../../euhedral-gpu/README.md).

## Maintaining the diagrams

Update the matching page in the same change whenever you modify module boundaries, trait contracts, submission gating, event reclamation, graph caching, retirement delivery, or ownership rules.

Trace each changed arrow through its implementation anchor. State on every page whether arrows represent dependencies, ownership, callbacks, or state transitions. Keep optional and conditional paths visibly labeled.

Do not add measured speeds, hardware figures, file line counts, or delivery schedules to these pages. Use the source code for exact numeric defaults and branch conditions.
