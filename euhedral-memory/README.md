# euhedral-memory

A memory and residency planner for the RustEE control plane, with CUDA and Vulkan backends. It:
- reserves every consumer's room up front;
- fits the plan or refuses it;
- spills to pinned host memory by plan, not by failure;
- keeps released pinned buffers in a capacity cache.

**Documentation.** See [`../wiki/using/memory-and-gpu/memory-planning.md`](../wiki/using/memory-and-gpu/memory-planning.md) for application usage and contracts, [`../docs/euhedral-memory/README.md`](../docs/euhedral-memory/README.md) for architecture and Vulkan memory/staging guides, and [`../wiki/internals/crates/euhedral-memory/INDEX.md`](../wiki/internals/crates/euhedral-memory/INDEX.md) for contributor reference.

**Where it sits.** It builds on [`euhedral-core`](../euhedral-core), [`euhedral-data-structures`](../euhedral-data-structures),
[`euhedral-hardware-utils`](../euhedral-hardware-utils), [`euhedral-hashing`](../euhedral-hashing) and
[`euhedral-graph`](../euhedral-graph). Crates above it build on it and share its `cuda::Driver`, `cuda::Device`, and `vulkan::VulkanDevice`. Feature `cuda` adds the CUDA backends and feature `vulkan` adds the Vulkan device module; both load their platform driver or Vulkan loader at run time, so no toolkit or SDK is needed to build.

## Modules

| Module | Main types |
|---|---|
| [`planner`](src/planner.rs) | `Planner` (`priority_of`, `room`), `LocationSpec` / `LocationKind` / `LocationId`, `OwnerSpec` / `OwnerId`, `Priority`, `Scope`, `Claim`, `Elastic`, `ClaimResult`, `GiveBack` and the `GiveBacks` source, `Snapshot`, `LeakReport`. |
| [`admission`](src/admission.rs) | `PlanRequest`, `PlanItem`, `Admission`, `Placed`, `Reservation`. |
| [`arena`](src/arena.rs) | `SlotArena` / `SlotLease`, `ScratchArena` / `ScratchLease`, `BackendCalls`. |
| [`tiers`](src/tiers.rs) | `TierPool`, `Mover`, `MoverOptions`, `MoverOptionsError`, and the `Moves` lattice source, `ResidentId`, `MoveDone`, the `Copier` trait (plain and `start_pitched` copies), `PitchedCopy`, `HostCopier`, `MarkerRetired`. |
| [`backend`](src/backend.rs) | The `Backend` trait, `Block`, `Allocation`, `Reaper` and `Retired`. |
| [`deferred`](src/deferred.rs) | `DeferredCalls`, `Deferral`/`WeakDeferral`, `Ticket`, `Place`, `Bounds`: blocking driver calls held until the device is idle. |
| [`host`](src/host.rs) | `HostMemory` (`total`, `available`, `HostMemory::from_snapshot`) and `probe_host_memory()`: reads the host memory limit and what is available. It sets no reserve. |
| [`fake`](src/fake.rs) (feature `fake`) | `FakePinnedHost` and `PINNED_MIN_CLASS`: a pinned-host `Backend` backed by real host memory, with allocation counts, held and peak bytes, optional capacity limits and failure injection. |
| [`loader`](src/loader.rs) | `Library`: opens a system library by name or absolute path at run time and resolves its symbols; `search_candidates` and `open_first` find one by an explicit path, an environment variable and a default name, in that order. Always built (no feature). |
| [`io`](src/io.rs) | `IoMemory`, `HostSlotLease`, `HostAllocation`, and `IoLoanError`: the caller-owned host memory contract (stable pointer and length, safe to leak on fault) and host-backed wrappers over `SlotLease` and `Allocation` for direct DMA and I/O without an intermediate copy. |
| [`layout`](src/layout.rs) | `PlaneLayout`, `PitchedLayout`, `LayoutError`, and `MAX_PLANES`: backend-neutral pitched 2D plane and multi-plane buffer layout geometry (`Copy`, `Send + Sync`). |
| [`cuda`](src/cuda/mod.rs) (feature `cuda`) | `Driver` (`Driver::shared()`, `Driver::symbol`, `Driver::primary_context_active`: false once every `Device` is released), `Device` (`import_fd` imports memory another API exported, `reclaim_deferred`), `cuda::backends` (`DeviceMemory`, `StreamPool`, `Vmm`, `VmmBlock`, `PinnedHost`, `PINNED_MIN_CLASS`), `cuda::pitched` (`PitchedAllocation`), `cuda::external_semaphore` (`ExternalSemaphore`), `cuda::copier` (`StreamCopier`), `cuda::loader` (a re-export of `loader` plus `DRIVER_LIBRARY`). |
| [`vulkan`](src/vulkan/README.md) (feature `vulkan`) | `VulkanDevice` (`open`, `from_raw`, `device_count`, `find_memory_type`, `device_buffers`, `host_buffers`, queue and raw-handle accessors), `BufferTable`, `BufferRegion`, `VulkanDeviceMemory`, `VulkanPinnedHost`, `VulkanMemoryOptions`, `ExternalVulkanBuffer`, `ExportableVulkanTimelineSemaphore`, `ShareableHandle`, `import_external_memory`, `StagingRing`, `StagingRingOptions`, `StagingChunk`, `VulkanDeviceOptions`, `VulkanDeviceProperties`, `VulkanFeatureSupport`, `VulkanQueueFamily`, `VulkanQueueSelection`, `select_queue_families`, `VulkanRawDevice`, `VulkanError`. |

## Key concepts

- **Plan once, allocate once, reuse.** A session's working set (pools of equal slots, scratch, staging, pinned host slots) is admitted and allocated once, then handed out as arena leases. `Planner::calls` counts the calls that reach a backend.
- **Locations are alike.** A device, pinned host and pageable host are all budgets the same API claims against. Each has a capacity (what this process may hold) and a reserve (always left free).
- **Owners have lifetimes.** An owner is a static name, a priority, a `Scope` (`Process`, `Epoch`, `Plan`, `Lease`) and an optional parent. `end_owner` and `end_scope` end a tree of owners and report what it still holds (the leak check). `check_baseline` compares with an earlier `Snapshot`.
- **Claims are values.** A `Claim` gives its bytes back when dropped, so it travels with the memory it accounts for.
- **Elastic holdings give back on order.** `claim_or_reclaim` takes room from lower-priority elastic owners, lowest priority first; among equals, the biggest holder gives first. The orders are frames of the planner's `GiveBacks` source and run the owner's handler.
- **Admission before allocation.** `admit` places a plan's items at their preferred locations, then spills the spillable ones, then cuts optional ones, both lowest priority first. Otherwise it refuses with a `Shortfall`. An admitted plan's `Reservation` gives its allocations their claims.
  - A tiered item (`PlanItem::tiered`) is a set of equal units over an ordered list of locations, fastest first. The required units go to the first location; the rest fill the free room location by location. What fits nowhere is left out (`Admission::tiers`).
- **Tiers move memory by plan.** A `TierPool` is one planned allocation at a location, cut into slots. A `Mover` keeps each owner's residents in the fastest tier their priority earns and moves them by asynchronous copies (`Copier`: host `memcpy`, CUDA stream copies, or a lane's `Marker`). A pair of tiers that no copier joins goes through a staging tier.
  - A resident placed in a full tier spills the lowest-priority one there. Spilled residents come back, highest priority first, as slots free up.
  - Completions reach owners as frames of the `Moves` source. Releasing a resident mid-move cancels it.
- **Blocking frees are deferred.** On the CUDA driver, freeing memory and loading modules make every stream on the context wait; unloading a module makes only its caller wait. `Device::attach_deferral` gives a device a `DeferredCalls`, and `DeviceMemory::free`, `PinnedHost::trim`, dropping an `Imported`, `PitchedAllocation`, or `ExternalSemaphore`, and any call queued with `Deferral::defer` (from `DeferredCalls::handle`) then wait in the queue. The queue runs when the device is idle (`LanePool::idle`), when queued bytes or the oldest call's age pass a `Bounds` limit, or after `drain_soon`. Attach the `DeferredCalls` source to a lattice whose workers keep calling `request` on it, or frees never run. An allocation that fails with out-of-memory runs the queued calls and tries once more. `pending_bytes(Place)` is the memory a planner may count as reclaimable.
- **Thread safety.** `Planner`, claims and arenas are safe to use from any thread. `Reaper::reap` has one caller at a time; a second concurrent `reap` returns 0 at once. `Reaper` frees buffers in order as their `Retired` tokens settle.

```rust
use euhedral_memory::{
    LocationKind, LocationSpec, OwnerSpec, Placed, PlanItem, PlanRequest, Planner, Priority, Scope, SlotArena,
};

const GIB: u64 = 1 << 30;
let planner = Planner::new([
    LocationSpec { kind: LocationKind::Device { ordinal: 0 }, capacity: 16 * GIB, reserve: 700 << 20 },
    LocationSpec { kind: LocationKind::HostPinned, capacity: 32 * GIB, reserve: 0 },
]);
let dev = planner.location(LocationKind::Device { ordinal: 0 }).unwrap();
let pinned = planner.location(LocationKind::HostPinned).unwrap();

// Something else holds 9 GiB: the spillable buffer moves to pinned host memory before any optional consumer is cut.
let other = planner.open_owner(OwnerSpec::new("other process", Priority(200), Scope::Lease(1)));
let _lease = planner.claim(other, dev, 9 * GIB, "lease").unwrap();

let plan = planner.open_owner(OwnerSpec::new("plan", Priority(100), Scope::Plan(1)));
let request = PlanRequest {
    owner: plan,
    items: vec![
        PlanItem::required("slots", dev, 3 * GIB),
        PlanItem::optional("consumer a", Priority(80), dev, GIB),
        PlanItem::optional("consumer b", Priority(20), dev, 2 * GIB),
        PlanItem::required("spillable buffer", dev, 4 * GIB).spills_to(vec![(dev, GIB / 2), (pinned, 4 * GIB)]),
    ],
};
let admitted = planner.admit(&request).unwrap();
assert_eq!(admitted.placed, [Placed::Preferred, Placed::Preferred, Placed::Dropped, Placed::Spilled]);

// The plan allocates once, from its reservation, and reuses slots for the session's life.
let mut reservation = admitted.reservation.unwrap();
let claim = reservation.take(plan, dev, 3 * GIB, "slots").unwrap();
let slots = SlotArena::new(0, GIB / 8, 24, claim);
let slot = slots.lease().unwrap();
drop(slot);
drop((slots, reservation));
assert!(planner.end_owner(plan).is_clean());
```

## Build and test

```sh
mise exec -- cargo test -p euhedral-memory                       # no device needed
mise exec -- cargo test -p euhedral-memory --features fake       # explicit fake feature build
mise exec -- cargo test -p euhedral-memory --features cuda       # + the CUDA backends and stream-copy moves (skipped without a device)
mise exec -- cargo test -p euhedral-memory --features vulkan     # + the Vulkan device backend (live test skipped without a Vulkan 1.2+ device)
mise exec -- cargo run --release -p euhedral-memory --features cuda --example alloc_sweep   # CUDA against Vulkan
mise exec -- cargo run --release -p euhedral-memory --features cuda --example copy_rate     # pinned host <-> device copy example
```
The device tests are in `tests/cuda.rs`, the `cuda::backends` unit tests, `tests/vulkan_device.rs`, and `tests/vulkan_memory.rs`. A test that finds no driver, loader, or card prints `DEVICE-TEST-SKIPPED` through its `skip` function and returns, never silently. The `device-bazel` job of the pipeline (`.gitea/workflows/ci.yml`) runs CUDA, Vulkan, and CUDA-to-Vulkan external-memory tests on the card with `bazel test --config=ci --config=gpu`, which sets both `EUHEDRAL_DEVICE_REQUIRED=1` and `EUHEDRAL_VULKAN_REQUIRED=1` (and forwards `VK_ICD_FILENAMES` and `VK_DRIVER_FILES`) so any CUDA or Vulkan skip fails the test.

