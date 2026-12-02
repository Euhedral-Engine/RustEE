# euhedral-memory

A location-agnostic memory and residency planner for the RustEE control plane, and CUDA allocation backends. It:
- reserve every consumer's room up front;
- fit or refuse;
- spill to pinned host memory by plan, not by failure;
- keep released pinned buffers in a capacity cache.

**Documentation.** See [`../wiki/using/memory-and-gpu/memory-planning.md`](../wiki/using/memory-and-gpu/memory-planning.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-memory/INDEX.md`](../wiki/internals/crates/euhedral-memory/INDEX.md) for this crate's implementation internals.

**Where it sits.** It builds on [`euhedral-core`](../euhedral-core) (`LatticeSource`, `RunnableFrame`: give-back orders are
frames), [`euhedral-data-structures`](../euhedral-data-structures) (lock-free queues),
[`euhedral-hardware-utils`](../euhedral-hardware-utils) (host memory snapshots),
[`euhedral-hashing`](../euhedral-hashing), and [`euhedral-graph`](../euhedral-graph) for markers. [`euhedral-gpu`](../euhedral-gpu)
builds on it: it takes this crate's shared `cuda::Driver` and `Device`, so both share one loaded driver and one primary
context. Feature `cuda` adds the CUDA backends, with the driver (`libcuda.so.1` on Linux, `nvcuda.dll` on Windows) loaded at run
time (no toolkit, no link-time dependency).

## Modules

| Module | Main types |
|---|---|
| [`planner`](src/planner.rs) | `Planner`, `LocationSpec` / `LocationKind` / `LocationId`, `OwnerSpec` / `OwnerId`, `Priority`, `Scope`, `Claim`, `Elastic`, `ClaimResult`, `GiveBack` and the `GiveBacks` lattice source, `Snapshot`, `LeakReport`. |
| [`admission`](src/admission.rs) | `PlanRequest`, `PlanItem`, `Admission`, `Placed`, `Reservation`. |
| [`arena`](src/arena.rs) | `SlotArena` / `SlotLease`, `ScratchArena` / `ScratchLease`, `BackendCalls`. |
| [`tiers`](src/tiers.rs) | `TierPool`, `Mover` and the `Moves` lattice source, `ResidentId`, `MoveDone`, the `Copier` trait (plain and `start_pitched` copies), `PitchedCopy`, `HostCopier`, `MarkerRetired`. |
| [`backend`](src/backend.rs) | The `Backend` trait, `Block`, `Allocation`, `Reaper` and `Retired`. |
| [`deferred`](src/deferred.rs) | `DeferredCalls` (a `LatticeSource` of key frames), `Deferral`/`WeakDeferral` (its producer handles), `Ticket`, `Place`, `Bounds`: blocking driver calls held for a moment with nothing in flight. |
| [`host`](src/host.rs) | `HostMemory` (`total`, `available`, `HostMemory::from_snapshot`) and `probe_host_memory()`: probes effective physical host memory limits and availability via `euhedral-hardware-utils` with no embedded reserve policy. |
| [`fake`](src/fake.rs) (feature `fake`) | `FakePinnedHost` and `PINNED_MIN_CLASS`: a deterministic pinned-host `Backend` backed by real host memory with power-of-two size classes (minimum 64 KiB), live allocation count, held/peak byte accounting, optional capacity limits, failure injection, and address/size validation on free. |
| [`io`](src/io.rs) (feature `io`) | `HostSlotLease`, `HostAllocation`, and `IoLoanError`: host-backed wrappers over `SlotLease` and `Allocation` implementing `euhedral_io::IoMemory` so `AsyncIo::read_into` can read directly into pinned host loans without an extra copy. |
| [`cuda`](src/cuda/mod.rs) (feature `cuda`) | `Driver` (`Driver::shared()`: the process's one loaded driver; `Driver::symbol`: entry points beyond its table; `Driver::primary_context_active`: whether a device's context is held, false once every `Device` is released), `Device` (primary context, `import_fd` for memory another API exported as an fd or NT handle), `DeviceMemory`, `StreamPool`, `Vmm` (shareable-handle export: a POSIX fd on Linux, an NT handle on Windows), `loader::Library` (the one dynamic-loader wrapper), `PinnedHost`, `StreamCopier` (the tiers' device copies). |

## Key concepts

- **Plan once, allocate once, reuse.**
  - A session's working set (pools of equal slots, scratch, staging, pinned host slots) is admitted and allocated
    once.
  - It is handed out as arena leases through lock-free free lists. In the steady state nothing reaches a backend;
    `Planner::calls` counts what does.
  - Real allocations and frees happen at a session's start and end, at a size change and at idle release.
- **Locations are alike.** A device, pinned host and pageable host are all budgets the same API claims against. Each has
  a capacity (what this process may hold) and a reserve (always left free).
- **Owners have lifetimes.**
  - An owner is a static name, a priority, a `Scope` (`Process`, `Epoch`, `Plan`, `Lease`) and an optional parent.
  - `end_owner` and `end_scope` end a tree of owners and report what it still holds: the leak check.
  - `check_baseline` compares with an earlier `Snapshot`.
- **Claims are values.** A `Claim` gives its bytes back when dropped, so it travels with the memory it accounts for and
  dies with it.
- **Elastic holdings give back on order.** `claim_or_reclaim` takes room from lower-priority elastic owners: lowest
  priority first, then the biggest holder. The orders are frames of the planner's `GiveBacks` source and run the owner's
  handler. The planner calls nobody and waits for nothing.
- **Admission before allocation.** `admit` places a plan's items at their preferred locations, then spills the spillable
  ones, then cuts optional ones, both lowest priority first. Otherwise it refuses with a `Shortfall`. An admitted plan's
  `Reservation` gives its allocations their claims.
  - A tiered item (`PlanItem::tiered`) is a set of equal units over an ordered list of locations, fastest first (a
    device, pinned host memory, a window onto a file): its required units go to the first location as above; the rest
    fill the first location with free room, then the next, highest priority first, and what fits nowhere is left out
    (`Admission::tiers`). The fast tier is filled first, and only what cannot fit is refused.
- **Tiers move memory by plan.** A `TierPool` is one planned allocation at a location, cut into slots; a `Mover`
  keeps each owner's residents in the fastest tier their priority earns and moves them by asynchronous copies
  (`Copier`: host `memcpy`, CUDA stream copies, or a lane's `Marker` as the completion test).
  - The destination slot is claimed before a copy starts and the source released after it completes: the owner holds
    both while the bytes are in flight, and the location totals never change (slots only change hands).
  - A resident placed in a full tier spills the lowest-priority one there; spilled residents come back, highest
    priority first, as slots free up. Pairs no copier joins go through a staging tier in two hops.
  - Free slots, and the slots of residents that can spill, are elastic: a higher-priority claim orders them back, and
    the mover's give-back handler retires free slots, then spills residents and retires their slots.
  - Completions reach owners as frames of the `Moves` source; releasing a resident mid-move cancels it. `request` and `pull` do no heavy work (querying every copy, reconciling resident heaps, submitting copies): while `Mover::pump_due` a `request` pushes a pump frame (a `pull` pushes nothing and hands no pump frame out) whose `execute` is `Mover::pump` (copies retired, second hops, spilled residents brought home).
- **Blocking frees wait for a moment with nothing in flight.** On the CUDA driver, `cuMemFree`, `cuMemFreeHost`,
  `cuMemHostUnregister` and `cuModuleLoadDataEx` wait for the kernels running when they are called, and make every other
  stream's `cuEventRecord` wait with them, on whichever thread the call is made (measured: 370 ms for a 400 ms spin;
  `euhedral-gpu/tests/cuda_marker_ring.rs`). `cuMemHostAlloc` and `cuMemHostRegister` hold the driver for their own length
  (64 MiB: 14.5 and 5.7 ms; 1 GiB: 180 and 89 ms), which no deferral can move: they belong at build time, in pieces.
  `cuModuleUnload` and `cuCtxSynchronize` make only their caller wait. `Reaper` waits for the device to finish with one
  buffer, which is not enough: the call stalls the others. `Device::attach_deferral` gives a device a `DeferredCalls`;
  `DeviceMemory::free`, `PinnedHost::trim`, dropping an `Imported` mapping and euhedral-gpu's module unload then queue
  their call (with the bytes it gives back) instead of making it where the memory is dropped. The source makes the queue
  as one blocking key frame when its lane pool has nothing in flight (`LanePool::idle`: every lane's last marker reached),
  or when queued device bytes or the oldest call's age pass a bound, or when a thread asked with `drain_soon` (a forced drain stalls the markers for as long as the kernels
  running at that moment). `defer` and `drain_soon` only queue and set a flag: the frame is pushed by the next `request` a worker makes on the source, never from the
  producer's thread and never by a `pull`. A free waits for that request; a worker with nothing to do asks again on every cycle. The receiver must be a
  vertex of the lattice whose workers visit the source: one that requests once and is never visited again never gets a later call, so frees never drain
  and `drain_soon` and the bounds do nothing. An allocation that fails with out-of-memory (`DeviceMemory`, `PinnedHost`, `Vmm::alloc_vmm`,
  `StreamPool`) makes the queued calls through a ticket and tries once more; `pending_bytes(Place)` is the memory a planner may
  count as certain reclaim (a lane's worker counts it and calls `drain_soon`, it does not drain); `free_blocks` reports that a free no longer waits when a deferral is attached. Measured not to
  hold up another stream's marker: `cuMemAlloc`, `cuMemAllocAsync`/`cuMemFreeAsync`, stream and event create/destroy,
  `cuGraphInstantiateWithFlags`/`cuGraphExecDestroy`/`cuGraphDestroy`, `cuTexObjectCreate`/`Destroy`, the VMM calls and
  `cuMemGetInfo`.
- **No locks.** Budgets are CAS loops on atomics. Owner slots, give-back orders, the reaper and the caches are lock-free
  queues. `Reaper::reap` has one consumer at a time (a second `reap` returns 0 at once), frees the retired prefix of
  its queue in order and keeps an unretired head at the front. A long driver free runs on the worker that reaps;
  `Device::attach_deferral` keeps frees off busy moments.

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
let slot = slots.lease().unwrap(); // no allocation: a free-list pop
drop(slot);
drop((slots, reservation));
assert!(planner.end_owner(plan).is_clean());
```

## Build and test

```sh
mise exec -- cargo test -p euhedral-memory                       # planner, admission, arenas, tiers, fake pinned backend, pinned I/O (no device needed)
mise exec -- cargo test -p euhedral-memory --features fake       # explicit fake feature build
mise exec -- cargo test -p euhedral-memory --features "fake,io"  # explicit fake + io feature build
mise exec -- cargo test -p euhedral-memory --features cuda       # + the CUDA backends and stream-copy moves (skipped without a device)
mise exec -- cargo run --release -p euhedral-memory --features cuda --example alloc_sweep   # CUDA against Vulkan
mise exec -- cargo run --release -p euhedral-memory --features cuda --example copy_rate     # pinned host <-> device copy example
```
The device tests are in `tests/cuda.rs` and the `cuda::backends` unit tests. A test that finds no driver or card prints `DEVICE-TEST-SKIPPED` through its `skip` function and returns, never silently. The `device` job of the pipeline (`.gitea/workflows/ci.yml`) runs them on the card, and `scripts/ci/device_check.py` fails the job on any such line.

