# Memory Budgets, Admission, Arenas, and Deferred Frees (`euhedral-memory`)

[`Planner`](../../../euhedral-memory/src/planner.rs) tracks memory capacity across device VRAM, pinned host RAM and pageable host RAM, and is safe to call from any thread. It decides placement and reclamation but allocates nothing; [`Backend`](../../../euhedral-memory/src/backend.rs) implementations perform actual OS or driver allocations.

## Locations, Owners, Claims, and Elastic Reclamation

1. **Locations (`LocationSpec`):** Define each memory space (`LocationKind::Device { ordinal }`, `HostPinned`, `HostPageable`, or custom) with `capacity` (maximum bytes this process may hold; probe host RAM via [`probe_host_memory()`](../../../euhedral-memory/src/host.rs)) and `reserve` (headroom never touched by claims).
2. **Owners and Scopes (`OwnerSpec`, `Scope`):** Register consumers via `planner.open_owner(OwnerSpec::new(name, Priority(p), scope))` with lifetime `Scope::{Process, Epoch, Plan, Lease}` and an optional parent owner.
3. **Value-typed `Claim`:** `planner.claim(owner, location, bytes, tag)` returns a move-only [`Claim`](../../../euhedral-memory/src/planner.rs). Dropping `Claim` returns its bytes automatically -- embed `Claim` inside the buffer or arena struct it accounts for.
4. **Elastic holdings and `GiveBacks`:** Register caches or spillable pools as [`Elastic`](../../../euhedral-memory/src/planner.rs) holdings. Calling `planner.claim_or_reclaim(...)` reclaims room from lower-priority elastic owners (lowest `Priority` first) by emitting [`GiveBack`](../../../euhedral-memory/src/planner.rs) frames. Attach `planner.give_backs()` to the lattice so owner handlers run.
5. **Leak verification:** Call `planner.end_owner(id)` or `planner.end_scope(scope)` on teardown and assert `report.is_clean()`, or compare against an earlier [`Snapshot`](../../../euhedral-memory/src/planner.rs) via `planner.check_baseline(&snap)`.

## Up-Front Admission (`Planner::admit`)

Place a session's working set before allocating via [`PlanRequest`](../../../euhedral-memory/src/admission.rs):

- **Placement order:** `planner.admit(&request)` puts items at their preferred locations; if tight, it spills [`PlanItem::spills_to`](../../../euhedral-memory/src/admission.rs) items, then drops [`PlanItem::optional`](../../../euhedral-memory/src/admission.rs) items (lowest priority first), or refuses the whole plan with `Err(Shortfall)` and changes no budget.
- **Tiered items (`PlanItem::tiered`):** Splits equal-sized units across locations, fastest first.
- **Taking claims:** Extract individual `Claim`s from the returned [`Reservation`](../../../euhedral-memory/src/admission.rs) via `reservation.take(owner, location, bytes, label)`.

## Arenas, Tiered Residency, and Zero-Copy Host I/O

- **`SlotArena` and `ScratchArena` ([`arena.rs`](../../../euhedral-memory/src/arena.rs)):** Carve one planned allocation and its `Claim` into fixed-size [`SlotLease`](../../../euhedral-memory/src/arena.rs)s or power-of-two [`ScratchLease`](../../../euhedral-memory/src/arena.rs)s (`>= SCRATCH_MIN`). Leases are safe to take and return from any thread.
- **`TierPool` and `Mover` ([`tiers.rs`](../../../euhedral-memory/src/tiers.rs)):** Keeps each `ResidentId` in the best tier with room and moves data asynchronously through a [`Copier`](../../../euhedral-memory/src/tiers.rs) (`HostCopier` or CUDA `StreamCopier`, including 2D copies via `PitchedCopy`). Releasing a resident mid-move cancels the move. Attach the `Moves` `LatticeSource` to the lattice so copies finish and spilled residents are promoted.
- **Pinned host I/O ([`io.rs`](../../../euhedral-memory/src/io.rs)):** [`IoMemory`](../../../euhedral-memory/src/io.rs) is defined unconditionally in `euhedral-memory` (and re-exported by `euhedral-io`). Wrap host-backed `SlotLease` or `Allocation` values in [`HostSlotLease`](../../../euhedral-memory/src/io.rs) or [`HostAllocation`](../../../euhedral-memory/src/io.rs) to pass pinned host memory directly into `AsyncIo::read_into`, `AsyncIo::write_from`, or `euhedral_net::Piece::from_owned_memory` without copying.

## Backends, `Reaper`, and `DeferredCalls`

Under `feature = "cuda"` ([`cuda/mod.rs`](../../../euhedral-memory/src/cuda/mod.rs)), `euhedral-memory` provides four allocation backends over `Arc<Device>`:
- `DeviceMemory` 
- `StreamPool` (stream-ordered)
- `Vmm` (virtual memory, exportable as a POSIX fd or Windows `HANDLE`; `Device::import_fd` imports one)
- `PinnedHost` (pinned host memory, released on `trim()` or drop)

### Handling Context-Stalling CUDA Frees (`Reaper` and `DeferredCalls`)

1. **Wait for buffer retirement first (`Reaper`):** Push buffers still used by in-flight GPU work into a [`Reaper`](../../../euhedral-memory/src/backend.rs) behind a `Retired` token (such as `MarkerRetired`). `Reaper::reap()` frees the buffers that have retired. If another thread is already reaping, it returns `0`.
2. **Prevent context-wide stalls (`DeferredCalls`):** On CUDA, freeing memory and loading modules stall every stream on the context. Attach [`DeferredCalls`](../../../euhedral-memory/src/deferred.rs) via `device.attach_deferral(&deferred, &lanes)` so frees and module unloads queue instead of running inline.

> [!IMPORTANT]
> Attach `DeferredCalls` with `ControlPlaneLattice::add_upstream`. Never attach it to a standalone executor terminal (`DefaultExecutor::input`): it frees only while workers keep calling `request`. It frees when `LanePool::idle()` holds, when its `Bounds` (`max_bytes = 512 MiB`, `max_age = 1 s`) are exceeded, or after `drain_soon()`.

When an allocation encounters `OUT_OF_MEMORY`, backends run the queued frees through `DeferredCalls::run_through(ticket)` on the allocating thread and retry once. Dropping `DeferredCalls` executes all remaining queued frees on the dropping thread.
