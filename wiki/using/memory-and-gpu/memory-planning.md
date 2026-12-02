# Memory Budgets, Admission, Arenas, and Deferred Frees (`euhedral-memory`)

[`Planner`](../../../euhedral-memory/src/planner.rs) tracks memory capacity across device VRAM, pinned host RAM, and pageable host RAM using lock-free atomics. The planner decides placement and reclamation without allocating memory or blocking callers; [`Backend`](../../../euhedral-memory/src/backend.rs) implementations perform actual OS or driver allocations.

## Locations, Owners, Claims, and Elastic Reclamation

1. **Locations (`LocationSpec`):** Define each memory space (`LocationKind::Device { ordinal }`, `HostPinned`, `HostPageable`, or custom) with `capacity` (maximum bytes this process may hold; probe host RAM via [`probe_host_memory()`](../../../euhedral-memory/src/host.rs)) and `reserve` (headroom never touched by claims).
2. **Owners and Scopes (`OwnerSpec`, `Scope`):** Register consumers via `planner.open_owner(OwnerSpec::new(name, Priority(p), scope))` with lifetime `Scope::{Process, Epoch, Plan, Lease}` and an optional parent owner.
3. **Value-typed `Claim`:** `planner.claim(owner, location, bytes, tag)` returns a move-only [`Claim`](../../../euhedral-memory/src/planner.rs). Dropping `Claim` returns its bytes automatically -- embed `Claim` inside the buffer or arena struct it accounts for.
4. **Elastic holdings and `GiveBacks`:** Register caches or spillable pools as [`Elastic`](../../../euhedral-memory/src/planner.rs) holdings. Calling `planner.claim_or_reclaim(...)` reclaims room from lower-priority elastic owners (lowest `Priority` first, breaking ties by largest byte holder) by emitting [`GiveBack`](../../../euhedral-memory/src/planner.rs) frames from the planner's `GiveBacks` `LatticeSource`. Attach `planner.give_backs()` to the lattice so owner handlers run asynchronously.
5. **Leak verification:** Call `planner.end_owner(id)` or `planner.end_scope(scope)` on teardown and assert `report.is_clean()`, or compare against an earlier [`Snapshot`](../../../euhedral-memory/src/planner.rs) via `planner.check_baseline(&snap)`.

## Up-Front Admission (`Planner::admit`)

Place an entire session's working set before allocating a single byte via [`PlanRequest`](../../../euhedral-memory/src/admission.rs):

- **Placement order:** `planner.admit(&request)` places items at their preferred locations first; if tight, spills [`PlanItem::spills_to`](../../../euhedral-memory/src/admission.rs) items (lowest priority first), then drops [`PlanItem::optional`](../../../euhedral-memory/src/admission.rs) items (lowest priority first), or refuses the entire plan with `Err(Shortfall)` without mutating budgets.
- **Tiered items (`PlanItem::tiered`):** Splits equal-sized units across an ordered list of locations (fastest first): required units claim the primary tier, remaining units fill the fastest tier with room before spilling to slower tiers (highest priority first).
- **Taking claims:** Extract individual `Claim`s from the returned [`Reservation`](../../../euhedral-memory/src/admission.rs) via `reservation.take(owner, location, bytes, label)`.

## Arenas, Tiered Residency, and Zero-Copy Host I/O

- **`SlotArena` and `ScratchArena` ([`arena.rs`](../../../euhedral-memory/src/arena.rs)):** Carve one planned allocation + `Claim` into fixed-size [`SlotLease`](../../../euhedral-memory/src/arena.rs)s or power-of-two [`ScratchLease`](../../../euhedral-memory/src/arena.rs)s (`>= SCRATCH_MIN`) recycled via lock-free free lists. Inspect `planner.calls()` ([`BackendCalls`](../../../euhedral-memory/src/arena.rs)) in tests to verify zero steady-state backend allocations.
- **`TierPool` and `Mover` ([`tiers.rs`](../../../euhedral-memory/src/tiers.rs)):** Keeps `ResidentId` slots in the highest-priority tier available, moving data asynchronously through [`Copier`](../../../euhedral-memory/src/tiers.rs) (`HostCopier` or CUDA `StreamCopier`, including 2D pitched copies via `PitchedCopy`). Destination slots are claimed *before* starting a copy and source slots released *after* copy retirement; releasing a resident mid-move cancels the move cleanly. Attach the `Moves` `LatticeSource` to the lattice so `Mover::pump` key frames retire copies and promote spilled residents.
- **Pinned host I/O (`feature = "io"`, [`io.rs`](../../../euhedral-memory/src/io.rs)):** Wrap host-backed `SlotLease` or `Allocation` values in [`HostSlotLease`](../../../euhedral-memory/src/io.rs) or [`HostAllocation`](../../../euhedral-memory/src/io.rs) (which implement `euhedral_io::IoMemory`) to pass pinned host memory directly into `AsyncIo::read_into`, `AsyncIo::write_from`, or `euhedral_net::Piece::from_owned_memory` with zero intermediate copies.

## Backends, `Reaper`, and `DeferredCalls`

Under `feature = "cuda"` ([`cuda/mod.rs`](../../../euhedral-memory/src/cuda/mod.rs)), `euhedral-memory` provides four allocation backends over `Arc<Device>`:
- `DeviceMemory` (`cuMemAlloc` / `cuMemFree`)
- `StreamPool` (`cuMemAllocAsync` / `cuMemFreeAsync`, stream-ordered)
- `Vmm` (`cuMemCreate` virtual memory management, exportable as POSIX fd or Windows `HANDLE` for Vulkan interop, and `Device::import_fd` for the reverse direction)
- `PinnedHost` (`cuMemHostAlloc` capacity cache bucketed by power-of-two size classes `>= 64 KiB`, freed only on `trim()` or drop)

### Handling Context-Stalling CUDA Frees (`Reaper` and `DeferredCalls`)

1. **Wait for buffer retirement first (`Reaper`):** Push buffers still referenced by in-flight GPU work into [`Reaper`](../../../euhedral-memory/src/backend.rs) behind a `Retired` token (such as `MarkerRetired`). `Reaper::reap()` frees only the retired prefix; concurrent callers never block (`reap` returns `0` immediately if another thread is reaping).
2. **Prevent context-wide stalls (`DeferredCalls`):** On CUDA drivers, `cuMemFree`, `cuMemFreeHost`, `cuMemHostUnregister`, and `cuModuleLoadDataEx` synchronize active kernels across the entire primary context, stalling `cuEventRecord` on unrelated streams. Attach [`DeferredCalls`](../../../euhedral-memory/src/deferred.rs) via `device.attach_deferral(&deferred, &lanes)` so frees and module unloads queue instead of executing inline.

> [!IMPORTANT]
> Attach `DeferredCalls` to a lattice vertex whose workers continually visit and issue `request` calls (such as `ControlPlaneLattice::add_upstream` onto a poll-mode or dedicated worker set). **Never** attach `DeferredCalls` directly to a standalone executor terminal (`DefaultExecutor::input`) that requests `u64::MAX` once and never calls `request` again -- `DeferredCalls` emits drain key frames *only* inside worker `request` calls when `LanePool::idle()` holds, `Bounds` (`max_bytes = 512 MiB`, `max_age = 1 s`) are exceeded, or `drain_soon()` was requested.

When an allocation encounters `OUT_OF_MEMORY`, backends automatically call `DeferredCalls::run_through(ticket)` on the allocating thread (cold/setup path only) and retry once. Dropping `DeferredCalls` executes all remaining queued frees on the dropping thread.
