# Planner, Admission, Arenas & Tiers

## Lock-Free `Planner` and Elastic `GiveBacks` (`src/planner.rs`)

[`Planner`](../../../../euhedral-memory/src/planner.rs) tracks up to `MAX_LOCATIONS` (`8`) memory spaces (`LocationKind::{Device { ordinal }, HostPinned, HostPageable, Other}`), each bounded by `capacity - reserve` (`reserve` is permanently withheld from claims):

- **Generation-tagged `OwnerId` & `Scope` trees:** `open_owner(OwnerSpec)` pops an owner slot from a lock-free free-list queue (bumping its 16/32-bit generation so stale `OwnerId`s never alias a recycled slot), recording `Priority(u16)`, `Scope` (`Process`, `Epoch(u64)`, `Plan(u64)`, `Lease(u64)`), optional `parent: Option<OwnerId>`, and optional `GiveBackHandler`.
- **RAII `Claim`s & leak verification:** Budgets and per-owner totals update via lock-free atomic CAS loops. `Claim` is a move-only value whose `Drop` atomically returns its bytes to both its owner and location, so claims travel inside the arenas, reservations, or allocations they account for. `end_owner(id)` and `end_scope(scope)` end an owner subtree and return a `LeakReport` listing any live claims still outstanding; `snapshot()` and `check_baseline(&snap)` verify zero net drift across epochs.
- **Elastic reclamation (`Elastic` & `GiveBacks`):**
  - Lower-priority caches, tier pools, and leases register `Elastic` holdings.
  - When a higher-priority caller runs `claim_or_reclaim`, the planner never invokes callbacks inline or waits: it selects victim elastic holders **lowest `Priority` first, breaking ties by largest byte holder**, enqueues `GiveBack` orders, and exposes them through its `GiveBacks` `LatticeSource` (backed by a `SourceCell` consumer and banked `demand` -- producers only enqueue, never pushing directly outside `request`/`pull`).

## Whole-Plan `admit` and `PlanItem::tiered` (`src/admission.rs`)

[`Planner::admit`](../../../../euhedral-memory/src/admission.rs) places an entire working set (`PlanRequest`) atomically before a single backend byte is allocated:

1. **Preferred placement:** Attempts to place all required and optional items at their preferred `LocationId`.
2. **Spill (`Placed::Spilled`):** If preferred room is short, spills `spills_to(...)` items -- **lowest item priority first** -- to the first fallback `(LocationId, bytes)` that fits.
3. **Cut optional (`Placed::Dropped`):** If still short, drops optional items **lowest priority first**.
4. **Refuse (`Err(Shortfall)`):** If required items still cannot fit, aborts with zero budget side effects and reports the shortfall.
5. **Tiered items (`PlanItem::tiered`):** Expresses `N` equal-sized units across an ordered location list `[fastest, ..., slowest]`: required units claim the fastest tier (or fail); remaining units fill free headroom from fastest to slowest in descending priority order, omitting only units that fit nowhere (`Admission::tiers`).

Successful admission returns a `Reservation` holding the reserved `Claim`s; subsequent arena/pool constructors call `reservation.take(owner, location, bytes, label)` to slice out individual `Claim`s, and dropping an unused `Reservation` returns any unclaimed bytes automatically.

## Zero-Allocation Arenas (`src/arena.rs`)

[`SlotArena`](../../../../euhedral-memory/src/arena.rs) (fixed-size slots -> `SlotLease`) and [`ScratchArena`](../../../../euhedral-memory/src/arena.rs) (power-of-two buddy/class pieces -> `ScratchLease`) take one planned `Claim` + base address and recycle leases through lock-free queues (`MpmcQueue`), performing **zero** backend calls in steady state (`BackendCalls` / `Planner::calls` counts cold backend allocations/frees).

## `TierPool`, `Mover`, and the `Moves` Pump Key Frame (`src/tiers.rs`)

[`Mover`](../../../../euhedral-memory/src/tiers.rs) manages `ResidentId` data blocks across `TierPool`s (`Copier`: synchronous `HostCopier`, CUDA `StreamCopier` with 1D and 2D `PitchedCopy` support, or `MarkerRetired` over a `DeviceQueue` marker):

- **Dual-claim in-flight copy invariant:** Before starting an async copy of a resident from source tier `A` to destination tier `B`, `Mover` claims the destination slot in `B` **first** and releases the source slot in `A` **only after** the copy's retirement is confirmed. While bytes are in flight on DMA engines, the owner holds both slots and global location totals never change (slots merely change hands inside each `TierPool`).
- **Two-hop staging & priority spill/bring-back:** Placing a high-priority resident into a full fast tier automatically spills the lowest-priority resident there; when fast-tier slots free up, spilled residents promote back highest-priority first. Tier pairs with no direct `Copier` route automatically through an intermediate staging tier (e.g., `Device A -> HostPinned -> Device B`) in two async hops. Releasing a resident mid-move cancels remaining work safely, and free/spillable tier slots register as `Elastic` so higher-priority planner claims trigger automatic spills and slot retirement (`TierPool::restore` re-claims retired slots later).
- **`Moves` `LatticeSource` & `Mover::pump` key frame:** Neither `request` nor `pull` scans in-flight copies or reconciles priority heaps directly. While `Mover::pump_due()` is true, `Moves::request` pushes one reusable pump key frame (`KeySlot`, paced by `KeyPacing`; `pull` never pushes it) whose `execute` runs `Mover::pump()` (retiring completed copies, launching second hops, and promoting spilled residents) and queues `MoveDone` continuation frames handed out within banked demand.
