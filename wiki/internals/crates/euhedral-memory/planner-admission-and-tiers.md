# Planner, Admission, Arenas & Tiers

## Lock-Free `Planner` and Elastic `GiveBacks` (`src/planner.rs`)

[`Planner`](../../../../euhedral-memory/src/planner.rs) tracks up to `MAX_LOCATIONS` (`8`) memory spaces (`LocationKind::{Device { ordinal }, HostPinned, HostPageable, Other}`), each bounded by `capacity - reserve` (`reserve` is permanently withheld from claims):

- **Generation-tagged `OwnerId` & `Scope` trees:** `open_owner(OwnerSpec)` pops an owner slot from a lock-free LIFO `FreeIndexStack` (bumping its generation so stale `OwnerId`s never alias a recycled slot), recording `Priority(u16)`, `Scope` (`Process`, `Epoch(u64)`, `Plan(u64)`, `Lease(u64)`), optional `parent: Option<OwnerId>`, and optional `GiveBackHandler`.
- **RAII `Claim`s & leak verification:** Budgets and per-owner totals update via lock-free atomic CAS loops. `Claim` is a move-only value whose `Drop` atomically returns its bytes to both its owner and location, so claims travel inside the arenas, reservations, or allocations they account for. `end_owner(id)` and `end_scope(scope)` end an owner subtree and return a `LeakReport` listing any live claims still outstanding; `snapshot()` and `check_baseline(&snap)` verify zero net drift across epochs.
- **Elastic reclamation (`Elastic` & `GiveBacks`):**
  - Lower-priority caches, tier pools, and leases register `Elastic` holdings.
  - When a higher-priority caller runs `claim_or_reclaim`, the planner never invokes callbacks inline or waits: it selects victim elastic holders **lowest `Priority` first, breaking ties by largest byte holder**, enqueues `GiveBack` orders onto an unbounded `MpscQueue`, and exposes them through its `GiveBacks` `LatticeSource` (backed by a `SourceCell` consumer, banked `demand`, and `DownstreamSlot::fast_receiver()` -- producers only enqueue, never pushing directly outside `request`/`pull`).

## Whole-Plan `admit` and `PlanItem::tiered` (`src/admission.rs`)

[`Planner::admit`](../../../../euhedral-memory/src/admission.rs) places an entire working set (`PlanRequest`) atomically before a single backend byte is allocated:

1. **Preferred placement:** Attempts to place all required and optional items at their preferred `LocationId`.
2. **Spill (`Placed::Spilled`):** If preferred room is short, spills `spills_to(...)` items -- **lowest item priority first** -- to the first fallback `(LocationId, bytes)` that fits.
3. **Cut optional (`Placed::Dropped`):** If still short, drops optional items **lowest priority first**.
4. **Refuse (`Err(Shortfall)`):** If required items still cannot fit, aborts with zero budget side effects and reports the shortfall.
5. **Tiered items (`PlanItem::tiered`):** Expresses `N` equal-sized units across an ordered location list `[fastest, ..., slowest]`: required units claim the fastest tier (or fail); remaining units fill free headroom from fastest to slowest in descending priority order, omitting only units that fit nowhere (`Admission::tiers`).

Successful admission returns a `Reservation` holding the reserved `Claim`s; subsequent arena/pool constructors call `reservation.take(owner, location, bytes, label)` to slice out individual `Claim`s, and dropping an unused `Reservation` returns any unclaimed bytes automatically.

## Zero-Allocation Arenas (`src/arena.rs`)

[`SlotArena`](../../../../euhedral-memory/src/arena.rs) (fixed-size slots -> `SlotLease`) recycles slot indices through a lock-free LIFO `FreeIndexStack`, and [`ScratchArena`](../../../../euhedral-memory/src/arena.rs) (power-of-two size classes -> `ScratchLease`) recycles released blocks lazily per class through a lock-free `SizeClassPool` (zero upfront per-class heap allocations). Both take one planned `Claim` + base address and perform **zero** backend calls in steady state (`BackendCalls` / `Planner::calls` counts cold backend allocations/frees).

## `TierPool`, `Mover`, `MoveFrame`, and the `Moves` Pump Key Frame (`src/tiers.rs`)

[`Mover`](../../../../euhedral-memory/src/tiers.rs) manages `ResidentId` data blocks across `TierPool`s (`Copier`: synchronous `HostCopier`, CUDA `StreamCopier` with 1D and 2D `PitchedCopy` support, or `MarkerRetired` over a `Timeline` marker):

- **Lock-free pools & atomic `Cell::control`:** Each `TierPool` tracks free and retired slot indices in two lock-free LIFO `FreeIndexStack`s with a per-slot `AtomicBool` ownership gate around slot claims. `Mover` allocates resident cells from a `FreeIndexStack` and packs `(generation: u32, cancelled: 1 bit, state: 2 bits)` into a single `AtomicU64` (`Cell::control`), committing state transitions, generation checks, and cancellation in one CAS so immediate LIFO cell reuse cannot lose a cancellation or affect a newer generation. Per-tier `IndexedHeap`s inside `ClaimCell<ResidentIndex>` keep eviction and bring-back selection `O(log R)` via a lock-free intrusive dirty-cell stack.
- **Pooled `MoveFrame` (`StepFrame<MoveStepper>`) & single-owner `ParkedMoves`:** Each started move checks out a pooled `MoveFrame` from `Mover`'s `SourceCell<FrameManager<(), MoveFrame>>` (allocating via `StepFrame::new` only on pool miss or contention) and pushes it onto `incoming_moves` (unbounded `MpscQueue`). `Mover::pump()` enters `parked: SourceCell<ParkedMoves>` (returning `0` on contention), drains one `QueuedBatch` from `incoming` into its plain single-owner `active: Vec<TypedFrame<MoveFrame>>`, and sweeps in-flight moves into a reusable `keep` `Vec` with zero per-poll queue traffic.
- **Dual-claim in-flight copy invariant & early-cancel skip:** Before starting an async copy of a resident from source tier `A` to destination tier `B`, `Mover` claims the destination slot in `B` (and staging slot for 2-hop moves) **first** and releases the source slot in `A` **only after** copy retirement. If a 2-hop resident is released while Hop 1 is still in flight, Hop 2 is skipped immediately on Hop 1 retirement: staging, source (retiring on `give_back` spills), and destination slots return cleanly, the cell is freed, and `MoveDone { cancelled: true, .. }` is emitted.
- **Direct `MoveFrame` completions, `DownstreamSlot::fast_receiver()`, & `MoverOptions`:** When a move finishes or cancels, the same `MoveFrame` is armed with the owner's `id_hash`/`routing_hash` and `(MoveHandler, MoveDone)` and enqueued onto `ready_frames` (unbounded `MpscQueue`). `Moves` uses `DownstreamSlot::fast_receiver()` (reporting `AlreadyAttached` via `on_error` on duplicate attach and `on_complete` on post-complete attach) and hands out `TypedFrame<MoveFrame>::into_box()` directly within banked demand; after worker execution, `StepFrame::finish` resets the stepper and recycles the frame via wait-free `Recycler::recycle_owned`. Neither `Moves::request` nor `Moves::pull` polls copies or reconciles resident heaps inline: while `Mover::pump_due()` is true, `Moves::request` pushes one reusable `PumpFrame` (`KeySlot`, paced by `KeyPacing`; `pull` never pushes it), with backoff windows configurable through validated `MoverOptions` / `Mover::with_options` (rejecting invalid windows with `MoverOptionsError`).
