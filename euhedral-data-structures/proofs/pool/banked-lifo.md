# Bounded pool stacks

Free-index and size-class pools share a linked stack implementation. The
free-index pool owns each index's checked-out bit. The size-class pool owns
each slot's reservation and its value. The stack takes an exclusively held
index on push and hands it back on pop or drain. An unpublished push holds
the slot out of circulation until publication.

- [Tagged head and rollover](banked-lifo-tagged.md)
- [Cohort roots](banked-lifo-root.md)
- [Predecessor debt](banked-lifo-debt.md)
- [Snapshot records and reference counts](banked-lifo-records.md)
- [Detached epochs and their charges](banked-lifo-epochs.md)
- [Metadata storage and availability](banked-lifo-storage.md)
- [Cohort admission](cohort-admission.md) and [cohort removal](cohort-removal.md)

Release verification covers tagged push, pop, and detach, cohort admission,
root removal and clear, suffix installation, detached pop, and the full
`BankedLifo::push`, `BankedLifo::pop`, and `BankedLifo::detach` paths
including first rollover, per-slot attachment isolation across heads, and
the cohort retry loops (`push_cohort`, `pop_cohort`, and `detach_cohort`).
The actual head CAS proofs track transfers of slot actors, idle raw-pin
rights, per-slot attachment receipts, and private head counts. The actor
census accounts for occupied metadata IDs at the same sampled allocator
revision. Shared push, pop, and detach connect the tagged and cohort selector
paths to public `FreeIndexStack::{push, pop}` and `SizeClassPool::{new, default, push, pop, drain_class}`.
[Progress](banked-lifo-progress.md) bounds cohort retries for a complete
execution prefix and treats the other retry loops separately.
The free-index and size-class bitmap proofs cover
their own checkout and return boundaries.
[Free-index bitmap](free-index-stack.md) | [Size-class slot ownership](size-class-pool.md)

## Stack order

The [owned chain](../../src/pool/banked_lifo/verus/chain.rs) records one
slot per link, together with its attachment stamp when present. Each
successful tagged push prepends a link. Pop removes the first link and
detach takes the entire chain. The first cohort inherits that chain
without reordering it.

The [cohort](../../src/pool/banked_lifo/verus/active_chain.rs) keeps the
physical chain and an available count. A pop admission reserves one unit
of that count. If the cohort stays open, a push can still install a new
tip. The successful removal takes the tip current at that update. For
example, with 20 above 10, a pop can reserve one unit, a push can install
30, and the pop can take 30.

Closing the cohort assigns its leading links to the pending pops. A drain
owns the remaining suffix. The drain ticket records those slots in order.
Adopting the closed chain and splitting it preserve the sequence. Each
successful cursor update takes the first remaining pending link, even
when another worker already took the suffix.

Each head's available sequence is its physical chain with the reserved
prefix skipped. It is empty after closure. The roster stores this sequence
at the same successful updates that change its count. Taking a reserved
tip leaves the available sequence unchanged.
