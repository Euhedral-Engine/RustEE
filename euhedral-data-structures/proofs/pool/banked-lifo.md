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
`BankedLifo::push` and `BankedLifo::pop` paths including first rollover and
the cohort retry loops (`push_cohort` and `pop_cohort`).
The actual head CAS proofs track transfers of slot actors, idle raw-pin
rights, and private head counts. The actor census still needs to account for
occupied metadata IDs at the same sampled revision. Both shared push and
shared pop connect the tagged and cohort selector paths to public
`FreeIndexStack::push` and `FreeIndexStack::pop`. `BankedLifo::detach`,
`SizeClassPool` push/pop/drain composition, and system-wide progress remain
separate obligations. The free-index and size-class bitmap proofs cover their
own checkout and return boundaries.
[Free-index bitmap](free-index-stack.md) | [Size-class slot ownership](size-class-pool.md)
