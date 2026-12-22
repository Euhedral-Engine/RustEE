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

Release verification covers tagged pop and detach, cohort admission,
root removal and clear, suffix installation, and detached pop. Isolated
proof callers check repeated last-admission cleanup when the caller has
an available direct charge, and check pin revalidation mismatches.
The actual head CAS proofs track transfers of slot actors and idle
raw-pin rights. The actor census still needs to account for occupied
metadata IDs at the same sampled revision. The outer pop loops and
public push, pop, and drain custody still need composition. The
free-index and size-class bitmap proofs cover their
own checkout and return boundaries.
[Free-index bitmap](free-index-stack.md) | [Size-class slot ownership](size-class-pool.md)
