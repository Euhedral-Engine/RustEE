# Bounded pool stacks

Free-index and size-class pools share a linked stack implementation. The
free-index pool owns each index's checked-out bit. The size-class pool owns
each slot's reservation and its value. The stack takes an exclusively held
index on push and hands it back on pop or drain. An unpublished push holds
the slot out of circulation until publication.

- [Tagged head and rollover](banked-lifo-tagged.md)
- [Cohort roots and predecessor debt](banked-lifo-root.md)
- [Snapshot records and reference counts](banked-lifo-records.md)
- [Detached epochs and their charges](banked-lifo-epochs.md)
- [Metadata storage and availability](banked-lifo-storage.md)
- [Cohort admission](cohort-admission.md) and [cohort removal](cohort-removal.md)

Checked physical paths include tagged pop and detach, cohort admission,
root removal and clear, suffix installation, and detached pop. A checked
last-admission caller carries the selected epoch through detached removal
and returns its direct charge. The outer pop loops, actor and metadata
inventory accounting, and public push, pop, and drain custody still need
composition. The free-index and size-class bitmap proofs cover their
own checkout and return boundaries.
[Free-index bitmap](free-index-stack.md) | [Size-class slot ownership](size-class-pool.md)
