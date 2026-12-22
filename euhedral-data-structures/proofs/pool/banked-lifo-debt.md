# Predecessor debt

A successful push publishes its new root and transfers the former root's
availability and structural references, plus the caller's pin, into
the new record's predecessor debt. The push can return after the root
comparison because the committed debt owns those references. The
commitment identifies the predecessor's exact publication birth and
the new record's physical publication. Immutable root samples retain
that commitment with the head's capacity and registered record and epoch
directories. [Cohort roots](banked-lifo-root.md)

A later push, pop removal, or clear can help pay the debt. A raw pin or a
pending membership keeps the new record live while the helper reads its
debt word. A relaxed read that sees a predecessor issues one exchange
right. The acquire-release exchange consumes that right and records
its exact previous value. The helper whose exchange clears a counted
predecessor takes the original references and the obligation to release
them. The exchange refreshes one of the helper's references with the new
view. A membership keeps its backing until completion or promotion.
Competing helpers can observe an empty debt word as soon as the exchange
commits. The checkout stays active until the original references are
decremented and, for a final decrement, the bitmap return completes.
An exchange for the permanent inline record carries no counted
predecessor to release.
[Debt settlement](../../src/pool/banked_lifo/custody/settlement.rs)

## Evidence carried by Clear and Remove

The receipt starts at the operation's incoming view. A counted record's
receipt records the actual relaxed debt read. A read that sees a predecessor
leads to the exchange, whose previous value determines whether the helper
reads the installed birth field and releases counted references. That birth
read identifies the release amount and the predecessor commitment identifies
the exact publication. The count decrement consumes those references and
supplies the evidence that completes the checkout. The decrement folds the
released references' views into the count message. The last decrement covers
the newest debt stamp, and reuse acquires that view through the bitmap.
[Ordered settlement trace](../../src/pool/banked_lifo/custody/settlement/trace.rs)

Clear carries this receipt through cursor adoption and its root comparison,
which follows settlement. If the successful Clear also releases the last
reference to its own root record, the root release carries a separate exact
bitmap sample for that occupation. Remove settles before scanning for a
replacement record. An allocation miss, a successful replacement, and a
lost comparison all carry the same settlement evidence from before that
scan. When predecessor release reaches zero, the receipt retains the tracked
bitmap return for that predecessor's exact occupation.
[Clear](../../src/pool/banked_lifo/cohort_clear.rs) |
[Remove](../../src/pool/banked_lifo/cohort_remove/operation.rs)

## Live-record accounting

The returned bitmap sample establishes vacancy at its own revision. The
same index can later hold a new occupation with a fresh birth. Accounting
for live records must sample outstanding debts and checked-out payments
alongside the roster and bitmap at the observed root, then match each charge
by inventory, index, and birth. It must also assign payment responsibility
through the actual actor rights. This census and its use in the outer pop
retry proof remain open. [Snapshot records and reference counts](banked-lifo-records.md)
