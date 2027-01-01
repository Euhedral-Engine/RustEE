# Fixed batch

Given a positive maximum, the [chunk size](../../src/ingest/array/batch.rs) is the batch length clamped to one through that maximum. Offers
to partition zero follow the input order. A refusal returns the failed
offer's result after the accepted prefix. Success covers the whole input
and calls finish, including for an empty batch. The constructor relies on
a fresh, open, single-partition queue accepting each offer.

## Counted offers

The [batch proof](../../src/ingest/verus/array.rs) takes the counted
publication arguments and receipts at each input index on partition
zero. Successive calls share the writer and carry forward the history,
session, budget and view. Each accepted position has a receipt for the
corresponding input. Adjacent positions strictly increase even when
the inputs compare equal. A refusal returns the next original frame
without a publication. The native constructor expects success.
