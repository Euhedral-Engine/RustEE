# Fixed batch

Given a positive maximum, the [chunk size](../../src/ingest/array/batch.rs) is the batch length clamped to one through that maximum. Offers
to partition zero follow the input order. A refusal returns the failed
offer's result after the accepted prefix. Success covers the whole input
and calls finish, including for an empty batch. The constructor relies on
a fresh, open, single-partition queue accepting each offer.

## Counted offers

The [batch proof](../../src/ingest/verus/array.rs) requires a counted
publication receipt for each offer to partition zero. Each accepted
position then has a queue receipt for the corresponding input. A
refusal returns the next original frame, which a caller can pass to
the frame refusal handler. The native constructor expects success.
Separate receipts do not establish that all initial reservations
are available or that a consumer has already observed those offers.
