# Fixed batch

Given a positive maximum, the [chunk size](../../src/ingest/array/batch.rs) is the batch length clamped to one through that maximum. Offers
to partition zero follow the input order. A refusal returns the failed
offer's result after the accepted prefix. Success covers the whole input
and calls finish, including for an empty batch. The constructor relies on
a fresh, open, single-partition queue accepting each offer.
