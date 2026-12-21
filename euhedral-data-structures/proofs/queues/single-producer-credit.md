# Single-producer queue credit

Each active chunk has a credit limit. The initial limit grants one window
of slots from the chunk's starting position. Once those slots have been
offered, the producer needs evidence that the consumer entered this use
of the chunk before it can renew credit from the global head.

## Verified guarantees

- [Credit calculation](../../src/queues/queue_utils.rs) returns a new
  epoch exactly when the signed wrapping difference leaves positive room
  within the configured window. A successful refresh advances the epoch
  beyond the exhausted tail.
- [Credit proof](../../src/queues/verus/sp_credit.rs) shows that a coherent
  head sample at exhaustion lies within one window of the producer's
  position. Under that bound the wrapping calculation gives the exact
  available credit for the sample at any ticket phase. The accepted
  sample becomes the origin of the next limit, so the same bound applies
  when that limit is exhausted.
- The entry proof treats each reset and each release as a new write in
  the marker's modification order. A true observation at or after the
  reset is evidence of entry for that use. The head proof uses the
  consumer's ordered, nondecreasing logical head publications.

## Native ordering obligations

The [queue core](../../src/queues/core.rs) starts a fresh successor's marker
false and resets it on reuse before publishing the link. The consumer acquires the link, publishes its
head at the boundary, and releases the marker. The producer's acquire
establishes the entry head store as a lower bound on subsequent head
reads. After any successful renewal, read-read coherence on the head
word preserves its most recent sample as the lower bound. Producer and
consumer role handoffs preserve those orderings. Only the producer that
owns the active chunk updates the cached entry state, and it clears
that evidence when linking a successor. The initial chunk starts at the
consumer's initial head. A bounded queue keeps that chunk for its whole
lifetime and uses its initial entry to refresh credit. A successful
refresh or a link grants positive room for the next offer or fill.
A fill uses the granted epoch to bound the batch from its current tail.

Manual review checks these native atomic operations, pointer lifetime,
payload publication, and ring capacity. The proof takes those facts as
premises and covers the credit calculation and its ordering bounds.
The [FIFO test](../../tests/spsc_queue.rs) exercises stalled consumers,
fill and offer, producer handoff, and chunk reuse.
