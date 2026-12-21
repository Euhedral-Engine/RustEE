# Single-producer queue credit

Each active chunk grants one window from its starting position. After
exhausting that window, the producer can renew its credit once it has
seen the consumer enter the chunk.

## Verified guarantees

- The [native marker accesses](../../src/queues/sp_access.rs) identify
  each activation by the marker's atomic location and its initial or
  reset write. The consumer publishes the boundary head with Release
  before releasing the marker for that activation.
- The producer's Acquire that observes `true` reads the current
  activation's entry release. The producer's view then covers the
  boundary head publication. The cache retains that evidence for its
  current activation. Linking a successor replaces the cached entry.
- The [credit proof](../../src/queues/verus/sp_credit.rs) uses the
  boundary head for the first renewal and the accepted head sample
  for subsequent renewals. A coherent sample at exhaustion lies within
  one window of the tail. The signed wrapping subtraction gives the
  exact available credit for that sample across ticket wrap. A
  renewal returns the exact result of the credit calculation for its
  Acquire sample. A positive result publishes the calculated epoch and
  keeps the accepted sample as its next origin. A refusal leaves the
  epoch and cached origin intact.
- The producer reads the latest tail and epoch writes when its view
  covers both timestamps. A role release carries those timestamps to
  the next producer that acquires it. A successful renewal or link
  grants credit from the exhausted epoch and records the new epoch
  timestamp. A tail commit publishes the advanced ticket with Release.
- [Offer and fill arithmetic](../../src/queues/queue_utils.rs) detects
  exhaustion across signed wrap and reserves the smaller of the
  remaining slot credit and the requested count. Each slot advance
  preserves the logical position across wrap. The batch's final
  position stays within the granted epoch.

## Caller obligations

The access contracts require the [queue core](../../src/queues/core.rs)
to supply the active chunk reference, the sole producer's cache, the
consumer's boundary position, and custody of the marker and head
histories. A successor's cache is usable only with the current marker
right for that reset. The consumer must see the
successor reset through link publication. The producer must hold the
view from its reset or previous renewal, including across producer
handoffs. The consumer publishes a nondecreasing logical head, including
across consumer handoffs.

At renewal, the caller supplies the exhausted logical tail and shows
that the head history cannot advance beyond it. The access proof checks
the lower bound and the resulting credit against the actual head
sample. The initial chunk starts at the initial head. Bounded queues
stay in that chunk. The caller continues to own chunk lifetime, slot
publication, and the link boundary. The caller carries the tail and
epoch positions with their actual write timestamps. It supplies whole
slots within the configured window and commits the number of slots
published by the batch.

The [FIFO tests](../../tests/spsc_queue.rs) exercise stalled consumers,
fill and offer, producer handoff, and chunk reuse.
