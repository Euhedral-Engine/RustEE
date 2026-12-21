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
- Initialization binds the producer's tail and epoch histories to the
  queue's head and configured window. The producer reads the latest
  tail and epoch writes when its view covers both timestamps. A
  successful reacquisition of a released producer role reads its
  Release and carries those timestamps into the incoming view. A renewal or
  link grants credit from the exhausted epoch and records the new
  epoch timestamp.
- A tail commit requires both current write stamps from the same
  producer authority. It publishes the advance with Release only
  within the current epoch. A foreign word or a stale stamp cannot
  justify the commit.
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
publication, and the link boundary. The caller owns the producer
authority for the queue and transfers it only on successful role
acquisition. It passes the read or renewal stamps for the batch and
commits the number of slots already published.

The [FIFO tests](../../tests/spsc_queue.rs) exercise stalled consumers,
fill and offer, producer handoff, and chunk reuse.
