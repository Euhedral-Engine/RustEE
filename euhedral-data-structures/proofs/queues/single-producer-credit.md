# Single-producer queue credit

Each active chunk grants one window from its starting position. After
exhausting that window, the producer can renew its credit once it has
seen the consumer enter the chunk.

An unbounded producer can grow when its observations give it no usable
slot. The [verified single-producer paths](../../src/queues/core/assembly/single_producer.rs)
make this decision at credit exhaustion. If the consumer's entry into the
current chunk is still unobserved after checking the marker, the producer
links a successor without sampling the head. Otherwise it samples the
head and grows only if that sample grants no credit. Space can already
exist or open before linking. Neither path requires a second check.
The [source audit](../../../euhedral-hashing/tests/verus_trust/rules.rs)
forbids plain duplicates in `core.rs` and `queue/spsc.rs`, enforces the
`Growing` receiver on `sp_grow`, and audits the single-producer word effects in
[spsc_words.rs](../../src/queues/sp_access/native/spsc_words.rs). The
[producer proofs](../../tests/unit/queues/spsc_producer.rs) follow offers and
fills across chunk growth.

## Verified guarantees

- The [native marker accesses](../../src/queues/sp_access/native/entry.rs) bind the
  initial marker to the queue's head. Fresh and reused successors
  register one pending activation at the exhausted tail. The link
  grant makes that activation current, and the producer's cache can
  establish entry only for that activation.
- At a successor boundary, the consumer publishes the head with
  Release at the logical start carried by that marker, then releases
  the marker. This can happen before the producer grants the new epoch
  or while the producer holds a later successor. The consumer uses
  the marker right and its own head right. The producer
  first [selects the live tail chunk](../../src/queues/core/storage/entry.rs)
  with the existing Relaxed cursor load. An Acquire of the marker's
  reset leaves entry unconfirmed. An Acquire of `true` reads the
  same activation's Release and records that exact boundary in the cache.
- The [credit proof](../../src/queues/verus/sp_credit.rs) uses the
  boundary head for the first renewal and the accepted head sample
  for subsequent renewals. A coherent sample at exhaustion lies within
  one window of the tail. The specification uses signed wrapping
  subtraction to calculate available credit. The native check grants
  credit when the unsigned distance from head to tail is less than
  the window. The [equivalence proof](../../src/queues/verus/ticket_period.rs)
  covers ticket wrap for every nonnegative window. A renewal uses
  the exact credit for its Acquire sample. A positive result publishes
  the calculated epoch and keeps the accepted sample as its next
  origin. A refusal leaves the epoch and cached origin intact.
- A failed bounded offer and a short fill retain the acquired head and
  the writer's logical tail. Their distance is twice the requested
  capacity, even if the ring has extra slots. Space may become available
  after the sample. A successful offer or a complete fill clears the
  previous refusal. The [bounded client](../../tests/unit/queues/spsc_producer.rs)
  borrows both handles to prove the accepted prefix and the exact suffix
  left with the caller.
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

- The [unified SPSC protocol](../../src/queues/verus/growing_spsc.rs) and
  [physical invariant](../../src/queues/verus/bounded_physical.rs) cover both
  bounded (`SpscKey::Bounded`) and growing (`SpscKey::Growing`) single-producer
  queues under one invariant type without adding a runtime mode branch to the
  fast path. Both `TaggedSlot<T>` and `PointerSlot<T>` dispatch through
  [spsc_ops.rs](../../src/queues/chunk/spsc_ops.rs) for slot publication and
  `LINK` release stores.
- The [growing single-producer enrollment](../../src/queues/core/assembly/growing_protocol/mod.rs)
  and [cursor parking protocol](../../src/queues/core/assembly/growing_protocol/cursor.rs)
  carry the producer's tail chunk share, successor word, entry marker claim,
  writer metadata, and recycler right through `Producer` construction,
  `try_producer`, `offer`, `fill`, and `release_claim`.
- [Public single-producer methods](../../src/queues/queue/role_types/single_producer.rs)
  verify `Producer<T, Single, S>::offer` and `Producer<T, Single, S>::fill`
  directly from public queue constructors (`new`, `with_pool`,
  `new_with_handles`, `with_pool_and_handles`, `bounded`,
  `bounded_with_handles`) in
  [spsc_producer.rs](../../tests/unit/queues/spsc_producer.rs), emitting
  per-item `SpscEnqueue` publication receipts carrying `published_view()`,
  recording each published receipt in `Producer::enqueued_ticket` (borrowable
  via `Producer::borrow_enqueue` for queue-to-queue `Sink<T>` transfers), and
  preserving `droppable` and exact remaining suffix order on bounded partial
  fills.

## Caller obligations

Single-producer (`offer`, `fill`), multi-producer (`offer`, `fill`, `Sink::push`),
single-consumer (`poll`, `peek`, `drain`, `drain_all`, `drain_while`, `clear`,
`drain_to`, `drain_to_inspect`, `QueuedBatch`, `size_long`, `is_empty`), and
multi-consumer (`with_max_consume_batch`, `max_consume_batch`, `poll`, `peek_with`,
`drain`, `drain_all`, `drain_while`) operations discharge their Core, slot, cursor,
entry-marker, growth-link, and chunk-retirement obligations inside Verus across
both `TaggedSlot<T>` and `PointerSlot<T>` and both bounded and growing SPSC,
MPSC, SPMC, and MPMC queues in [core.rs](../../src/queues/core.rs),
[queue.rs](../../src/queues/queue.rs), [spsc.rs](../../src/queues/queue/spsc.rs),
and [mpmc.rs](../../src/queues/queue/mpmc.rs). Partitioned queue wrappers and
exclusive `Core::drop` teardown remain outside this proof.
The [consumer's checked head steps](concurrent-consumers.md#single-consumer-head)
preserve a nondecreasing logical head when the consumer supplies the
head right and the view of its latest write.

The [successor pointer](../../src/queues/chunk/successor/native.rs) seals the
original Box lease after a Relaxed store. Checked LINK operations issue
handoff evidence from an Acquire of the exact same-slot Release. They
model the byte tag `2` and the pointer sentinel at address `1`. Following
the successor transfers the lease (or shared lease in `follow_share`) and
activation and a view covering the staged successor. It also yields the right
to reset the predecessor's pointer to null with Relaxed.

For single-producer growth, the [cursor transition](../../src/queues/core/storage.rs)
requires the Release for the same prior cursor, boundary slot, successor
pointer, and entry activation. The LINK Release consumes the staged right
and issues separate producer and consumer receipts. The producer writes
the successor cursor with Relaxed before granting the new epoch with
Relaxed. On a growing single-producer queue, the
[producer](../../src/queues/core/assembly/single_producer.rs) publishes
the link to the successor. The [slot selection](../../src/queues/core/assembly/slot_selection.rs)
and [consumer loops](../../src/queues/core/assembly/single_consumer.rs)
follow that link through
[`sc_advance_chunk_unified`](../../src/queues/core/assembly/growing_handoff.rs).
The single-producer path transfers the successor loan and entry marker,
resets the old link and returns the vacant predecessor to the recycler.
A full recycler may discard that chunk. Following the link alone leaves
the logical head unchanged.

Both native slot layouts dispatch through the checked
[tag operations](../../src/queues/chunk/slot_link.rs) and unified SPSC slot
operations in [spsc_ops.rs](../../src/queues/chunk/spsc_ops.rs) and
[spsc_consumer.rs](../../src/queues/chunk/spsc_consumer.rs). [Compact peek](slot-payload-ownership.md)
borrows the word history for the returned reference's lifetime. Each
front acquire carries the earlier slot messages. The slot and role
handoffs must order native writes around the borrow. The compact
pointer contract permits shared access in place while preserving the word,
provenance, and ownership for removal. Exclusive slot cleanup consumes the tag
history before borrowing the same word mutably. The native rotation is
source-audited alongside the Verus proof. The
[exclusive cleanup loop](automatic-cleanup.md#walking-the-last-owners-chain)
verifies each successor read under final ownership. The
[returned roles](automatic-cleanup.md#growing-single-producer-cleanup)
supply the allocation and slot rights for the remaining chain, including
any front held by a peek. The native boundary must establish exclusive
ownership, two free flags and visibility of their releases.

At renewal, the caller establishes that the latest logical head is
at or below the producer's exhausted tail. That bound applies at
renewal. A consumer may advance beyond the committed tail while a
producer publishes a batch. The access proof checks
the lower bound and the resulting credit against the actual head
sample. The initial chunk starts at the initial head, and bounded queues
stay in that chunk.

The [bounded interval](../../src/queues/verus/bounded_spsc.rs) and unified
[growing/bounded SPSC invariant](../../src/queues/verus/growing_spsc.rs) track
slot custody separately from the advertised cursors. A producer reservation
carries the producer role until the selected slot is published. A consumer
claim removes the right to the exact acquired item and retains the other cells'
retirement records. Each head Release that advances beyond a retired ticket
carries the view of that slot's EMPTY store. The corresponding producer Acquire
covers that clear when credit reaches the next turn of the same cell. The
[head visibility proof](../../src/queues/verus/bounded_reuse_view.rs) uses the
exact native Acquire receipt for its sampled head message, and SPSC
constructors supply the initial allocation and slot histories into the shared
invariant automatically.

A [growing FIFO caller](../../tests/unit/spsc_consumer_client.rs) takes the
first offered value followed by the entire fill in order. The
[producer replacement proof](../../tests/unit/queues/spsc_producer.rs) keeps
the original front through handoff and repeated refusals. The
[native tests](../../tests/spsc_queue.rs) exercise growth and chunk reuse.
