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
[stalled consumer test](../../tests/spsc_queue.rs) exercises repeated growth
before entry and credit reuse afterward.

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
  per-item `SpscEnqueue` publication receipts and preserving `droppable` and
  exact remaining suffix order on bounded partial fills.

## Caller obligations

Single-producer `offer` and `fill` now discharge their Core, slot, cursor,
entry-marker, and growth-link obligations inside Verus across both `TaggedSlot`
and `PointerSlot`. Growing single-consumer `peek`, `poll`, `drain`, `clear`,
and chunk-retirement consumption of the handoff table remain separate from the
producer proof. Multi-producer `mp_offer`, `mp_fill`, and `mp_reserve` still
use the audited native loops in [core.rs](../../src/queues/core.rs).
The [consumer's checked head steps](concurrent-consumers.md#single-consumer-head)
preserve a nondecreasing logical head when the consumer supplies the
head right and the view of its latest write.

The [successor pointer](../../src/queues/chunk/successor/native.rs) seals the
original Box lease after a Relaxed store. Checked LINK operations issue
handoff evidence from an Acquire of the exact same-slot Release. They
model the byte tag `2` and the pointer sentinel at address `1`. Following
the successor transfers the original lease and activation and a view
covering the staged successor. It also yields the right to reset the
predecessor's pointer to null with Relaxed.

For single-producer growth, the [cursor transition](../../src/queues/core/storage.rs)
requires the Release for the same prior cursor, boundary slot, successor
pointer, and entry activation. The LINK Release consumes the staged right
and issues separate producer and consumer receipts. The producer writes
the successor cursor with Relaxed before granting the new epoch with
Relaxed. The [growing boundary client](../../tests/unit/queues/chunk/growing_boundary.rs)
recycles the old chunk after LINK and before either producer store. Live
Core composition still needs to carry the producer's successor loan and
supply the LINK receipt.

Both native slot layouts dispatch through the checked
[tag operations](../../src/queues/chunk/slot_link.rs). Compact peek requires
the publication at the tip of the pointer history and a view that covers
its Release message. It keeps the history borrowed while the pointer word
is shared. Core orders writes before and after the borrow through the
slot and role handoffs. The compact pointer contract permits shared access
in place while preserving the word, provenance, and ownership for removal.
Exclusive slot cleanup consumes the tag history
before borrowing the same word mutably. The native rotation is
source-audited. Core still has to supply
the slot authority, the actual chunk-to-marker association, and the
authority to recycle the predecessor with empty slots. Destruction walks
the native pointer chain.

At renewal, the caller establishes that the latest logical head is
at or below the producer's exhausted tail. That bound applies at
renewal. A consumer may advance beyond the committed tail while a
producer publishes a batch. The access proof checks
the lower bound and the resulting credit against the actual head
sample. The initial chunk starts at the initial head. Bounded queues
stay in that chunk. The caller continues to own chunk lifetime, slot
publication, and the link boundary. The caller owns the producer
authority for the queue and transfers it only on successful role
acquisition. It passes the read or renewal stamps for the batch and
commits the number of slots already published.

The [bounded interval](../../src/queues/verus/bounded_spsc.rs) tracks
slot custody separately from the advertised cursors. A producer
reservation carries the producer role until the selected slot is
published. A consumer claim removes the right to the exact acquired
item and retains the other cells' retirement records. Each head Release
that advances beyond a retired ticket carries the view of that slot's
EMPTY store. The corresponding producer Acquire covers that clear when
bounded credit reaches the next turn of the same cell. The [head visibility proof](../../src/queues/verus/bounded_reuse_view.rs)
uses the exact native Acquire receipt for its sampled head message.
The shared-dispatch caller still supplies the original allocation and
each slot's initial history.

The [FIFO tests](../../tests/spsc_queue.rs) exercise stalled consumers,
fill and offer, producer handoff, and chunk reuse.
