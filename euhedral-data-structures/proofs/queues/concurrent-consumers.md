# Concurrent consumers

A multi-consumer queue attempts one claim before reading or removing an
item. The [native claim](../../src/queues/consumer_claim.rs) uses Acquire on
a successful compare-and-exchange and Relaxed on failure. Success transfers
one exclusive release right from the flag. A failed attempt leaves the
flag and release right untouched. A Release store consumes the right and
makes it available to the next successful consumer.

A regular operation releases its claim when its guard drops, or explicitly
through `finish_consumer_lock_with_right` on normal return. A partition
clear first acquires each requested claim in order. The claim still holds
the original reader position while acquisition continues. Only a complete
set enters the discard loop. If acquisition stops, each earlier claim
releases its original position.

The [partition adapter](../../src/queues/queue/consumer_claims/trusted.rs)
checks the discard callback through `Core::sc_drain` under the claim. The
one-element slice and disposal of an empty guard are trusted. Unwinding
relies on native destructor dispatch. The checked results describe normal
returns.

A [clear receipt](../../src/queues/queue/consumer_claims.rs) records the
completed drain or the claim flag that refused the attempt. Clearing a set
of queues also identifies the partition where acquisition stopped. For
each acquired claim the receipt retains a Release store on that same flag
and atomic cell. The last locked timestamp before that store must equal
the timestamp of that claim. The store publishes a view covering the
one acquired with the claim. On refusal these stores cover exactly
the acquired prefix. On success they cover every queue.

When clear succeeds, each claimed queue has one
[discarded prefix](../../src/queues/verus/cleared.rs).
Its first ticket is the head at acquisition. Its end is the head returned
by the release. The receipt records the discard callback's postcondition
for each item in this interval. Counting calls also depends on the
[shared drain implementation](partitioned-queues.md). For a single producer or a live multi-producer session, each
dequeue authenticates the publication at the next ticket, even for equal
values. A drain shorter than `u64::MAX` also records the observation of
an unpublished slot at the stopping ticket. These facts apply to live
sessions with bounded or growing storage. The separate stationary
bounded multi-producer proof records the callback items, count, interval
and released head. It supplies no per-item publication or vacancy receipt.

For a stationary single producer, the producer's next ticket bounds
every discarded ticket. If the whole remaining interval fits in one drain
and its publications are visible at entry, the discard reaches that bound.
A [multi-producer caller](../../tests/unit/mpmc_consumer_client.rs) carries
an exclusive consumer reservation and visible publication receipts through
a clear across a link. A supplied publication that was visible at entry
rules out a short drain at its ticket. A reservation for an unwritten
slot gives no such evidence.

A [competing clear](../../tests/unit/queues/core/mp_custody.rs) on a
second handle fails while the first consumer holds the claim. The
refusal carries no discard. Once the first consumer releases its
claim without reading, the next clear gets the original item.

The [checked release](../../src/queues/consumer_claim.rs) consumes the
claim's right. Both `discard_claimed` and the multi-consumer handle methods in
[mpmc.rs](../../src/queues/queue/mpmc.rs) (`poll`, `peek_with`, `drain`,
`drain_all`, `drain_while`, and `with_max_consume_batch`) are verified directly
over `Core::try_acquire_consumer_lock_at` and `Core::sc_{poll, peek, drain}` with zero
extra runtime branches or state. The one-element slice, the disposal of the
empty guard, the unique-owner `Arc::get_mut` batch setter in
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs), and the native Drop
hooks during unwinding remain trusted.

The shared proof accounts for the attempts in the returned receipt.
Verus allows a tracked value to be dropped. A second attempt could
supply a refusal after an unreported earlier attempt lost its claim.
The shared receipt alone cannot rule out that extra attempt. A caller
that retains the exclusive permission gets it back on every normal return.

A multi-consumer clear drains the available FIFO prefix of each claimed
queue. A single consumer repeats its drain until one takes no items.
An unpublished front item can end either clear with later items still
queued.

A single consumer keeps [one receipt](../../src/queues/verus/cleared.rs)
across those drains. The discarded tickets form a consecutive prefix
starting at the original head. The caller can match each ticket to its
publication, even across a chunk link or when two values compare equal.
The final view covers each discarded release. A front retained by peek
must be taken. The last pass supplies evidence that the next slot was
unavailable when checked. A producer may publish there before clear
returns.

For a [single writer](../../tests/unit/spsc_consumer_client.rs), the
writer's next ticket bounds the prefix and the final empty observation
excludes a visible publication at that ticket. With
[multiple writers](../../tests/unit/mpmc_consumer_client.rs), a caller
can carry known publications through every pass. None of those visible
at entry can occupy the stopping position. The released head covers
exactly the discarded positions. A bounded example retains a peek,
discards the offer and the following fill, and stops at position two.

[Compact slot classification](../../src/queues/queue_utils.rs) checks the
encoding used by native slot reads. Address zero is empty,
address one is a link, and every non-null aligned payload address is full.

The [queue core](../../src/queues/core.rs) and
[multi-consumer adapters](../../src/queues/queue/mpmc.rs) prove slot
ownership, publication authentication, FIFO ticket/position ordering across
batches, non-blocking lock refusal, `LINK` traversal, and chunk reclamation
across SPSC, MPSC, SPMC, and MPMC queues (both bounded and growing, and both
`TaggedSlot<T>` and `PointerSlot<T>`). Exclusive `Core::drop` teardown and
implicit Drop execution during unwinding remain trusted in
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs).

## A position can leave only once

Two consumers can return equal values. They cannot both take the same
occurrence. For a successful poll or a delivery from a drain, the
[consumer claim](../../src/queues/consumer_claim.rs) covers the positions
between the previous published head and the head released by that batch.
The [release history](../../src/queues/verus/publication_registry.rs)
records each crossed position once. The claim starts at the previous
published head. A successful poll crosses one position. A drain batch
crosses as many positions as it delivers. A missed poll, a peek or a
predicate that stops before the first item crosses none.

The crossed positions form an unbroken prefix from the initial head.
An earlier position leaves in the same batch as a later position or in
an earlier batch. The order follows the stores that release the
consumer claim. A callback can run before the batch publishes its
head. A producer can see freed space before the consumer releases
the claim. Other consumers can still find it busy in that interval.

A drain can give up the claim and acquire it again. Another consumer
may take items in between. The positions in each result increase, and
the results from two consumers of the same queue are disjoint. This
ordering follows the claims. One caller can return after a caller that
took a later position.

Two [checked callers](../../tests/unit/mpmc_consumer_client.rs) use
different views for the two consumers. With multiple producers, one
writer fills from a nonempty vector of 64-bit values. One handle polls
and a separately issued handle drains with a batch cap of one. Each
returned item matches its own input position and the combined count
cannot exceed the number inserted. With one producer, two equal values
occupy consecutive positions across a chunk link. A poll and a drain
through a second handle can take at most two items in total. The second
handle can be a clone or come directly from the queue.

Either shared reader may miss. With exclusive access handed from the
poll to the drain and the publications visible, both callers
prove that the poll gets the first occurrence and the drain gets the
entire suffix.

## An idle consumer and a published front

A growing multi-producer queue can issue a [linear permission](../../src/queues/consumer_claim.rs)
at construction. It names the consumer flag's free write and the head recorded
at that write. While a caller holds the permission, every multi-consumer handle,
including a clone, needs it to win a claim. An individual clear can use
the permission and returns it at the end of the discarded prefix.
A caller can give up the linear permission once
to let every handle share access. Queues constructed for sharing start with
that access.

The claim's compare-and-exchange acquires the lease at the recorded head.
A successful poll returns the permission at the next position. Peek and
an empty poll return it at the same position. The permission controls
consumption only. Producers can still race to reserve positions.

A reservation orders the offers at the atomic update that wins the ticket.
It leaves the front unavailable until the producer publishes the item. A
consumer whose view covers the front offer's publication can use that
[receipt](../../src/queues/queue/role_types/multi_producer/session.rs) to
identify the exact item. If the slot is at a chunk boundary, the successor
grant already covers publication of LINK. Seeing the successor item therefore
also makes the link visible. Seeing LINK alone allows the consumer to reach
the successor and find an empty slot without advancing its logical head.

Each successful read acquires the release for that item, even when a
consumer started without a view of the publication. If the slot was
borrowed and returned, the replacement message carries the original
release. The same ordering holds for each item of a drain. A transfer
to another producer acquires the input publication before starting the
output offer. Each push starts with a view that includes the end of
every earlier push, even when the final push refuses. For a multi-producer
destination this orders the accepted reservation positions. Other producers
may reserve positions between them.

A fill can publish one item while the next is still pending. The release
for each accepted item covers the producer's view on entry. The final
producer view covers all those releases, including the last one when a
bounded queue takes only a prefix. A consumer can use an individual
release without waiting for the rest of the fill. The producer can project
any accepted fill index into a front receipt for peek, poll or drain. The
projection identifies the position, occurrence and release even when two
items compare equal. The fill keeps the reservation rights.

A successful peek can supply the same front evidence without retaining
any producer receipt. If the consumer keeps exclusive access, a later
poll must remove the item at that position. With shared access another
consumer can remove it first.

The [constructor client](../../tests/unit/mpmc_consumer_client.rs) makes four
offers, peeks at the first item and polls the first two items through different
handles. The argument uses the returned positions, the caller's accumulated
view and the linear permission. It then offers another item and shares
consumption before draining.

A drain can carry the same exclusive permission between batches. Each
completed claim returns it at the next position. A shared drain can lose
the next claim and return a shorter batch. For either mode, a short
multi-producer drain records the failed claim, an observed vacancy, or a
matching stop item. A caller can collect visible publication receipts by
position. While the consumer has exclusive access, these receipts rule
out a vacancy within that prefix and identify the first stop item.

Two [single-writer callers](../../tests/unit/mpmc_consumer_client.rs)
retain exclusive consumer access. The first starts a drain with the
consumer's own view. A hit returns the offered item and acquires its
publication. A miss leaves the head in place. After joining the producer's
view, the retry must take that item. The other sets the claim limit to
one before issuing handles. If the writer checks out at ticket zero, one
drain takes the two visible items in order across that limit. Writer
checkout can refuse.

When a predicate stops a drain, the consumer has acquired the release
of the item it inspected. The stop receipt records that position, item and
release, including for a shared drain. The item remains at the front when
the claim ends. A caller with uninterrupted access can use the receipt to
poll it. A vacancy or a lost claim produces no such receipt.

The [paused reservation](../../tests/unit/queues/core/pending.rs) keeps
the first grant while a peer publishes the next item. The live grant and
a publication for its position cannot coexist. Peek and poll return empty
at zero, and drain takes nothing. Once the first producer publishes, that
same consumer receives both items in reservation order.

## Single-consumer head

The [native head accesses](../../src/queues/sp_access/native/consumer.rs) start
poll, peek, drain, and transfer with a Relaxed read of the latest head
when the sole consumer's view covers that write. A cursor ties the write to
the physical head and tracks the completed slot count across signed
ticket wrap. Peek leaves that count at zero. Poll advances after one
successful take. Drain counts each taken slot within the requested limit
and stops at an unavailable slot or before the first item for which
`stop` returns true. Transfer stops at an unavailable front item. For an
available item it advances tentatively before calling the sink and counts
the slot on normal acceptance. The cursor proof checks
that a rollback of the tentative advance restores the ticket and preserves
the completed count.

The [source bound](../../src/queues/queue/sink/spec.rs) limits how
many pushes a transfer can attempt. Borrowing the single writer fixes
the end position. For a multi-producer source the caller can borrow
the floor and retain producer credits. All other outstanding credits
count toward the possible end, including a peer's unused share. A destination
with a credit budget needs enough for the smaller of that remainder and
the call's limit. With no fixed source bound, the caller must still cover the
limit. A destination without a finite credit budget needs no such proof.

Each push starts with the release view of the source publication it
observed. This includes the last push when the sink refuses. A refused
item stays at the same source ticket. The returned receipt identifies
that publication even when adjacent items compare equal.

For a single-producer source, the receipt can be matched either to the
original enqueue or to a later dequeue. It survives replacement of the
writer and needs no borrowed budget. Before restoring the item, the
consumer keeps a copy of the publication evidence under the view of the
new release. On a subsequent refusal the acquire of that release covers
the original publication and the saved evidence.

A short transfer without a refusal returns the unavailable slot observation
for the next source ticket. The multi-producer proof checks this against the
same visible publications as a drain. Following a LINK preserves the ticket
and the publication evidence.

Both producer sinks preserve the full-window observation from a refused
offer. The sample describes the check made during that push. Space may
have opened since then. At construction the head is zero. A sole writer,
or a multi-producer caller holding every producer credit, cannot observe a
full window on its first push into a fresh positive-capacity queue.

A slot Acquire determines whether the current item is available. The
consumer leaves a published front queued on `peek` or `peek_with` and
removes it on `poll`. A drain takes the published prefix up to its limit.
If an earlier reservation is still unpublished, none of these operations
can reach a later item. Drain publishes the head at chunk crossings and
when a batch ends, so a callback can run before producers see the space
it freed.

Following a LINK changes chunks and retries the same logical position.
`Core::sc_slot_select`, `Core::sc_slot_select_step`, and
`Core::sc_advance_chunk_unified` prove the bounded two-iteration growing
selection loop and successor handoff for both single-producer and
multi-producer growing queues. A link can be visible while the successor's
first slot is still empty. In that case the consumer can retire the old
chunk and leave its logical head in place. A [checked caller](../../tests/unit/queues/core/pending.rs)
keeps the first reservation unpublished while the next one is ready.
Peek, poll and drain all stop at the first position. Once the earlier
writer publishes, the drain delivers both in reservation order.

The checked head Release requires a current cursor with no tentative
advance. Ordinary head publication and the checked bounded commit share one
inline Release store. At a chunk boundary, both producer modes publish the successor's
logical start with a head Release, then read the successor's entry marker
with Relaxed ordering. An awaiting single-producer successor then gets a
marker Release. A pre-entered multi-producer successor gets only the
Relaxed marker read. The cursor carries the boundary write stamp forward
to the next head publication.

The [queue core](../../src/queues/core.rs) (`sc_poll`, `sc_peek`, `sc_drain`,
`sc_transfer`, `size_long`, `try_acquire_consumer_lock_at`, `with_consumer_lock`)
discharges slot availability, slot reads and takes, callback and sink outcomes,
and rollback on normal sink refusal inside Verus across SPSC, live
multi-producer, and stationary bounded multi-producer protocols. Implicit Drop
of `ConsumerLock`, `HeadCommit`, `BoundedHeadCommit`, and `Core` during unwind
or final destruction lives in the pinned trusted module
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs).

The bounded multi-producer pair can reserve the same permission at
construction. A fresh read right excludes prior offers. A poll with both
rights must acquire the consumer and read the first slot as vacant. It
returns the permission at position zero. [The bounded client](../../tests/unit/queues/core/mp_custody.rs)
checks the slot observation as well as the returned permission. The normal
shared pair permits every consumer to attempt a claim.

A multi-producer read returns evidence for one observation. A failed claim
records the held flag read by the compare-and-exchange. A vacant front
records the Acquire load of the slot word in the generation covering the
consumer's position. A hit carries the slot's publication receipt. The
same position in a visible offer identifies its item. Retaining every
producer credit on a fresh queue bounds the consumer head at zero, so a
poll with the idle permission must observe a vacant first slot.

## Size and emptiness

A single producer can publish its slots before committing the tail.
A multi-producer claim advances the tail before the
producer publishes the slots. At rest, size is exact within its
[idle bounds](sizing-and-indexing.md#idle-queue-size) and an estimate
during operations. A sampled size can set a visit's budget, while each
poll determines whether that visit can take another item.

Each [sample](../../src/queues/queue/batch.rs) records the head Acquire,
then the tail Acquire in the resulting view. The native count uses those
two words. An emptiness query checks the count from its own pair of reads.
Callers can always use these estimates. Two consecutive queries can give
different answers while other handles make progress.

The proof of an exact count borrows enough rights to keep both positions
fixed. The single writer supplies its committed tail. For multiple producers,
the remaining reservation credits cap the tail and a completed offer or fill
shows the cap has been reached. A resize first freezes the tail at an odd
position. The producer must see the later reopening before using that
reservation to establish the even tail of an idle sample.

A single reader keeps the head position, including while it holds a peek.
For a multi-consumer queue, a reserved checkout keeps the reader parked at
the last published head. For a multi-producer queue, a caller can
also establish an empty queue without that checkout when all credits
remain unused at construction or a head receipt reaches the end of the
final reservation while the remaining
credits are held. The [paused producer](../../tests/unit/queues/core/pending.rs)
shows why these guarantees concern positions. Two reservations count as two
even when the first one blocks a peek, poll or drain.
