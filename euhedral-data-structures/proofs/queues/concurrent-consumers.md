# Concurrent consumers

A multi-consumer queue attempts one claim before reading or removing an
item. The [native claim](../../src/queues/consumer_claim.rs) uses Acquire on
a successful compare-and-exchange and Relaxed on failure. Success transfers
one exclusive release right from the flag. A failed attempt leaves the
flag and release right untouched. A Release store consumes the right and
makes it available to the next successful consumer.

A regular operation releases its claim when its guard drops. A partition
clear transfers the right into its acquired prefix. It acquires the full
prefix before discarding any items and releases precisely the acquired
claims on refusal or unwind. The [partition adapter](../../src/queues/queue/consumer_claims/trusted.rs)
still ties those rights to the native queue and invokes its discard.

A [clear receipt](../../src/queues/queue/consumer_claims.rs) records the
completed drain or the claim flag that refused the attempt. Clearing a set
of queues also identifies the partition where acquisition stopped. For
each acquired claim the receipt retains a Release store on that same flag
and atomic cell. The last locked timestamp before that store must equal
the timestamp of that claim. The store publishes a view covering the
one acquired with the claim. On refusal these stores cover exactly
the acquired prefix. On success they cover every queue.

The [checked release](../../src/queues/consumer_claim.rs) consumes the
claim's right. The native drain under that claim, the one-element slice
and the disposal of the empty guard remain trusted. The native Drop hook
runs the checked release loop during unwinding.

A receipt is a tracked value, and a tracked value may be dropped. A body that
takes the claim, loses it, and then returns a second refusal in its place
still verifies, because nothing makes the claim itself owed back. The receipt
shows that the clear it came from really drained, or was really refused after
releasing exactly the claims taken before the refusal. It does not show that the
claim of a refused attempt was never taken and lost.

A multi-consumer clear drains the available FIFO prefix of each claimed
queue. A single consumer repeats its drain until one takes no items.
An unpublished front item can end either clear with later items still
queued.

[Compact slot classification](../../src/queues/queue_utils.rs) checks the
encoding used by native slot reads. Address zero is empty,
address one is a link, and every non-null aligned payload address is full.

The claim proof covers the flag and its release right. Slot ownership,
publication, FIFO order, links, and chunk reclamation remain concurrent
queue obligations.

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

A slot Acquire determines whether the current item is available. The
consumer leaves a published front queued on `peek` or `peek_with` and
removes it on `poll`. A drain takes the published prefix up to its limit.
If an earlier reservation is still unpublished, none of these operations
can reach a later item. Drain publishes the head at chunk crossings and
when a batch ends, so a callback can run before producers see the space
it freed.

Following a LINK changes chunks and retries the same logical position.
The [native schedules](../../tests/unit/queues/chunk.rs) let peek, poll
and drain each cross first while the successor's first item is unpublished.
They also check that consumers stop at a gap even if a later item is ready.
Both slot representations run with and without pooling.
The checked head steps do not prove the growing selection loop.

A single producer can publish its slots before
committing the tail. A multi-producer claim advances the tail before the
producer publishes the slots. At rest, size is exact within its
[idle bounds](sizing-and-indexing.md#idle-queue-size) and an estimate
during operations. A sampled size can set a visit's budget, while each
poll determines whether that visit can take another item.

The checked head Release requires a current cursor with no tentative
advance. Ordinary head publication and the checked bounded commit share one
inline Release store. At a chunk boundary, both producer modes publish the successor's
logical start with a head Release, then read the successor's entry marker
with Relaxed ordering. An awaiting single-producer successor then gets a
marker Release. A pre-entered multi-producer successor gets only the
Relaxed marker read. The cursor carries the boundary write stamp forward
to the next head publication.

The [queue core](../../src/queues/core.rs) supplies the requested limit,
slot availability, successful slot reads and takes, and callback and sink
outcomes. After a normal refusal, Core restores the returned item to its
slot, rolls back the cursor, and exits the loop. The caller supplies the
sole consumer's head right and view, holds the successor link and marker,
and carries the latest write into a subsequent consumer's view via the
role handoff. The checked head steps cover normal progress. Slot and
chunk lifetime and implicit Drop during unwind remain caller obligations.
