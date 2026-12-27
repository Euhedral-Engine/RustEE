# Concurrent consumers

A multi-consumer queue attempts one claim before reading or removing an
item. The [native claim](../../src/queues/consumer_claim.rs) uses Acquire on
a successful compare-and-exchange and Relaxed on failure. Success transfers
one exclusive release right from the flag. A failed attempt leaves the
flag and release right untouched. A Release store consumes the right and
makes it available to the next successful consumer.

A regular operation releases its claim when its guard drops, or explicitly
through `finish_consumer_lock_with_right` on normal return. A partition clear
transfers the right into its acquired prefix. It acquires the full prefix before
discarding any items and releases precisely the acquired claims on refusal or
unwind. The [partition adapter](../../src/queues/queue/consumer_claims/trusted.rs)
verifies `discard_claimed` directly over `Core::sc_drain` across SPSC, live
multi-producer, and bounded multi-producer protocols while keeping only the
one-element slice and empty-guard disposal helpers trusted.

A [clear receipt](../../src/queues/queue/consumer_claims.rs) records the
completed drain or the claim flag that refused the attempt. Clearing a set
of queues also identifies the partition where acquisition stopped. For
each acquired claim the receipt retains a Release store on that same flag
and atomic cell. The last locked timestamp before that store must equal
the timestamp of that claim. The store publishes a view covering the
one acquired with the claim. On refusal these stores cover exactly
the acquired prefix. On success they cover every queue.

The [checked release](../../src/queues/consumer_claim.rs) consumes the
claim's right. Both `discard_claimed` and the multi-consumer handle methods in
[mpmc.rs](../../src/queues/queue/mpmc.rs) (`poll`, `peek_with`, `drain`,
`drain_all`, `drain_while`, and `with_max_consume_batch`) are verified directly
over `Core::try_acquire_consumer_lock_at` and `Core::sc_{poll, peek, drain}` with zero
extra runtime branches or state. The one-element slice, the disposal of the
empty guard, the unique-owner `Arc::get_mut` batch setter in
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs), and the native Drop
hooks during unwinding remain trusted.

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

The [queue core](../../src/queues/core.rs) and
[multi-consumer adapters](../../src/queues/queue/mpmc.rs) prove slot
ownership, publication authentication, FIFO ticket/position ordering across
batches, non-blocking lock refusal, `LINK` traversal, and chunk reclamation
across SPSC, MPSC, SPMC, and MPMC queues (both bounded and growing, and both
`TaggedSlot<T>` and `PointerSlot<T>`). Exclusive `Core::drop` teardown and
implicit Drop execution during unwinding remain trusted in
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs).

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
`Core::sc_slot_select`, `Core::sc_slot_select_step`, and
`Core::sc_advance_chunk_unified` prove the bounded two-iteration growing
selection loop and successor handoff for both single-producer and
multi-producer growing queues. The [native schedules](../../tests/unit/queues/chunk.rs)
also exercise peek, poll, and drain crossing while the successor's first item is
unpublished, and check that consumers stop at a gap even if a later item is
ready. Both slot representations run with and without pooling.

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

The [queue core](../../src/queues/core.rs) (`sc_poll`, `sc_peek`, `sc_drain`,
`sc_transfer`, `size_long`, `try_acquire_consumer_lock_at`, `with_consumer_lock`)
discharges slot availability, slot reads and takes, callback and sink outcomes,
and rollback on normal sink refusal inside Verus across SPSC, live
multi-producer, and stationary bounded multi-producer protocols. Implicit Drop
of `ConsumerLock`, `HeadCommit`, `BoundedHeadCommit`, and `Core` during unwind
or final destruction lives in the pinned trusted module
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs).
