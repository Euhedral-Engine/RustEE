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

[Compact slot classification](../../src/queues/queue_utils.rs) checks the
encoding used by native slot reads. Address zero is empty,
address one is a link, and every non-null aligned payload address is full.

The claim proof covers the flag and its release right. Slot ownership,
publication, FIFO order, links, and chunk reclamation remain concurrent
queue obligations.

## Single-consumer head

The [native head accesses](../../src/queues/sp_access/native.rs) start
poll, peek, drain, and transfer with a Relaxed read of the latest head
when the sole consumer's view covers that write. A cursor ties the write to
the physical head and tracks the completed slot count across signed
ticket wrap. Peek leaves that count at zero. Poll advances after one
successful take. Drain counts each taken slot within the requested limit
and stops on an unavailable slot or a false keep callback. Transfer
advances tentatively before calling the sink. Normal acceptance counts
that slot. Normal refusal restores the slot and rolls the cursor back
without counting it.

The checked head Release requires a current cursor with no tentative
advance. At a chunk boundary, the Release publishes the successor's
logical start before the successor marker is released. The cursor then
carries the boundary write stamp forward to the next head publication.

The [queue core](../../src/queues/core.rs) supplies the sole consumer's
head right and view, the successor link and marker custody, and the
successful slot reads, takes, and restorations. The caller carries the
latest write into a subsequent consumer's view via the role handoff.
The checked head steps cover normal progress. Slot availability, callback
and sink outcomes, slot and chunk lifetime, and implicit Drop during
unwind remain caller obligations.
