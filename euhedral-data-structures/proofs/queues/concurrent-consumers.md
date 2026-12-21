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
