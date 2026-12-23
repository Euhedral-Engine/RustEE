# Multi-producer reservation and resize

The epoch tells producers how far they can reserve before checking the
head again. A successful tail CAS assigns a range to one producer. Each
slot then tells the consumer when its item is ready.

## Counter-cycle scope

The [counter limits](counter-limits.md) apply separately to the tail and
epoch writes a producer observes. Signed rollover is allowed. The proof
requires each observation to stay within one cycle until the CAS that
uses it. It also bounds the distance between the observed head and the
other counters. These conditions have no runtime checks.

The checked [ticket receipt](../../src/queues/sp_access/verus/history.rs)
identifies the physical atomic word and the exact write stamp. The
[arithmetic lemma](../../src/queues/verus/ticket_period.rs) proves that equal
ticket bits denote the same logical position when the positions differ by
less than a full cycle. Both histories start at the constructor's actual
writes. Ordinary reservations, freezes, and reopening advance the encoded
tail strictly. The freeze contributes one counter unit, and reopening
contributes the second. A matching tail CAS within the bound therefore
reads exactly the stamp the producer sampled.

The epoch history is nondecreasing, with each write recorded at its actual
stamp. A renewal and a resize install can grant the same logical epoch.
The epoch CAS returns the actual read event and the successful write event.
A matching read within the bound denotes the sampled logical epoch, even
if its write stamp differs.

## A renewal racing a resize

A producer can read the epoch, pause, then try to renew it after a peer
has installed a new epoch. If the producer saw the previous install, the
writes since that install have consecutive timestamps. The only place
for a successful delayed CAS before the new install is immediately after
the last of those writes.

When the producer observed a head at or below the frozen tail, its
[renewal](../../src/queues/sp_access/verus/history/epoch.rs) grants at most
as much room as the resize. Even if both grant the same amount, each
write keeps its own timestamp. The resize remains the latest write.
The [checked example](../../tests/unit/queues/core/multi_producer_epoch.rs)
also covers a failed CAS that reads the newly installed epoch.

The [epoch history proof](../../src/queues/sp_access/verus/history/epoch/preserve.rs)
keeps this bound across later installs once the current epoch covers the
delayed grant. A competing renewal either fills a
candidate gap or inserts after an earlier write that already bounds
the delayed grant. Its new write cannot become another matching read
before the delayed producer's actual observation recurs. That follows
from the competing CAS's strict logical advance and the per-observation
counter bound. The [general callers](../../tests/unit/queues/core/multi_producer_epoch/induction.rs)
check both cases against the actual atomic operations.

## Ordinary reservation

The producer acquires the tail and epoch before attempting a reservation.
The tail sample carries the message of the write it read. When the
sampled epoch is exhausted, the producer acquires the head. If that
sample shows room, it can advance the epoch with a strong AcqRel CAS. Its
successful update carries that head sample and records the new limit.
Both the sampled epoch and a successful renewal provide evidence tied
to the physical queue words assigned at initialization. Reservation
and freeze borrow the epoch authority from that same pair.

The strong AcqRel tail CAS claims the smaller of the requested count
and the available room for a current same-generation sample. Tail
history starts with one write and stays consecutive through reservation,
freeze, and reopening. A successful update cannot insert its write after
an earlier stamp, since that write stamp would already exist. A failed
CAS gives a Relaxed read and no claim. The producer retries from a new
tail sample.

An epoch update grants room for producers to compete for. A successful
tail CAS gives one producer the interval. The producer can publish its
items later through their slots. The consumer stops at the first empty
reserved slot, even if a later reserved slot is ready. The head stays
with that unready slot and the consumer keeps its chunk live.

## Resize publication

When the sampled epoch equals the tail and the observed distance reaches
or exceeds the window, an unbounded producer may attempt to grow. The
[native reservation loop](../../src/queues/core.rs) shared by `offer`
and `fill` checks the sampled tail with a strong AcqRel compare-and-exchange
that sets its low bit. It does not recheck the head. Space may already
exist or open before the successor is linked. The [source audit](../../../euhedral-hashing/tests/verus_trust/prefix_fill.rs)
checks this decision. The [resize race test](../../tests/unit/queues/core.rs)
drains the original chunk between the full observation and the freeze.
The checked access returns the exact read and write event on success.
Success establishes that the sampled epoch and tail have the same
logical position. Failure returns the value and event of a Relaxed
read, preserves both prior samples, and grants no resize claim.

The resizer installs the producer's new chunk pointer, stores the new
epoch with Release ordering, and publishes the old chunk's LINK. An
Acquire that reads this epoch write receives the resizer's view of the
head even if the tail is still frozen. A sealed resize claim ties the
epoch store to the physical queue words, the sampled tail ticket and
write stamp, and the configured window.
It records the LINK Release for the successor at that boundary. The
Release fetch-add that reopens the tail publishes a view covering both
the epoch store and the LINK Release. This update reads the frozen
write, clears the flag, and reserves the first slot of the successor.
The installed epoch and reopened tail preserve their logical positions
across signed wrap.

The caller ties the sampled generation to the predecessor's LINK slot and
staged successor cell. The caller supplies the view
covering the freeze through publication and establishes that the
frozen write remains current when it stores the epoch and reopens the
tail. It supplies LINK custody and the relation between the native
producer chunk pointer and the published successor. The epoch Release
carries the head floor the resizer has acquired. The caller establishes
that the floor is sufficient for the logical credit calculation.

A producer that acquires the reopened tail receives its publication
view. A successful ordinary reservation carries that view forward to
later readers.

The consumer acquires the old slot's LINK before releasing the head
at the chunk boundary. The boundary head write therefore carries the
epoch install for that LINK. A head write can already hold the same
ticket before the consumer crosses the boundary. The
[head-history proof](../../src/queues/sp_access/verus/multi_producer/head_boundary.rs)
uses the boundary's physical write stamp. Earlier observations are at or
below the frozen tail. Observations of that write or a later head write
receive the install, provided each later head writer keeps the previous
publication view. At the boundary, a consumer that has seen the current
vacancy can still read EMPTY after the producer releases LINK. It keeps
the staged successor and its current head cursor in that case. A single
Acquire of LINK authorizes the move. The [traversal check](../../tests/unit/queues/chunk/multi_producer_head/traversal.rs)
uses the matched LINK Acquire to follow the exact successor, clears both
predecessor words, and calls the same
[head update](../../src/queues/core/storage/boundary.rs) as the queue.
That update stores the new head pointer and then releases the boundary
head. The [entry operation](../../src/queues/core/storage/boundary.rs)
uses the matching boundary and successor allocation. It reads the
marker and leaves a marker that is already set unchanged. A single
producer needs the consumer's entry Release to renew credit in that
successor. It can [grow again](single-producer-credit.md) before entry.
In the [checked entry schedule](../../tests/unit/queues/chunk/growing_boundary.rs)
the consumer returns the predecessor before the producer updates its
chunk cursor. The [old-slot check](../../tests/unit/queues/chunk/multi_producer_head/pre_crossing.rs)
shows why a current-generation EMPTY or LINK at the frozen boundary
prevents a FULL observation from advancing past it. A head publication
after taking an earlier item preserves the bound. The full queue still
needs to retain these rights and the boundary evidence across consumer
changes. The [head observer](../../tests/unit/queues/chunk/multi_producer_head.rs)
uses the native head Acquire to recover the corresponding install view.

## Remaining caller obligations

The queue-level proof still needs to establish these properties.

- **Coherence across words.** The observed epoch and head must justify credit
  at the sampled tail. The caller needs to retain the checked head
  boundary across the relevant installs and consumer handoffs.
  A resize installs credit at or above prior epoch
  positions and must see the preceding install. CAS writes are consecutive
  after that install, so the next install follows the whole suffix, including
  renewals outside the resizer's view.
- **Chunk and slot custody.** Tie the sampled generation and reserved
  positions to the live chunk and its slots.
