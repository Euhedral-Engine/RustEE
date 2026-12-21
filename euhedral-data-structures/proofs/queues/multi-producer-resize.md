# Multi-producer reservation and resize

## Ordinary reservation

The producer acquires the tail and epoch before attempting a reservation.
The tail sample carries the message of the write it read. When the
sampled epoch is exhausted and the head has freed room, the producer can
acquire the head and advance the epoch with a strong AcqRel CAS. Its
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

The [native queue core](../../src/queues/core.rs) freezes an exhausted
tail with a strong AcqRel compare-and-exchange that sets its low bit.
The checked access returns the exact read and write event on success.
Failure returns the value and event of a Relaxed read and grants no
resize claim.

The resizer installs the producer's new chunk pointer, stores the new
epoch with Relaxed ordering, and publishes the old chunk's LINK. A
sealed resize claim ties the epoch store to the physical queue words,
the sampled tail ticket and write stamp, and the configured window.
It records the LINK Release for the successor at that boundary. The
Release fetch-add that reopens the tail publishes a view covering both
the epoch store and the LINK Release. This update reads the frozen
write, clears the flag, and reserves the first slot of the successor.
The installed epoch and reopened tail preserve their logical positions
across signed wrap.

The caller ties the sampled ticket to its actual generation, relating
the epoch sample, predecessor's LINK slot, and staged successor cell.
The checked freeze requires that a matching write at or after the
sampled tail stamp is that same write. The caller supplies the view
covering the freeze through publication and establishes that the
frozen write remains current when it stores the epoch and reopens the
tail. It supplies LINK custody and the relation between the native
producer chunk pointer and the published successor.

A producer that acquires the reopened tail receives its publication
view. A successful ordinary reservation carries that view forward to
later readers. The proof takes the relation between logical positions
across the head and epoch history, generation identity at the CAS, and
chunk and slot custody as premises. The queue-level proof through full
ticket recurrence remains open.
