# Multi-producer resize publication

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

The publication carries the observed epoch store and LINK Release.
Chunk lifetime, which epoch write is current under competing
reservations, and a proof excluding full ticket recurrence remain
caller obligations.
