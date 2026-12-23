# Mailbox

The latest atomic write owns the slot. A publication installs a boxed value,
and a successful take installs null. Each swap removes the exact immediately
preceding slot contents. The exclusive box permission carries the value and
its pointer's provenance. Its publication has a fresh identity and timestamp
even when two zero-sized boxes have equal pointers. The writer drops the
displaced value, the consumer receives the value it takes, and exclusive
teardown consumes the last slot permission before dropping its value.

A replacement publishes the new box with release ordering and acquires the
box it removes. Taking first reads with Acquire and can return immediately on
an empty observation. The AcqRel swap is what transfers ownership. Each operation's ticket records its
actual empty read or swap predecessor. Teardown detaches the original slot
authority before reading the pointer, and disposal retains the occurrence's
value witness. An ordinary
update can wait for the next tick.

The stopping publication and the consumer's recheck use the native SeqCst
pointer operations. If the stopping publisher failed its claim, an ordered
recheck after the final claim release must read at or after that publication.
At a free cut whose last claim write is the release being checked, the retry
cannot fail. The sampled claim history certifies that cut and names the actual
unlock. An intervening claimant participates through its own release
and recheck. If the stop publication has no
superseding publication before the recheck, a completed handoff means a take
removed the stop value. The checked publisher also covers a successful claim
by carrying its publication view into its own take. This proof concerns the
mailbox and claim protocol. The [stop protocol checks](../../src/sync/mailbox/protocol.rs)
are standing theorems: running code does not call them, and each requires
the caller's mailbox head and claim slot to be well formed, which the caller
supplies. The handoff result requires a correctly ordered lifecycle and normal return
from the participating operations.

The trusted boundaries implement Box allocation and reconstitution, native
pointer operations, and exclusive access through the mailbox destructor's
mutable reference. A disposal receipt is issued after the native destructor
returns. The slot invariant is closed before disposal, so the value's destructor
can open invariants of its own or unwind. Relaxed debug inspection reads the pointer and leaves
ownership in the slot.
