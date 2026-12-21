# Single-role queue handles

A queue has separate single-producer and single-consumer roles. Constructors
that return initial handles give each single role to its corresponding
handle. Later checkout makes one attempt and returns `None` on contention.
The owner can move a live handle between threads. Dropping it makes that role
available again.

[Native handle checkout](../../src/queues/queue.rs) uses an Acquire
compare-and-exchange with Relaxed failure. Drop releases the role with a
Release store. The [concurrent consumer claim](concurrent-consumers.md)
verifies those same atomic transitions for its operation-scoped guard. The
single-role handle proof also requires the view of a live handle to follow
the handle when it moves.

[Owned state](../sync/owned.md) expresses this requirement as local
`ViewSeen` evidence covering the view of the previous owner. A verified
transfer can carry a right in `ViewAt` and recover it with the receiver's
view after a matching acquire. The lifecycle lock and standard thread
contracts do not provide that weak-memory view. Verification of arbitrary
live-handle moves and the corresponding native Drop is open.

The [native SPSC cases](../../tests/spsc_queue.rs) exercise independent
roles, refusal while a role is held, and continued queue use when live
handles move to another thread and are released for checkout again.
