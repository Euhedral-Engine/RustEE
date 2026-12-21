# Single-role queue handles

A queue has separate single-producer and single-consumer roles. Constructors
that return initial handles give each single role to its corresponding
handle. Later checkout makes one attempt and returns `None` on contention.
The owner can move a live handle between threads. Dropping it makes that role
available again.

[Native role flags](../../src/queues/role_access.rs) produce an initial
permission for the exact atomic location and held or free write. A checked
checkout takes the current flag history and makes one strong Acquire
compare-and-exchange with Relaxed failure. Success reads the latest free
write and imports its view. Failure leaves the flag unchanged. Release
requires a view that covers the held write and publishes the caller's view.
The [concurrent consumer claim](concurrent-consumers.md) uses the same
transitions for its operation-scoped guard.

[Queue configuration](../../src/queues/core_config.rs) checks bounded and
unbounded capacity, the producer's initial window, and the consumer batch
cap. [Native queue construction](../../src/queues/queue.rs) selects the
initial role flags before sharing the core. Connecting the initial
permissions to the public handles and retaining the flag history through
native Drop remain caller obligations.

[Owned state](../sync/owned.md) expresses this requirement as local
`ViewSeen` evidence covering the view of the previous owner. A verified
transfer can carry a right in `ViewAt` and recover it with the receiver's
view after a matching acquire. The lifecycle lock and standard thread
contracts do not provide that weak-memory view. Verification of arbitrary
live-handle moves and the corresponding native Drop is open.

The [native SPSC cases](../../tests/spsc_queue.rs) exercise independent
roles, refusal while a role is held, and continued queue use when live
handles move to another thread and are released for checkout again.
