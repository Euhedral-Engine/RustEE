# Single-role queue handles

A queue has separate single-producer and single-consumer roles. Constructors
that return initial handles give each single role to its corresponding
handle. Later checkout makes one attempt and returns `None` on contention.
The owner can move a live handle between threads. Dropping it makes that role
available again.

[Native role flags](../../src/queues/role_access.rs) keep each flag's history
and available right in the queue's atomic invariant. Initialization puts
the right in the invariant for a free role or gives it to the caller for a
held role. One strong Acquire compare-and-exchange with Relaxed failure
attempts checkout. Success reads the latest free write, imports its view,
and transfers that flag's unique right. Failure leaves the flag unchanged.
A live right for that flag proves checkout must fail. Checked release
consumes the matching right under a view covering its held write and
publishes the caller's view. The [concurrent consumer claim](concurrent-consumers.md)
uses the same transitions for its operation-scoped guard.

[Queue configuration](../../src/queues/core_config.rs) checks bounded and
unbounded capacity, the producer's initial window, and the consumer batch
cap. [Native queue construction](../../src/queues/queue.rs) selects the
initial role flags before sharing the core. The queue proof still needs to
connect the initial and reissued rights to the public handles through the
shared core.

[Owned state](../sync/owned.md) expresses this requirement as local
`ViewSeen` evidence covering the view of the previous owner. A verified
transfer can carry the same right in `ViewAt` and recover it after a
matching acquire gives the receiver the required view. Lifecycle lock and
standard thread contracts establish different properties and supply no
such view evidence for this proof.

The pinned [automatic Drop dispatch](../../src/queues/queue/role_drop.rs)
relies on Rust running a dropped handle's destructor and dispatching to
the corresponding single-role release on normal exit or unwind. Checked
release still requires the exact role right and current-thread view. The
[native SPSC cases](../../tests/spsc_queue.rs) exercise both roles, refusal
while held, release after live handles move between threads, and
reacquisition after an unwind.

## Handle composition

The [queue module](../../src/queues/queue.rs) owns construction and shared
types. It combines the [single-role adapters](../../src/queues/queue/spsc.rs)
and [multi-role adapters](../../src/queues/queue/mpmc.rs) independently for
each side. SPSC uses two single roles, MPSC uses a multi producer and a
single consumer, SPMC uses a single producer and a multi consumer, and
MPMC uses two multi roles. Compact-pointer queues use the same adapters.
The [shared core](../../src/queues/core.rs) links chunks and publishes slots
for every combination.

The wrapper proofs still need to tie each handle and operation to the
same core. Single-producer calls need the exclusive producer right and
view covering the current tail and epoch. Multi-producer calls need a
valid reservation and the matching chunk and slot rights. Single-consumer
calls need the exclusive consumer right and a view covering the current
head. A multi-consumer call needs the same access for the lifetime of its
successful claim and must release the matching right on exit. Fill and
transfer also need the exact accepted prefix, the custody of each
published item, and preservation of the refused item and remaining order.

The [producer credit](single-producer-credit.md),
[multi-producer reservations](multi-producer-resize.md),
[consumer claims and head steps](concurrent-consumers.md), and
[prefix fill](vector-prefix-fill.md) provide checked pieces of those
contracts. Composing them with the actual wrapper dispatch and shared
chunk and slot ownership remains a queue-level proof obligation.
