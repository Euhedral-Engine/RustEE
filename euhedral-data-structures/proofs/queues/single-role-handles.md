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

A release returns a [receipt](../../src/queues/consumer_claim/receipt.rs) that
only the proof of the Release store can create, while the flag's invariant is
open. It names the flag, its atomic cell, the role and the store, and every
release and checkout states that the cell is the flag's own, so a release that
never wrote the flag, or that wrote another cell, does not verify. A refused attempt likewise returns a receipt
made from the failed update's own step: a relaxed or acquire load of a taken
flag, with the history unchanged. A body that never tries the flag does not
verify. A checkout that returns `None` hands back the refusal receipt of the
flag it tried, and a checkout that returns a handle exports its release bound
and its enrolled writer or reader. The model's histories are values, so a body
that already holds a view containing a taken write could still state a
refusal without trying the flag. The receipt does not rule that out.
A checkout that takes the role, tries again, drops the right it holds and
returns the second refusal also verifies: rights can be dropped, so no receipt
can show that the flag was never left taken by the caller's own attempt.

[Queue configuration](../../src/queues/core_config.rs) checks bounded and
unbounded capacity, the producer's initial window, and the consumer batch
cap. The [shared Core constructor](../../src/queues/core/assembly.rs) builds
the first chunk, recycler, and role flags. The
[public constructors](../../src/queues/queue/construction.rs) put the
initialized Core in one Arc and clone it for the two handles. Each single
handle carries its matching initial or acquired right in an erased tracked
field. Authority remains with the handle across moves and borrows. The proof
binds the role to the exact flag location and claim identity in the shared
Core. The native handles keep the same Arc allocation. The sealed slot factory
passes each representation's initialized slot rights through the boxed
sequence into the first chunk. Core construction checks those rights against
the matching raw box lease and returns them with the first chunk's pointer,
slot sequence, and head cell binding. Shared queue operations still need to
take custody of these slot rights and the cursor and recycler rights.

[Owned state](../sync/owned.md) expresses the transfer requirement as local
`ViewSeen` evidence covering the previous owner's view. The proof of a moved
handle's readiness uses the receiver's view from a matching Acquire. The
receiver must have that view before using or releasing the role. Native
`Send` provides Rust ownership transfer. Verification requires separate
evidence of the memory ordering.

The pinned [automatic Drop dispatch](../../src/queues/queue/role_types/role_drop.rs)
relies on Rust running the destructor and dispatching to the matching checked
release on normal exit or unwind. Release consumes the actual handle's role
right and uses its flag's Release store. One strong checkout succeeds when
it reads that role's matching latest free Release. An unconditional
reacquisition proof still needs evidence of the automatic Drop write and
exclusion of intervening writes. The [native SPSC cases](../../tests/spsc_queue.rs)
exercise both roles, refusal while held, reacquisition on the same queue
after an ordered thread handoff, and reacquisition after unwind.

Each role defines one predicate, `droppable(view)`, equal to the precondition of the
proven `release_claim`. The dispatch assumes it: Rust calls the hook once, and the handle is
droppable under the dropping thread's view. The proven operations that return or change a
handle ensure it: the bounded constructors, bounded offer, bounded poll, the bounded peeks of
the compact slot type, and the checked resume of a parked front. The unbounded constructors and
the partitioned checkouts have no `droppable` contract yet.

A consumer handle that holds a peeked front is droppable when the front is ready to park: the
reader is lent to the front, its idle parking receipt is the one of this queue, and the front is
the exact claimed one, visible to the dropping thread. `release_claim` then hands the front back
first. A ghost hook of the sealed slot storage, `park_held`, restores the front to the shared
custody and parks the claimed reader with it at the flag and stamp of the role, so that the
next holder of the role takes the same front again. The hook needs the bounded protocol and not
the Core. It creates its credits inside `release_claim`, which now opens any invariant, and it
adds no instruction. The tagged slot type has no front, so its hook is empty.

The peek of the tagged slot type has no proof at the handle yet. Its front type is `()`, the
ready predicate of the tagged storage is false, and the empty hook is right only as long as no
tagged peek can leave a claimed reader behind. A tagged peek must bring its own parking proof.

A first holder of a deferred free flag carries no parking receipt, so it cannot hold a peeked
front under these contracts. The public `peek` and `poll` of the single consumer run through
the Core's own loops and not through these handle operations, so the public calls are not yet
covered by `droppable`.

An enrolled bounded consumer role carries its affine physical reader in the
handle while held and in the same flag invariant while free. Enrollment binds
one reader identity to that flag and the shared Core's exact head counter. The matching Release returns the reader
under a view covering its progress. The successful Acquire moves it back into
the reissued handle under the acquired view and the new claim stamp. The stamp
of the earlier free write cannot authorize the reissued handle. The
[role proof client](../../tests/unit/queues/core/actual_arc_role_control.rs)
uses the flag's enrollment receipt to authenticate that identity after
checkout.

The bounded SPSC constructors seal the flag before sharing the Core. With
initial handles, the consumer receives the original reader alongside its
held role. Without initial handles, the constructor parks the original reader
in the initially free flag and retains the matching enrollment receipt in
the Core. Checked checkout for this startup path requires a receiver view covering the
initialized slots, because the original false flag write may precede that
view. The constructor's startup packet supplies this view through the
checked `bounded_checkout_view` projection. Later releases publish the view
covering the returned reader's current progress. Bounded queues with a
multi role accept any initial consumer view on their unattached startup
path.

Exclusive cleanup still needs to withdraw the parked reader from the adopted
allocation and establish visibility of its terminal slot records.

## Handle composition

The [queue module](../../src/queues/queue.rs) groups the public constructors
and shared handle types. It combines the [single-role adapters](../../src/queues/queue/spsc.rs)
and [multi-role adapters](../../src/queues/queue/mpmc.rs) independently for
each side. SPSC uses two single roles, MPSC uses a multi producer and a
single consumer, SPMC uses a single producer and a multi consumer, and
MPMC uses two multi roles. Compact-pointer queues use the same adapters.
The [shared core](../../src/queues/core.rs) links chunks and publishes slots
for every combination.

Queue operations still need to use the tracked rights carried by their
handles. Single-producer calls need the exclusive producer right and view
covering the current tail and epoch. Multi-producer calls need a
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
