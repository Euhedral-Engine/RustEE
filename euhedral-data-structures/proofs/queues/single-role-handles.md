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

The flag proof creates a [receipt](../../src/queues/consumer_claim/receipt.rs)
for each Release store and refused compare-exchange. On `None`, public
`try_consumer` returns a tracked refusal that identifies the flag, cell,
observed held write and caller's before and after views. The role flag
proves these history facts for both roles. The producer's acquisition
helper also checks both views of its refusal on the matching flag and cell.
`try_producer` forwards its result and keeps the receipt private.
A Relaxed load and constructed update metadata could satisfy the same
failure relation. The relation alone cannot identify or count executed
instructions.

The [checkout source audit](../../../euhedral-hashing/tests/verus_trust/role_checkout.rs)
requires both public methods to forward one strong compare-exchange on
the selected flag. It checks the role projections, the operation and its
result, and the sole refusal construction from that operation's failure
branch. The audit rejects a skipped or second attempt, extra receipt or
substituted result in those bodies. It compares source with reviewed implementations.
It relies on review for Rust name resolution and macro expansion and on
the existing weak-memory primitive for the atomic operation. It does not
prove partition traversal or automatic destructor dispatch.

Each [writer release](../../src/queues/queue/role_types/role_drop/release.rs)
records the next unpublished ticket with that flag write. A successful
[checkout](../../src/queues/queue/role_types/handle_assembly.rs) that
reads that release resumes at exactly that ticket. If the incoming view
covers a free release, a [failed checkout](../../src/queues/consumer_claim.rs)
must have read a later held write. A competitor can win first.

The [single-writer clients](../../tests/unit/queues/spsc_producer.rs)
keep earlier publications through the handoff. Every successfully
reissued writer starts beyond those publications, even when another
producer held the role in between. In a direct handoff, two equal items
from the earlier writer retain their order ahead of the next writer's
item. A transfer that refuses the second item leaves it at the front.

The outer queue has a separate erased permission for consumer checkout.
Shared attempts borrow it. Exclusive access to the queue lets a caller
take that permission while both handles still own their Arcs. The
[checked release](../../src/queues/queue/role_types/role_drop/release.rs)
can record its free write in the permission and in the same flag
invariant. While the permission is out, another checkout cannot borrow
it. The compare-exchange must use a view containing that Release.
It cannot fail by observing an older held write, and its success
returns the original role under the next stamp. The caller can then
return the permission to the queue. The reader and role right travel
through the same flag invariant in both cases.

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

The [public capacity readers](../../src/queues/queue/role_types.rs) on
the queue, producer and consumer call the checked Core reader. Both bounded
constructors preserve the requested item count through ring rounding. All four
unbounded constructors report `u64::MAX` regardless of chunk size or pool
limit. These guarantees apply to returned queues and initial handles for
every role and slot type. Later [handle issuance](../../src/queues/queue/role_types/handle_assembly.rs)
preserves the same bound on successful single-role checkout, multi-role
issuance and the internal clone helper.

[Public contract checks](../../tests/unit/queue_checkout.rs) cover a bound
of three on four slots, later handles and both unbounded pool choices.
Capacity reporting alone does not establish admission, offer or size.
`Queue::with_max_consume_batch` and `Queue::max_consume_batch` are verified in
[mpmc.rs](../../src/queues/queue/mpmc.rs) (delegating unique-owner `Arc::get_mut`
configuration to [trusted_drop.rs](../../src/queues/core/trusted_drop.rs)) and
covered at runtime by [multi_consumer_queues.rs](../../tests/multi_consumer_queues.rs).

Bounded `offer` and `fill` use the existing slots. The
[checked growth decision](../../src/queues/core/assembly/growth.rs)
returns `None` exactly when the core is bounded. Otherwise it returns a
private receiver for that same unbounded core. Acquiring a fresh or pooled
chunk, linking it and installing it as the producer's new chunk require
that receiver.

The [offer dispatch audit](../../../euhedral-hashing/tests/verus_trust/rules.rs)
checks the verified single-producer entry points, forbids plain duplicates in
`core.rs` and `queue/spsc.rs`, and audits multi-producer dispatch.
When the single producer exhausts its bounded credit, it attempts a
[credit refresh](single-producer-credit.md). If that returns `None`,
`offer` returns the original item in `Err`. The unbounded path either
renews credit or installs a successor. The [multi-producer reservation](../../../euhedral-hashing/tests/verus_trust/prefix_fill.rs)
retries or reports full on the bounded branch before any freeze or resize.
Only that full result returns the original item in `Err`. On the unbounded
path a producer retries or obtains a reservation, including the first slot
of a successor after resize.

On a bounded queue both producer roles may refuse when they see no free
slot. Consumer progress may still be unpublished or may follow the
producer's sample. A later release does not invalidate that refusal.
The [bounded comparison](counter-limits.md#bounded-refusal) concerns
the observed positions. A normally returning unbounded `offer`
always accepts the item. The [fill loops](vector-prefix-fill.md) use
the same room decisions. These are normal-return properties, with no
termination guarantee.

Verus checks the growth decision, the receiver invariant, the complete
public single-producer [offer and fill methods](../../src/queues/queue/role_types/single_producer.rs)
along with their [Core implementation](../../src/queues/core/assembly/single_producer.rs),
and the public multi-producer [offer, fill, and sink push methods](../../src/queues/queue/role_types/multi_producer.rs)
with [live multi-producer sessions](../../src/queues/queue/role_types/multi_producer/session.rs)
across both bounded and growing queues and both slot layouts (`TaggedSlot<T>`
and `PointerSlot<T>`). Constructor-rooted clients in
[spsc_producer.rs](../../tests/unit/queues/spsc_producer.rs) and
[mpmc_consumer_client.rs](../../tests/unit/mpmc_consumer_client.rs) verify
`offer`, `fill`, chunk growth, refusal with the original item unchanged, bounded
partial suffix preservation, cycle-budget replenishment from consumer head
observations, `Sink<T>` transfer into `Producer<T, Multi, S>`, `release_claim`,
and the returned handle when `try_producer` succeeds.

[Owned state](../sync/owned.md) expresses the transfer requirement as local
`ViewSeen` evidence covering the previous owner's view. The proof of a moved
handle's readiness uses the receiver's view from a matching Acquire. The
receiver must have that view before using or releasing the role. Native
`Send` provides Rust ownership transfer. Verification requires separate
evidence of the memory ordering.

The pinned [automatic Drop dispatch](../../src/queues/queue/role_types/role_drop.rs)
relies on Rust running the destructor and dispatching to the matching checked
release on normal exit or unwind. Release consumes the actual handle's role
right and uses its flag's Release store. The exclusive consumer
client proves reacquisition from the checked release body. Proving this
for automatic destruction also needs evidence that Rust ran the hook
under the required view. The [native SPSC cases](../../tests/spsc_queue.rs)
exercise both roles, refusal while held, reacquisition on the same queue
after an ordered thread handoff, and reacquisition after unwind.

Each role defines one predicate, `droppable(view)`, equal to the precondition of the
proven `release_claim`. The dispatch assumes it: Rust calls the hook once, and the handle is
droppable under the dropping thread's view. The proven operations that return or change a
handle ensure it across both bounded and growing queues and both `TaggedSlot<T>` and
`PointerSlot<T>`: all single-role and multi-role constructors (`SpscQueue`, `SpmcQueue`,
`MpscQueue`, `MpmcQueue`, and their `Pointer*` variants), `try_producer`, `try_consumer`
(with `attach_spsc_from_queue` for deferred checkouts), single-producer `offer` and `fill`,
and single-consumer `poll`, `peek`, `drain`, `drain_all`, `drain_while`, `clear`,
`drain_to`, `drain_to_inspect`, `QueuedBatch::{of, next}`, `size_long`, and `is_empty`.
[Partitioned checkout](partitioned-queues.md) proves that a refused
checkout leaves every earlier handle droppable under its recorded view.
The wrapper retains a view covering those acquisitions. Rust drops the
vector and dispatches each handle's destructor on refusal.

A consumer stays droppable under any later view that includes the original
one (`droppable_later`). For both `TaggedSlot<T>` and `PointerSlot<T>` across
bounded and growing SPSC queues, a peeked front is held in the consumer's
`SpscActiveFront` custody. Before clearing the flag, `release_claim` parks any
held front and growing consumer cursor into the consumer parking protocol
(restoring any compact word loan and preserving the claimed publication without
emitting extra native instructions).

The flag records both the parking mark and SPSC reader progress
`(spsc_ticket, spsc_held_peek, spsc_front_ready)` in `release_marks` at the
Release store's timestamp (`FlagReleased::spsc_progress()`). Under exclusive
checkout handoff (`Queue::take_consumer_checkout` /
`Queue::return_consumer_checkout`), the successful `try_consumer` that reads
that Release store takes the matching reader and transfers its ticket, held-peek,
and front-ready state through `Consumer::received_spsc_release` and
`Consumer::attach_spsc_from_queue`, proving unconditionally that
`peek -> release_claim -> try_consumer -> poll` returns the exact same front
item across all four bounded/growing and tagged/pointer variants.

The public single-consumer methods in `queues/queue/spsc.rs` (`poll`, `peek`,
`drain`, `drain_all`, `drain_while`, `clear`, `drain_to`, `drain_to_inspect`,
`size_long`, `is_empty`), the public multi-consumer methods in `queues/queue/mpmc.rs`
(`with_max_consume_batch`, `max_consume_batch`, `poll`, `peek_with`, `drain`,
`drain_all`, `drain_while`), `SinkPush<T>` for `Producer<T, Multi, S>` in
`queues/queue/sink/trait_def.rs`, and `QueuedBatch` in `queues/queue/batch.rs`
run directly through the verified Core paths (`Core::sc_poll`, `Core::sc_peek`,
`Core::sc_drain`, `Core::sc_transfer`, `Core::size_long`,
`Core::try_acquire_consumer_lock_at`) across SPSC, MPSC, SPMC, and MPMC queues and
preserve `droppable` across every normal exit.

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

During [exclusive cleanup](automatic-cleanup.md) the owner can withdraw
an enrolled reader and writer from the free flags. A retained front
still counts as unread. The bounded scan recovers its claim from the
shared cursor or the separate compact parking slot. A growing queue
can keep the retained front in an earlier chunk. These checks require
the last owner's view to cover both handoffs and the allocation.

## Handle composition

The [queue module](../../src/queues/queue.rs) groups the public constructors
and shared handle types. It combines the [single-role adapters](../../src/queues/queue/spsc.rs)
and [multi-role adapters](../../src/queues/queue/mpmc.rs) independently for
each side. SPSC uses two single roles, MPSC uses a multi producer and a
single consumer, SPMC uses a single producer and a multi consumer, and
MPMC uses two multi roles. Compact-pointer queues use the same adapters.
The [shared core](../../src/queues/core.rs) links chunks and publishes slots
for every combination.

Single-producer and single-consumer operations compose their tracked handle
rights end-to-end across both `TaggedSlot<T>` and `PointerSlot<T>` and both
bounded and growing queues (`queues/queue/role_types/single_producer.rs`,
`queues/queue/role_types/single_consumer.rs`, `queues/queue/spsc.rs`,
`queues/queue/batch.rs`, `queues/queue/sink.rs`,
`queues/core/assembly/single_producer.rs`, and
`queues/core/assembly/single_consumer.rs`). Verified clients in
[spsc_producer.rs](../../tests/unit/queues/spsc_producer.rs) and crate-root
[spsc_consumer_client.rs](../../tests/unit/spsc_consumer_client.rs) prove
FIFO order across `offer`, `fill`, `poll`, `peek`, `drain`, `drain_while` and
`clear` under the publication and ownership conditions above,
queue-to-queue `drain_to` item preservation through `Producer::borrow_enqueue`,
custom `RefusingSink<T>` refusal rollback via the blanket `Sink<T>` impl, and
`peek -> release -> try_consumer -> poll` handoff across all four bounded/growing
and tagged/pointer variants.

A [batch visit](../../src/queues/queue/batch.rs) takes its initial budget from
the consumer's actual size sample. An idle witness gives the exact count on
a bounded queue and within the documented [size range](sizing-and-indexing.md#idle-queue-size)
on a growing queue. Concurrent size estimates can include reservations that
have not published a value. Each successful `next` spends one unit. A missed
front spends the rest. Zero budget leaves the consumer at the same position
even when the next publication is visible. The
[public client](../../tests/unit/mpmc_consumer_client.rs) samples two items,
consumes one, publishes a third and leaves that third item for the next
visit. It also samples an empty queue before a later publication.

Multi-producer and multi-consumer composition covers all four
queue roles (`SpscQueue`, `SpmcQueue`, `MpscQueue`, `MpmcQueue`, both `TaggedSlot<T>`
and `PointerSlot<T>`, bounded and growing) in `queues/core.rs`, `queues/queue.rs`,
`queues/queue/mpmc.rs`, `queues/queue/spsc.rs`, `queues/queue/batch.rs`,
`queues/queue/sink/trait_def.rs`, and `queues/queue/consumer_claims/trusted.rs`.
External crate-root client [mpmc_consumer_client.rs](../../tests/unit/mpmc_consumer_client.rs)
verifies multi-consumer `poll`, `peek_with::<R>`, `drain`, `drain_all`, `drain_while`,
`with_max_consume_batch`, `MpscQueue` single-consumer `peek`/`drain_while` held-front
authentication, `QueuedBatch` on MPSC, positive head-progress `MpCycleBudget`
replenishment through public APIs alone, and verified `SinkPush<T>` transfer into
`Producer<T, Multi, S>`. Partitioned queue adapters (`queues/partitioned/*`) and
exclusive `Core::drop` teardown remain outside this proof scope.
