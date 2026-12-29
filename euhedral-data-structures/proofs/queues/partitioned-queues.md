# Partitioned queues

The [partition table](../../src/queues/partitioned/layout.rs) creates the requested
number of partitions with the requested chunk and pool parameters. It acquires
producer and consumer handles in configuration order and selects a queue for
each checked size and emptiness query. A missing partition makes
no lower-level call.

The [partitioned facade](../../src/queues/partitioned.rs) proves
thread-local seed sampling (`partition_seed` via `thread_random::next_u64`),
configured-order partition iteration (`iter_partitions`), and `Multi` handle
cloning (`PartitionedProducer::clone` and `PartitionedConsumer::clone`,
preserving shared partition origins, bounded capacities, and checkout state).

The [producer entry points](../../src/queues/partitioned/producers.rs) select the
named partition or map the supplied seed to the partition range. A named
offer to an invalid partition returns the original item with no dispatch.
An offer without a seed uses the queue's thread-local random source. The
dispatch history records the actual selected producer, input, and returned
result. For a random offer it also records the seed supplied by the
thread-local source.

Constructing a verified producer or consumer returns a tracked dispatch
history bound to that wrapper. Verified calls borrow that same history.
The concurrent primitives append the handles, inputs, and outcomes they
actually dispatch. The wrapper proves the complete appended sequence.
An invalid index appends nothing. A drain also owns a fresh tracked
callback history. Each visit advances that same history with the supplied
callbacks and their resulting states. The drain consumes it to issue a
receipt. A checked caller supplies the dispatch history and receives the
drain receipt in `proof_with!`. Ordinary Rust uses the same method
signatures.

The [public drain methods](../../src/queues/partitioned/drains.rs) pass the
requested start and limit into the [traversal](../../src/queues/partition_traversal.rs).
The traversal visits each partition at
most once from the wrapped starting index. It passes the remaining budget to
each partition, never adds more than the caller's limit, and stops when the
budget is spent or every partition has been visited. The
[single- and multi-consumer adapters](../../src/queues/partitioned/drains.rs)
prove that each observation records the particular consumer selected,
the budget it received, and the count it returned. The callback trace
starts with the supplied callbacks and passes the resulting callback
state to the next partition. The wrappers require the supplied callback
preconditions before invoking a concurrent drain. Calls without a predicate
select the underlying drain operation with no stop.

The [batch proof](../../src/queues/verus/partitioned.rs) ties each delivery
to a distinct dequeue. For each reported item, `call_ensures` holds for the
consumer callback and, when supplied, a predicate result of `false`. A
reported stop requires a predicate result of `true` on the retained item.
The callback history records one handoff per partition visit. Neither a
handoff nor `call_ensures` counts individual invocations. In particular,
an extra predicate call whose result is ignored could satisfy the same
postconditions.

Both routes use [the same slot operation](../../src/queues/core/assembly/single_consumer.rs).
It evaluates the predicate once on the borrowed front. A match leaves
the item for the next operation. Otherwise it removes the item, advances
the head and calls the consumer once with the removed value. The
[stateful test](../../tests/partitioned_queues.rs) shares one predicate
between a targeted drain and a scan. It checks the order of every test,
both delivered sequences and the front left by the final match.

A scan indexes each batch by its actual partition, even after wrapping.
Each visit begins with the view returned by the previous visit. A single
consumer first joins the caller's view with its checkout view. The final
view covers every delivery and leaves a stopped item visible for the
next operation on that reader. A shared consumer can lose a later claim
after delivering a prefix. With exclusive checkout, each visited position
advances by exactly its batch count and every unvisited right stays intact.
A scan with a zero limit visits no partitions.

All twelve per-partition dispatch bridges in
[the verified dispatch bridge](../../src/queues/partitioned/trusted.rs)
(`queue_size`, `queue_is_empty`, `offer_single`, `offer_multi`, `poll_single`,
`poll_multi`, `peek_single`, `peek_multi`, `peek_multi_once`, `drain_single`,
`drain_multi`, and `clear_single`) are proven directly over the verified
single-partition `Queue`, `Producer`, and `Consumer` operations with no
`external_body` assumptions. Single- and multi-consumer drains call
`Consumer::drain_while_mut` to preserve callback state and preconditions across
partitions. Multi-producer wrappers carry per-partition live sessions,
observers, and cycle budgets in `PartitionedMpAccess` (paired with
`PartitionedMpHeads` from `PartitionedQueue::start_live_mp` in
[mp_access.rs](../../src/queues/partitioned/mp_access.rs)), accounting for
two counter units per in-range offer and leaving all budgets untouched on
out-of-bounds offers. Multi-consumer peeks forward the caller's `FnOnce`
callback directly via `Consumer::peek_with` and `Consumer::peek_with_inner`,
preserving non-`Copy` callbacks unchanged across misses. The callback runs on
the actual item at the winning position. Each visit records the publication and
release view on a hit, or distinguishes an unavailable front from a refused
claim on a miss. An exclusive checkout rules out a refused claim. It keeps
each acquired position unchanged and returns untouched rights for the remaining
partitions. Without that checkout, another consumer can take the observed item
before the next call.

Each drain visit consumes only the available FIFO prefix of that partition.
An unpublished front item, a matching stop item, or a busy multi-consumer
role can end the visit and leave budget for later partitions.

A [targeted drain](../../src/queues/partitioned/targeted.rs) records the
selected consumer, budget and callback arguments. Its
[batch](../../src/queues/verus/partitioned.rs) ties each callback value to
the ticket or reservation removed and the publication that became visible.
A short batch records a vacant front, a refused claim or the actual item
that matched the predicate. That item stays at the front for a single
consumer. A shared consumer needs uninterrupted checkout to keep another
consumer from taking it. An exclusive checkout advances only by the number
removed. A zero budget still records the selected visit. The single reader
keeps its ticket or reservation, front readiness and any held item. Checkout
can expose a previously parked item. It can also extend the reader's view
without testing or delivering an item. Poll, peek, clear and targeted drain
calls refuse an absent partition before dispatch.

A successful single-producer offer advances just the selected writer.
The next offer there uses the next ticket in the same publication registry.
A missing index leaves every writer unchanged.

A poll scan stops at its first hit. Each [visit](../../src/queues/verus/partitioned.rs)
identifies the partition's consumer, its position if acquired, and the views
before and after the operation. A hit carries the actual item and its publication
release. A miss carries either the observation of a vacant front slot or a
refused multi-consumer claim. A single consumer keeps its publication registry and advances its cursor
exactly once on a hit. A miss leaves the position unchanged. The scan leaves every unvisited
handle unchanged. When a caller supplies a visible multi-producer publication
for an acquired position, the poll must return that item. A later publication
in the same partition cannot satisfy a gap at the front.

By default a multi-consumer poll can compete for each claim. At construction
a verified caller can instead keep the exclusive rights for all partitions.
The rights start at position zero. A clone or a fresh consumer of the same
queue can use them only with the corresponding map. A poll with those rights
cannot lose a claim. A miss preserves that position, a hit advances it by one,
and unvisited rights are returned unchanged. A caller may relinquish the
exclusive rights and use the resulting shared passes for later polls.

A peek can also miss an unpublished slot or a busy consumer claim.
A single consumer joins the caller's view with its checkout view at each
visited partition. A queue-wide peek checks the partitions in order and
borrows the first available item a second time. Both reads observe the
same position and value. The cursor stays at that position, and the
checkout view covers the publication. A later poll can use the retained
single-writer ticket or the multi-producer release from that read even
after the producer's receipt is gone.

A multi-consumer peek passes the supplied callback forward unchanged across misses. Queue-wide drains,
polls and peeks can move to another partition after a miss while preserving
FIFO in each partition.

For size and emptiness queries, each visited partition contributes its head and tail observations
and the view after both loads. The next visit starts in that view. A
targeted query outside the configured range leaves the view unchanged.
The total saturates at the largest `u64`, and an emptiness scan stops
at the first nonzero sample. With activity on other threads these samples
can describe different moments, even within one partition. A nonzero
sample can include an unpublished reservation.

A caller that holds [idle positions](sizing-and-indexing.md#idle-queue-size) within
the distance bound for every partition gets the exact count at each
visit. The aggregate is the same saturating sum of those counts. A
targeted query needs evidence only for its selected partition. At startup
the unspent reservation budgets suffice for the multi-producer queues.
After an offer, the receipt names the actual publication, start view
and completion view. The caller can combine that receipt with the
selected single reader and the remaining reservation budget.

The pool limit a partition reports is the value its recycler stores.
The constructor sets that value to the requested limit.

Readiness decisions in poll, peek and
drain come from the selected consumer's actual operation.

A single consumer clears each partition in index order. Each
[receipt](../../src/queues/verus/cleared.rs) records the discarded FIFO
prefix and the observation that stopped it. The next partition inherits
the previous view, and the final checkout covers all discarded releases.
A [three-partition caller](../../tests/unit/partitioned_queue_client.rs)
passes the release of an offer to the middle queue. Its retained producer
credits bound the discarded counts to zero, one and zero. The middle
receipt identifies the offered item.

A [targeted call](../../tests/unit/queues/partitioned/clear.rs) leaves
every other consumer unchanged. An absent index leaves even the checkout
view unchanged. The single-writer example holds the writer across a
targeted clear and matches the two discarded tickets on opposite sides
of a link.

Multi-consumer clear [claims the partitions in order](../../src/queues/queue/consumer_claims.rs).
The guard retains the original reader position of every successful claim.
If a later claim fails, it releases just the acquired prefix. Each release
returns exactly the position acquired on that partition. The caller can
check this equality even with a nonempty prefix and no discarded items.

After all claims succeed, the guard drains one [FIFO prefix](../../src/queues/verus/cleared.rs)
per partition. Its first position is the acquired head and its end is the
position returned by the release. The checked release store observes the
acquisition timestamp as the latest locked write on that flag. A later use
of the same flag cannot supply the release for an earlier claim. The
[claim adapter](../../src/queues/queue/consumer_claims/trusted.rs) checks the
callback through the core drain. Normal completion and refusal release
explicitly. The native one-element slice, empty guard disposal and dispatch
of the destructor on unwind remain trusted.

An exclusive reservation for each partition rules out a failed claim.
A caller may use that map with a clone and recover each reservation at its
own next position. A targeted clear consumes only the selected reservation.
An absent index returns it unchanged. A [two-partition caller](../../tests/unit/partitioned_queue_client.rs)
uses a visible multi-producer publication to force the discard on one
partition while the other releases at zero. A [single-producer caller](../../tests/unit/queues/partitioned/clear.rs)
holds the selected writer stationary across a clear and checks both items
across a link.

Before dispatch, a clear names its destination history, the next event
index and whether it covers one or all partitions. Recording that event
consumes this receipt's append permission. The caller retains the drain
or refusal evidence. An individual clear also requires membership in the
history. These receipts describe the recorded attempt. They do not count
independent attempts made through other shared handles.

Each concurrent offer proves it returns a refused item intact and succeeds on
every in-range unbounded partition (yielding an `SpscEnqueue` or
`MpOfferReceipt` witness). Each concurrent drain proves its count is at most
its budget and preserves live handle identity across mutations via immutable
canonical handle snapshots. The underlying verified `Queue` owns FIFO within
each partition, each delivery's identity, the callback's observed result and
state, and role release. The crate-root
[external client proof](../../tests/unit/partitioned_queue_client.rs) exercises
all four role combinations (`Spsc`, `Spmc`, `Mpsc`, `Mpmc`) across both
`TaggedSlot` and `PointerSlot` storage using only `crate::queues::*` exports.

Each partition starts with an exclusive head cell. The constructor holds
all earlier cells while creating the next partition, proving that the cores
are distinct. Both initial and later handles refer to the configured core
at the same index. A single-role handle also carries that core's role right.

Single-role checkout attempts the partitions in order. A refusal names
the exact partition, role flag, cell and compare-exchange observation,
including the attempt's before and after views. Each earlier handle is
droppable under its recorded checkout view. The wrapper retains a joined
view covering those acquisitions. The same checks apply when every
partition succeeds.

Automatic drop of the vector on refusal and the per-handle Drop dispatch
remain outside this proof. The [native tests](../../tests/partitioned_queues.rs)
hold one role at each index in turn and immediately reacquire every
earlier role after refusal, without interference.
