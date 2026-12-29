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
select the underlying drain operation with no stop. All twelve per-partition
dispatch bridges in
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
preserving non-`Copy` callbacks unchanged across empty partitions and proving
`call_ensures` on any returned result.

Each drain visit consumes only the available FIFO prefix of that partition.
An unpublished front item, a matching stop item, or a busy multi-consumer
role can end the visit and leave budget for later partitions.

A [targeted drain](../../src/queues/partitioned/targeted.rs) records the actual
consumer, requested budget, and callback arguments sent to that consumer.
Poll records each attempt and returns the first successful result. A poll
request is created only for an in-range partition and consumed by its poll. Checked
poll, peek, clear, and targeted drain calls refuse an absent partition before
dispatch. A poll or peek can miss a partition whose front slot is still
unpublished. A multi-consumer attempt can also miss a busy partition.
A queue-wide single-consumer peek checks in order and reads again
from the first partition that reported a value. A multi-consumer peek passes
the supplied callback forward unchanged across misses. Queue-wide drains,
polls and peeks can move to another partition after a miss while preserving
FIFO in each partition.

Queue-wide size is a saturating sum of sampled partition sizes. At rest it
counts items up to that limit when each partition is within its
[idle-size bounds](sizing-and-indexing.md#idle-queue-size). During concurrent activity, the samples can
come from different times, and a nonzero sample can include an unpublished
reservation. The emptiness report checks whether each size estimate is zero.
The pool limit a partition reports is a proven read of the limit its recycler
stores, which the constructors set to the requested value.
The sampled queue and value pairs are ghost values that the verified loop
builds from what the concurrent queue's sampling functions return, but a
verified body can build such a pair itself, so the proof does not yet rule out
a size or emptiness answer that never read a partition. This stays open: a
queue reference without a role holds no right to read the counters, so no
sample can be created from one until a shared invariant covers them.
Readiness decisions in poll, peek and
drain come from the selected consumer's actual operation.

Single-consumer clear records a clear of every configured partition in order.
Multi-consumer clear [claims the partitions in order](../../src/queues/queue/consumer_claims.rs).
It can start clearing only after acquiring every requested claim. On a
refusal, the guard releases precisely the acquired prefix without dispatching
a clear. The guard also releases those claims during unwinding. Its
[concurrent boundary](../../src/queues/queue/consumer_claims/trusted.rs) supplies
the [native release right](concurrent-consumers.md) from a successful
atomic acquisition. It associates that right with the partition, releases
it through the native claim, and drains one queue under its exclusive claim. The
proof records release and discard at those operations and checks their
complete ordered sequences. Acquisition stores each claim in the guard as
it succeeds. Normal completion and refusal explicitly release through the
same checked routine used by Drop. A discard requires a full claim set.
The multi-consumer receipt ties every release to the acquired timestamp
of that flag. The checked store observes it as the latest locked write.
A later use of the same flag cannot supply the release for an earlier claim.
Before dispatch, a clear names the destination history, its next event index
and whether it covers one or all partitions. Recording that event consumes
the receipt's append permission. The caller retains the drain or refusal
evidence. An individual clear also requires membership in the history.
The underlying multi-consumer discard and unwind dispatch remain trusted in
[the consumer-claim boundary](../../src/queues/queue/consumer_claims/trusted.rs).
Single consumers hold no claim and prove `clear_single` directly through
`Consumer::clear`.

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
