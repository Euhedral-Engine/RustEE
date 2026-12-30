# euhedral-data-structures

Padded atomics, queues, sync cells and plain collections for RustEE.

**Documentation.** See [`../wiki/internals/concurrency/synchronization-primitives.md`](../wiki/internals/concurrency/synchronization-primitives.md#primitive-selection-matrix) for selecting primitives across ownership shapes and [`../wiki/internals/crates/euhedral-data-structures/INDEX.md`](../wiki/internals/crates/euhedral-data-structures/INDEX.md) for this crate's implementation internals.

**What it holds.** Padded atomics, queues in the four producer/consumer role pairs (single or multiple on each side), partitioned queues, bounded object pools (`pool`), the cells and claims that threads meet at (`sync`), and plain single-owner collections (`collections`).

## Modules

| Module | Main types |
|---|---|
| [`pool`](src/pool/README.md) | `SinglePool<T>` (one consumer), `SharedPool<T>` (any consumer), `PoolRecycler<T>` (weak return handle), `Pooled<T>` (auto-recycling `Box<T>` guard, `Send` when `T: Send` and `Sync` when `T: Send + Sync`), `PoolCapacityError`, `FreeIndexStack` (lock-free dense `u32` free-index stack), `FreeIndexStackCapacityError`, `SizeClassPool<const CLASSES: usize>` (lock-free per-class `u64` pool), and `SizeClassPoolCapacityError`. |
| [`collections`](src/collections/README.md) | `IndexedHeap<K>` (indexed binary min-heap), `Slab<T>` (slot table), `ListHead` / `ListLink` / `SlotStore` (intrusive doubly-linked lists), `IndexPool` (free-index stack that refuses a double release), and `U32SlotMap` (fixed-capacity `u32 -> usize` map). |
| [`queues::queue`](src/queues/queue.rs) | `Queue<T, P, C>` and its aliases `SpscQueue`, `MpscQueue`, `SpmcQueue`, `MpmcQueue`; the role handles `Producer` and `Consumer`; the roles `Single` and `Multi`; `Sink`, which a consumer can drain into. |
| [`queues::partitioned`](src/queues/partitioned.rs) | `PartitionedQueue` (and its four aliases): independent queues behind one handle pair, with `PartitionedProducer` and `PartitionedConsumer`. |
| `queues::PlainQueue` ([source](src/queues/plain_queue.rs)) | A single-thread FIFO with the same batch API. |
| [`queues::queue_utils`](src/queues/queue_utils.rs) | Sizing helpers: `MAX_SIZE`, `round_chunk_size`, `chunk_mask`, `unsigned_multiply_high`. |
| [`sync`](src/sync/mod.rs) | `ClaimCell<T>`: plain state one thread at a time claims; a claim fails instead of waiting. `CompletionHook`: a thread-safe hook that runs accepted callbacks once when it fires and returns refused callbacks untouched. `Mailbox<T>`: single-slot, latest-wins lock-free hand-off cell (`Send + Sync` when `T: Send`). `Owned<T>`: plain state handed from owner to owner, every access `unsafe`. `TakeAllStack<N>`: a lock-free intrusive stack any thread pushes to, sealed and taken whole by one thread. `LifecycleMutex<T>` and `LifecycleRwLock<T>`: the locks for start, stop and rebalance state. `Waiters`: a thread-safe cold-path waiter list for start, stop and rebalance waits. `HotScope`: a debug check that aborts when a lifecycle lock is taken inside per-item code, with `HotScope::count_lifecycle_locks` in debug builds. |
| [`atomics`](src/atomics/mod.rs) | `CachePadded<T>`; `ClosableCount`: a thread-safe count of entries that can be closed, and `Leaving`, a one-thread guard that leaves it for what it holds; `AtomicDouble`; `PaddedAtomicLong`, `PaddedAtomicDouble`; `PaddedAtomicLongArray`, `PaddedAtomicDoubleArray`; `PaddedLongAdder`, `PaddedDoubleAdder`. |

## Key concepts

### Role handles

A queue hands out **role handles** through safe Rust methods:

- A **`Single`** role has at most one live handle at a time. Its handle uses `&mut self` to produce or consume items.
  `try_producer` and `try_consumer` return `None` while that role is held. Dropping its handle makes it available again.
- A **`Multi`** role's `producer` or `consumer` returns a cloneable handle that may be used from many threads at once.

Use `new_with_handles`, `with_pool_and_handles`, or `bounded_with_handles` to construct a fresh queue and
its initial producer and consumer together. Partitioned queues also provide `with_partitions_and_handles`.
A failed partitioned checkout releases the acquired prefix before returning and leaves queued items intact.

So `MpscQueue<T>` gives a cloneable `Producer<T, Multi>` and one `Consumer<T, Single>`.

### Chunked queues

An unbounded queue (`Queue::new(chunk_size)`) may grow when the producer sees no usable slot.
Space may already exist or become available before the producer links the next chunk. On normal
return, `offer` accepts the item and `fill` takes the entire input. `with_pool` enables best-effort
reuse of retired chunks.

A bounded queue (`Queue::bounded(capacity)`) holds exactly `capacity` elements. When the producer
sees no free slot, `offer` may return the original item and `fill` may leave an ordered suffix, even
while a consumer is freeing space.
A consumer that sees an element sees everything its producer wrote before offering it.

Multi-producer reservation and resize proofs require the counter to advance less than one full cycle
from each tail or epoch write actually observed to a compare-and-exchange that depends on it. A full
cycle spans `2^63` item positions. At a successful epoch renewal, the logical epoch must be at or ahead
of the observed head by less than one full cycle. The distance includes consumer progress the producer
has yet to observe. The bounded full check also requires the observed head to be less than
`2^63 - capacity` item positions ahead of the observed tail. Unbounded queues have no configured
item cap. These proof conditions have no runtime enforcement, and safe-API behavior outside them
remains unresolved.
[Multi-producer proof scope](proofs/queues/multi-producer-resize.md#counter-cycle-scope)

A consumer inspects the published front with `peek` (single consumer) or `peek_with` (multiple
consumers), leaving it queued. `poll` removes and returns it. If a producer reserves the front
but has yet to publish it, these calls return `None` even if a later item is ready.
Following a chunk link keeps the same logical front. Peek never advances it. Poll and drain
advance it by the number of items they take.

`drain` hands the published FIFO prefix to a closure up to a limit and returns the count.
`drain_while` also stops before the first item matching its stop predicate. A consumer publishes
its progress at chunk crossings and when a batch ends. A `Multi` consumer can also return
`None` or stop draining when another consumer is active. `with_max_consume_batch` caps how many
elements one consumer takes at a time.

`drain_to` moves items to another queue's producer or a `Vec`.
An unpublished front item can also stop `drain_to` or end a `clear`, leaving later items queued.
A sink refusal stops `drain_to` and keeps the refused item at the front.

`size_long` is exact at rest for bounded queues and for unbounded queues with
`2 * backlog < 2^64 - W`, where `W` is the chunk's credit window in counter units.
It is an estimate while a thread is adding or removing items.
A single producer can publish items before updating the tail. Multiple producers claim tail
positions before publishing the items in them. The size estimate can lag published single-producer
items or include multi-producer positions whose items are unavailable.
[Idle queue size](proofs/queues/sizing-and-indexing.md#idle-queue-size)

### Plain queue

`PlainQueue` is a single-threaded FIFO. Its destructor consumes any remaining
items and contains each unwinding destructor panic. Declare borrowed values
before the queue so those values also outlive its destructor during an unwind.

```rust
use euhedral_data_structures::queues::PlainQueue;

let message = String::from("ready");
let mut queue = PlainQueue::new(4);
queue.offer(message.as_str()).unwrap();
drop(queue);
```

### Partitioned queues

A **partitioned queue** is several independent queues behind one handle pair. Producers pick a
partition (`offer_to(partition)`, `offer_seeded(seed)`: the same seed always picks the same
partition, or `offer` for a random one); consumers visit the partitions in order. There is no
ordering between partitions. A partitioned queue with one partition is FIFO.

A multi-producer handle also accepts `offer_counted(destination, item, guard)`.
Pass a `Leaving` guard holding one entry and an `OfferDestination` of
`Random`, `Seed(seed)` or `Partition(index)`. After success, the consumer
must leave the entry once. An invalid partition or a guard with any other
count returns the item unchanged and releases the held entries.

With a single consumer, use `drain_counted(&guard, consume, stop, limit)` to
hold each removed entry before its callback runs. Supply a guard for the
same count used for every queued item. A stop retains the front item and
continues at the next partition. Drop the guard to leave its entries.

```rust
use euhedral_data_structures::queues::{MpscQueue, PartitionedMpscQueue};

// Many producers, one consumer.
let (_, producer, mut consumer) = MpscQueue::<u32>::new_with_handles(64);
producer.clone().offer(1).unwrap();
producer.offer(2).unwrap();
let mut taken = Vec::new();
assert_eq!(consumer.drain_all(|item| taken.push(item)), 2);
assert_eq!(taken, [1, 2]);

// Four partitions; the same seed always lands in the same partition, in order.
let (partitioned, producer, mut consumer) =
    PartitionedMpscQueue::<u32>::with_partitions_and_handles(4, 64);
for item in 0..3 {
    producer.offer_seeded(7, item).unwrap();
}
let mut taken = Vec::new();
consumer.drain_all(|item| taken.push(item));
assert_eq!(taken, [0, 1, 2]);
```

### Plain collections

[`collections`](src/collections/README.md) provides single-owner (`&mut self`) structures, not safe to share across threads:

- **`IndexedHeap<K>`**: binary min-heap keyed by dense `usize` slot indices. Wrap keys in `std::cmp::Reverse` for a max-heap.
- **`Slab<T>`** and **`ListHead` / `ListLink`**: a slot table, paired with index-based doubly-linked lists over a `Slab<T>`, `Vec<T>` or slice (`SlotStore`). Several lists can share one store.
- **`IndexPool`**: a fixed-capacity stack of free indices over `0..capacity`; a duplicate or out-of-range release is refused.
- **`U32SlotMap`**: a fixed-capacity `u32 -> usize` hash map; an insert into a full map is refused.

```rust
use std::cmp::Reverse;
use euhedral_data_structures::collections::{
    IndexPool, IndexedHeap, ListHead, ListLink, Slab, U32SlotMap,
};

struct Item {
    label: &'static str,
    link: ListLink,
}

let mut slab = Slab::with_capacity(4);
let first = slab.insert(Item { label: "first", link: ListLink::new() }).ok().expect("reserved slot");
let second = slab.insert(Item { label: "second", link: ListLink::new() }).ok().expect("reserved slot");

let mut order = ListHead::new();
assert!(order.push_back(&mut slab, first, |item| &mut item.link));
assert!(order.push_back(&mut slab, second, |item| &mut item.link));
assert!(order.move_to_back(&mut slab, first, |item| &mut item.link));
assert_eq!(order.pop_front(&mut slab, |item| &mut item.link), Some(second));
assert_eq!(slab.get(first).map(|item| item.label), Some("first"));

let mut heap = IndexedHeap::with_capacity(4);
assert_eq!(heap.push(first, Reverse(10u32)), Ok(()));
assert_eq!(heap.push(second, Reverse(25u32)), Ok(()));
assert_eq!(heap.pop(), Some((second, Reverse(25u32))));

let mut pool = IndexPool::new(2);
let slot = pool.acquire().unwrap();
assert!(pool.release(slot));
assert!(!pool.release(slot));

let mut slots_by_id = U32SlotMap::with_max_entries(4).unwrap();
assert_eq!(slots_by_id.insert(1, first), Ok(None));
assert_eq!(slots_by_id.get(1), Some(first));
assert_eq!(slots_by_id.remove(1), Some(first));
```

### Bounded object pools

[`pool`](src/pool/README.md) provides bounded pools; all are thread safe (`SinglePool<T>` and `SharedPool<T>` for `T: Send`; `FreeIndexStack` and `SizeClassPool` unconditionally).

- **`SinglePool<T>`**: checkout by one owner (`&mut self`); any thread may return items.
- **`SharedPool<T>`**: checkout and return from any thread; `take` polls once and returns `None`
  on a miss.
- **`PoolRecycler<T>`** and **`Pooled<T>`**: a weak return handle, and a `Box<T>` guard that runs
  `reset: fn(&mut T)` and returns the box on drop.
- **`FreeIndexStack`**: fixed-capacity lock-free LIFO stack of dense `u32` indices in
  `0..capacity`; duplicate and out-of-bounds pushes return `false`.
- **`SizeClassPool<const CLASSES: usize>`**: lock-free per-class LIFO pool of `u64` values with
  whole-class `drain_class`. Construction allocates storage for the configured total entry limit.

```rust
use std::sync::Arc;
use euhedral_data_structures::pool::{FreeIndexStack, SharedPool, SinglePool, SizeClassPool};

let mut single = SinglePool::<Box<Vec<u8>>>::with_capacity(4).unwrap();
{
    let mut item = single.get_or_create_pooled(|| Vec::with_capacity(32), Vec::clear);
    item.extend_from_slice(b"frame-free");
}
assert!(single.take_pooled(Vec::clear).unwrap().is_empty());

let shared = SharedPool::<Box<Vec<u64>>>::with_capacity(8).unwrap();
let shared_item = Arc::new(shared.get_or_create_pooled(|| vec![10, 20], Vec::clear));
assert_eq!(shared_item.len(), 2);
drop(shared_item);
assert!(shared.take_pooled(Vec::clear).unwrap().is_empty());

let indices = FreeIndexStack::new_full(4).unwrap();
let idx = indices.pop().unwrap();
assert!(indices.push(idx));
assert!(!indices.push(idx));

let classes = SizeClassPool::<4>::with_max_entries(8).unwrap();
assert_eq!(classes.push(0, 42), Ok(()));
assert_eq!(classes.pop(0), Some(42));
```

### Padded atomics

The padded atomics follow Java's access modes: `get`/`set` are sequentially consistent, `*_acquire`/`*_release` match, and `*_opaque`/`*_plain` are relaxed. Integer arithmetic wraps. `AtomicDouble` compares raw bits, so the NaN payload and sign of zero matter. Logical array access addresses cache-spaced elements. Physical mode can access every backing slot, including padding. Fills and striped reductions visit logical elements only. A reduction reads each slot in order while writers can continue.

## Proofs

See the [proof overview](PROOFS.md) for verified guarantees, trusted
boundaries and instructions for running the checks.

Every user of this crate depends on `vstd` at the pinned version. A plain
build needs no unstable feature.

## Build and test

```sh
mise exec -- cargo test -p euhedral-data-structures
```

No features or special hardware are needed. The examples above run as doctests.
