# euhedral-data-structures

Cache-line padded atomics and lock-free chunked queues for RustEE. It is a port of the upstream
Java `euhedral-data-structures`, padded the same way: where Java pads with dead `long` fields, a
`#[repr(align(128))]` wrapper ([`CachePadded`](src/atomics/padding.rs)) pads the same groups of
fields in the same order.

**Documentation.** See [`../wiki/internals/concurrency/synchronization-primitives.md`](../wiki/internals/concurrency/synchronization-primitives.md#primitive-selection-matrix) for selecting primitives across ownership shapes and [`../wiki/internals/crates/euhedral-data-structures/INDEX.md`](../wiki/internals/crates/euhedral-data-structures/INDEX.md) for this crate's implementation internals.

**Where it sits.** Depends on `euhedral-hashing` (for 32-bit key mixing in `U32SlotMap`), plus
`loom` under `--cfg loom`. It holds the padded atomics, the chunked queues in the four
producer/consumer role pairs (single or multiple on each side), partitioned queues, bounded
lock-free object pools (`pool`), the cells and claims that threads meet at (`sync`), and plain
zero-steady-state-allocation collections (`collections`).

## Modules

| Module | Main types |
|---|---|
| [`pool`](src/pool/README.md) | `SinglePool<T>` (single-consumer batch-drained bounded pool), `SharedPool<T>` (multi-consumer bounded pool with bounded contention retry), `PoolRecycler<T>` (weak return handle), `Pooled<T>` (auto-recycling `Box<T>` guard that is `Send` when `T: Send` and `Sync` when `T: Send + Sync`), and `PoolCapacityError`. |
| [`collections`](src/collections/README.md) | `IndexedHeap<K>` (tombstone-free indexed binary min-heap), `Slab<T>` (dense slot table with intrusive free list), `ListHead` / `ListLink` / `SlotStore` (intrusive doubly-linked lists), `IndexPool` (fixed-capacity free-index stack with double-release guard), and `U32SlotMap` (fixed power-of-two `u32 -> usize` open-addressing map with backward-shift deletion). |
| [`queues::queue`](src/queues/queue.rs) | `Queue<T, P, C>` and its aliases `SpscQueue`, `MpscQueue`, `SpmcQueue`, `MpmcQueue`; the role handles `Producer` and `Consumer`; the roles `Single` and `Multi`; `Sink`, which a consumer can drain into. |
| [`queues::partitioned`](src/queues/partitioned.rs) | `PartitionedQueue` (and its four aliases): independent queues behind one handle pair, with `PartitionedProducer` and `PartitionedConsumer`. |
| `queues::PlainQueue` ([source](src/queues/plain_queue.rs)) | A single-thread FIFO with the same batch API and no synchronisation. |
| [`queues::queue_utils`](src/queues/queue_utils.rs) | Sizing helpers: `MAX_SIZE`, `round_chunk_size`, `chunk_mask`, `unsigned_multiply_high`. |
| `queues` internals: [`core`](src/queues/core.rs), [`chunk`](src/queues/chunk.rs) | The chunked ring buffer behind every queue, its slots, and the pool that recycles retired chunks. Private. |
| [`sync`](src/sync/mod.rs) | `ClaimCell<T>`: plain state one thread at a time claims with a compare-and-set that fails instead of waiting (Java's `draining` flag), released by a drop or `release_seq_cst`; it has a loom model too. `LifecycleMutex<T>` and `LifecycleRwLock<T>`: the locks for start, stop and rebalance state. `HotScope`: the debug check that aborts when one is taken inside code that runs once per unit of work. |
| [`atomics`](src/atomics/mod.rs) | `CachePadded<T>`; `AtomicDouble`; `PaddedAtomicLong`, `PaddedAtomicDouble`; `PaddedAtomicLongArray`, `PaddedAtomicDoubleArray` (each element on its own cache line); `PaddedLongAdder`, `PaddedDoubleAdder` (striped counters). |

## Key concepts

### Role handles

Upstream lets any thread call any queue method and documents who may call what. Here a queue hands
out **role handles** instead, so the whole public API is safe:

- A **`Single`** role has at most one live handle at a time, and its methods take `&mut self`.
  Asking for a second handle while the first is alive panics; dropping the handle frees the role.
- A **`Multi`** role's handle is `Clone` and may be used from many threads at once.

So `MpscQueue<T>` gives a cloneable `Producer<T, Multi>` and one `Consumer<T, Single>`.

### Chunked queues

Elements live in power-of-two ring **chunks**. An unbounded queue (`Queue::new(chunk_size)`) links
a fresh chunk when its ring is full, and the consumer follows the link; `with_pool` keeps retired
chunks for reuse. A bounded queue (`Queue::bounded(capacity)`) holds exactly `capacity` elements,
and `offer` hands the element back when it is full. Every slot is published with a release store
and read with an acquire load, so a consumer that sees an element sees everything its producer
wrote before publishing it.

A consumer can `poll` one element, `peek` at it, `drain` up to a limit into a closure, `drain_while`
up to the first element a `stop` predicate matches (leaving it queued), or `drain_to` another
queue's producer or a `Vec`. A `Multi` consumer takes a consumer lock for each call: `poll` returns
`None` and `drain` stops early if another consumer holds it. `with_max_consume_batch` caps how many
elements one consumer takes per lock hold. Here `drain*` means taking items out of a container.

### Partitioned queues

A **partitioned queue** is several independent queues behind one handle pair. Each partition has
its own allocation and padded state, so partitions never share a cache line. Producers pick a
partition (`offer_to(partition)`, `offer_seeded(seed)`: the same seed always picks the same
partition, or `offer` for a random one); consumers visit the partitions in order. There is no
ordering between partitions. A partitioned queue with one partition is FIFO.

```rust
use euhedral_data_structures::queues::{MpscQueue, PartitionedMpscQueue};

// Many producers, one consumer.
let queue = MpscQueue::<u32>::new(64);
let producer = queue.producer();
let mut consumer = queue.consumer();
producer.clone().offer(1).unwrap();
producer.offer(2).unwrap();
let mut taken = Vec::new();
assert_eq!(consumer.drain_all(|item| taken.push(item)), 2);
assert_eq!(taken, [1, 2]);

// Four partitions; the same seed always lands in the same partition, in order.
let partitioned = PartitionedMpscQueue::<u32>::with_partitions(4, 64);
let producer = partitioned.producer();
let mut consumer = partitioned.consumer();
for item in 0..3 {
    producer.offer_seeded(7, item).unwrap();
}
let mut taken = Vec::new();
consumer.drain_all(|item| taken.push(item));
assert_eq!(taken, [0, 1, 2]);
```

### Plain collections

[`collections`](src/collections/README.md) provides single-owner (`&mut self`) structures that avoid
steady-state heap allocations once warmed up or preallocated:

- **`IndexedHeap<K>`**: tombstone-free binary min-heap keyed by dense `usize` slot indices (`O(1)`
  `peek`/`contains`/`get`, `O(log n)` `push`/`pop`/`remove`/`update`/`set`, `O(len)` `clear`). Wrap
  keys in `std::cmp::Reverse` for a max-heap.
- **`Slab<T>`** and **`ListHead` / `ListLink`**: a dense slot table with an intrusive free list
  inside vacant slots, paired with index-based intrusive doubly-linked lists that operate over a
  `Slab<T>`, `Vec<T>`, or slice (`SlotStore`). Multiple lists can share one backing store.
- **`IndexPool`**: a preallocated fixed-capacity free-index stack over `0..capacity` guarded by a
  compact occupancy bitset so duplicate or out-of-bounds releases are refused in `O(1)`.
- **`U32SlotMap`**: a fixed power-of-two capacity open-addressing `u32 -> usize` hash map sized to
  `(2 * max_entries).next_power_of_two()`, hashing keys with `euhedral_hashing::hasher_api::mix32`
  (32-bit `XXH32` avalanche), bitmask indexing, and tombstone-free backward-shift deletion.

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
let first = slab.insert(Item { label: "first", link: ListLink::new() });
let second = slab.insert(Item { label: "second", link: ListLink::new() });

let mut order = ListHead::new();
assert!(order.push_back(&mut slab, first, |item| &mut item.link));
assert!(order.push_back(&mut slab, second, |item| &mut item.link));
assert!(order.move_to_back(&mut slab, first, |item| &mut item.link));
assert_eq!(order.pop_front(&mut slab, |item| &mut item.link), Some(second));
assert_eq!(slab[first].label, "first");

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

[`pool`](src/pool/README.md) provides `#![forbid(unsafe_code)]` bounded lock-free object pools over
the crate's queues so boxed state (`Box<T>`) can be recycled across threads without keeping the pool
alive or sacrificing `Sync` when `T: Send + Sync`:

- **`SinglePool<T>`**: single-owner (`&mut self`) checkout backed by a preallocated local `Vec<T>`
  batch buffer (`capacity.min(MAX_BATCH)`) in front of a bounded `MpscQueue<T>` return queue.
- **`SharedPool<T>`**: concurrent (`&self`) checkout and return backed by a bounded `MpmcQueue<T>`,
  `take` polls once and returns `None` at once when the pool is empty or the consumer is contended.
- **`PoolRecycler<T>`** and **`Pooled<T>`**: weak return handles (`Weak<Producer<T, Multi>>`, with
  `try_recycle` returning `Err(item)` untouched when full or dropped and `recycle` dropping excess
  items) and an auto-recycling `Box<T>` guard (`Deref` / `DerefMut` / `Drop` / `into_box` /
  `recycle`) that runs `reset: fn(&mut T)` before returning the allocation and drops dirty
  allocations without pooling if `reset` panics.

```rust
use std::sync::Arc;
use euhedral_data_structures::pool::{SharedPool, SinglePool};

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
```

### Padded atomics

The padded atomics follow Java's access modes: `get`/`set` are sequentially consistent,
`*_acquire`/`*_release` map to the same orderings, and `*_opaque`/`*_plain` map to relaxed (Java's
plain access has no atomic-free counterpart on a shared `&self`). Integer arithmetic wraps like a
Java `long`. `AtomicDouble` stores an `f64` as its bits, so compare-and-set compares raw bits: `NaN`
matches itself and `0.0` does not match `-0.0`. The adders spread writers over padded slots and sum
them on read; a read is not a snapshot.

## Build and test

```sh
mise exec -- cargo test -p euhedral-data-structures
```

The integration tests in `tests/` cover each queue flavour (SPSC, MPSC, multi-consumer,
partitioned, transfers between queues), a model check of the queue against `VecDeque`, and the
padded types' layouts. The threaded tests run under deadlines, so a livelock fails instead of
hanging. No features or special hardware are needed. The example above is compiled and run as a
doctest.
