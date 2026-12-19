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
| [`sync`](src/sync/mod.rs) | `ClaimCell<T>`: plain state one thread at a time claims; a claim fails instead of waiting. `CompletionHook`: a callback that runs once, when something finishes, on the thread that finishes it; a second registration is refused and handed back. `Mailbox<T>`: single-slot, latest-wins lock-free hand-off cell (`Send + Sync` when `T: Send`). `Owned<T>`: plain state handed from owner to owner, every access `unsafe`. `TakeAllStack<N>`: a lock-free intrusive stack any thread pushes to, sealed and taken whole by one thread. `LifecycleMutex<T>` and `LifecycleRwLock<T>`: the locks for start, stop and rebalance state. `Waiters`: a thread-safe cold-path waiter list for start, stop and rebalance waits. `HotScope`: a debug check that aborts when a lifecycle lock is taken inside per-item code, with `HotScope::count_lifecycle_locks` in debug builds. |
| [`atomics`](src/atomics/mod.rs) | `CachePadded<T>`; `ClosableCount`: a thread-safe count of entries that can be closed, and `Leaving`, a one-thread guard that leaves it for what it holds; `AtomicDouble`; `PaddedAtomicLong`, `PaddedAtomicDouble`; `PaddedAtomicLongArray`, `PaddedAtomicDoubleArray`; `PaddedLongAdder`, `PaddedDoubleAdder`. |

## Key concepts

### Role handles

A queue hands out **role handles**, so the whole public API is safe:

- A **`Single`** role has at most one live handle at a time, and its methods take `&mut self`.
  Asking for a second handle while the first is alive panics; dropping the handle frees the role.
- A **`Multi`** role's handle is `Clone` and may be used from many threads at once.

So `MpscQueue<T>` gives a cloneable `Producer<T, Multi>` and one `Consumer<T, Single>`.

### Chunked queues

An unbounded queue (`Queue::new(chunk_size)`) grows as needed; `with_pool` reuses retired chunks. A bounded queue (`Queue::bounded(capacity)`) holds exactly `capacity` elements, and `offer` hands the element back when it is full. A consumer that sees an element sees everything its producer wrote before offering it.

A consumer can `poll` one element, `peek` at it, `drain` up to a limit into a closure, `drain_while`
up to the first element a `stop` predicate matches (leaving it queued), or `drain_to` another
queue's producer or a `Vec`. With a `Multi` consumer, `poll` returns `None` and `drain` stops early if another consumer is in the queue. `with_max_consume_batch` caps how many elements one consumer takes at a time.

### Partitioned queues

A **partitioned queue** is several independent queues behind one handle pair. Producers pick a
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

[`pool`](src/pool/README.md) provides bounded pools; all are thread safe (`SinglePool<T>` and `SharedPool<T>` for `T: Send`; `FreeIndexStack` and `SizeClassPool` unconditionally).

- **`SinglePool<T>`**: checkout by one owner (`&mut self`); any thread may return items.
- **`SharedPool<T>`**: checkout and return from any thread; `take` polls once and returns `None`
  on a miss.
- **`PoolRecycler<T>`** and **`Pooled<T>`**: a weak return handle, and a `Box<T>` guard that runs
  `reset: fn(&mut T)` and returns the box on drop.
- **`FreeIndexStack`**: fixed-capacity lock-free LIFO stack of dense `u32` indices in
  `0..capacity`; duplicate and out-of-bounds pushes return `false`.
- **`SizeClassPool<const CLASSES: usize>`**: lock-free per-class LIFO pool of `u64` values with
  lazy storage growth up to a configured entry cap and whole-class `drain_class`.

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

The padded atomics follow Java's access modes: `get`/`set` are sequentially consistent, `*_acquire`/`*_release` match, and `*_opaque`/`*_plain` are relaxed. Integer arithmetic wraps. `AtomicDouble` compares raw bits, so `NaN` matches itself and `0.0` does not match `-0.0`. An adder's read is not a snapshot.

## Proofs

The closable count (`ClosableCount` and `Leaving`) is checked with [Verus](https://github.com/verus-lang/verus) on the orderings the code uses, not on sequentially consistent atomics. The public methods are verified too.

The properties below do not depend on the strength of the orderings: they verify with every ordering relaxed, because the count carries no data. The orderings matter to callers that hang data on the count, which is outside the proof. The layer does tell the orderings apart (its probes accept an acquire load that reads a message view and reject a relaxed one), so a proof that needed them would fail without them.

Proven, for every thread interleaving:
- Once closed it stays closed. A caller that holds proof of the close reads `true` from `is_closed` and `false` from `enter`.
- An `enter` that returns `false` still counts until its `leave`; `enter` returns `true` exactly when the count it joined was open.
- `count` returns the number of entries the count held at one point in its history, which is below 2^63, so it is never negative and does not include entries that had left by that point.
- `close_if_empty` returns `true` exactly when this call closed the count, which it does only from open and empty; a `false` means this call closed nothing. It never closes while the caller holds an entry or a proof of the close.
- `leave` takes off exactly the entries its caller can show it entered, so leaving more than entered is impossible for verified callers. Where Verus builds the crate, the methods that take and return these proofs (`ClosableCount::leave_proved`, `Leaving::add_proved` and the rest named `*_proved`) are public, with the `CountMachine` whose tokens they carry, so verified code in other crates gets this too; the plain build does not have them.

Trusted, not proven:
- The caller's rules: it leaves at most what it entered (debug builds check it), adds to a guard only entries it entered, once each, and fewer than 2^63 entries are in at once. The plain public methods, which have no caller proof to take these from, give the proof what it asks of a caller by assumption.
- `CachePadded` hands back the value it wraps, and a dropped guard runs `drop` once.
- The specifications of the atomics, listed in `euhedral-weak-memory/tests/verus-trusted.toml` and checked by `cargo test -p euhedral-hashing --test verus_trust`. They follow the RC11 memory model, which forbids load buffering; rustc and LLVM do not promise that on AArch64, so a proof that relied on it would not be covered, and the scan counts every `Ordering::Relaxed` in the verified files.

Kept as tests, not proven:
- `count` includes every entry still in (`tests/closable_count.rs`: `entries_count_in_and_out`, and `close_keeps_the_entries_and_leaving_them_stays_closed`, which are single-threaded). A concurrent read of the count can be older than what the caller has seen, and the proof does not rule that out. Callers that drain with `is_closed() && count() == 0` rest on this part.
- A guard leaves exactly the entries it holds, once, also when its holder unwinds, and none after `keep` (`a_guard_leaves_what_it_holds_once_when_dropped`, `a_guard_leaves_when_it_unwinds`, `a_guard_leaves_early_once_and_a_kept_guard_leaves_nothing`). The proof checks only that what a guard hands back for its entries is what it returns; it does not tie that to the entries added.

To check the proofs, install the Verus release named in `scripts/ci/verus-version` and run:

```sh
cargo verus verify --locked -p euhedral-weak-memory -p euhedral-data-structures --features verus
python3 scripts/verus/probes.py
```

Every user of this crate now depends on `vstd` at the pinned version; a plain build needs no unstable feature.

## Build and test

```sh
mise exec -- cargo test -p euhedral-data-structures
```

No features or special hardware are needed. The examples above run as doctests.
