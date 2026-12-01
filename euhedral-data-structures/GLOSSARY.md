# euhedral-data-structures glossary

The implementation-level terms of [`euhedral-data-structures`](README.md): how its types are laid out and
how the workspace polices locks. The types a user builds with (queues, `ClaimCell`, the lifecycle locks and
`HotScope`) are in the [top-level glossary](../GLOSSARY.md). Paths are relative to this crate. Entries run
from the lowest layer up: padding, queue storage, queues, collections, the lock policy.

## Padding

**padded atomics** ([`atomics`](src/atomics/mod.rs)): atomics, arrays and striped adders with each value
alone on a 128-byte block (`CachePadded`), so neighbours never share a cache line. The access modes follow
Java's: `get` and `set` are sequentially consistent, `*_acquire` and `*_release` map to the same orderings,
`*_opaque` and `*_plain` map to relaxed. Integer arithmetic wraps. `AtomicDouble` stores an `f64` as its
bits, so compare-and-set compares raw bits. The adders spread writers over padded slots and sum them on
read; a read is not a snapshot.

## Queues

**chunk** ([`queues::chunk`](src/queues/chunk.rs)): a power-of-two ring of slots that a queue keeps its
elements in. Each slot is published with a release store and read with an acquire load, so a consumer that
sees an element sees everything its producer wrote before publishing it. An unbounded queue links a fresh
chunk when its ring is full, and can pool retired chunks for reuse.

**bounded queue, unbounded queue** ([`Queue::bounded`, `Queue::new`](src/queues/queue.rs)): a bounded queue
holds exactly its capacity, and `offer` hands the element back when it is full. An unbounded queue links a
fresh chunk when its ring is full, so `offer` never refuses; `with_pool` keeps retired chunks for reuse.

**drain methods** ([`Consumer::drain`, `drain_while`, `drain_all`](src/queues/queue.rs)): take items out of
a container, up to a limit, up to the first item a `stop` predicate matches (leaving it queued), or all of
them. They are not the lattice's *drain* (stop accepting work and finish what is in flight).

**plain queue** ([`PlainQueue`](src/queues/plain_queue.rs)): a FIFO for one thread with the same batch API
as the concurrent queues and no synchronisation.

## Collections

**indexed heap** ([`IndexedHeap`](src/collections/indexed_heap.rs)): a tombstone-free binary min-heap
mapping dense `usize` slot indices to keys `K: Ord`, keeping its own slot-to-position table so
`remove`, `update`, and `set` run in `O(log n)` and `clear` runs in `O(len)` without external position
callbacks. Wrap keys in `std::cmp::Reverse` for max-heap ordering.

**slab** ([`Slab`](src/collections/slab.rs)): a dense slot table with stable `usize` indices and an
intrusive LIFO free list stored inside vacant slots, avoiding a separate free-list vector.

**intrusive list** ([`ListHead`, `ListLink`, `SlotStore`](src/collections/intrusive_list.rs)): an
index-based doubly-linked list operating over a `Slab`, `Vec`, or slice so multiple independent lists
can share one backing table with `O(1)` push, pop, unlink, and move-to-front/back, per-list ownership
tracking, and `append` (`O(1)` when either list is empty, `O(other.len())` when both are non-empty).

**index pool** ([`IndexPool`](src/collections/index_pool.rs)): a preallocated fixed-capacity
free-index stack over `0..capacity` with a 1-bit-per-slot occupancy bitset that refuses duplicate or
out-of-bounds releases in `O(1)`.

**u32 slot map** ([`U32SlotMap`](src/collections/u32_slot_map.rs)): a fixed power-of-two capacity
open-addressing `u32 -> usize` hash map sized to `(2 * max_entries).next_power_of_two()`, hashing
keys with `euhedral_hashing::hasher_api::mix32` (32-bit `XXH32` avalanche) and bitmask indexing,
with full `u32` x `usize` key/value support (no sentinels) and tombstone-free backward-shift
deletion so steady-state operations allocate nothing and probe chains do not degrade.

## Lock policy

**Workspace lock scanner** (`clippy.toml`, [`euhedral-core/tests/lock_scanner.rs`](../euhedral-core/tests/lock_scanner.rs)):
the hot path across the workspace takes no lock, waits on nothing, and does not park; locks for start, stop,
and rebalance use `LifecycleMutex` or `LifecycleRwLock`. `clippy.toml` disallows standard locks, blocking
calls, and channels across library sources, and `lock_scanner.rs` scans every workspace library source to
enforce that:
- every `#[allow(clippy::disallowed_types)]` or `#[allow(clippy::disallowed_methods)]` begins its reason
  with `LIFECYCLE(<id>)` (a finding row in the audit, for start, stop, or rebalance work that still uses a
  standard blocking primitive) or, for a call only, `JAVA-BACKOFF` (a back-off the upstream design has too),
  or is a test-only `cfg_attr`, or is a file-level allow on `EXEMPT_FILES` (the lifecycle locks themselves
  and the simulated device);
- no library source calls the `lock!` macro;
- no type alias names a disallowed lock, wait, or channel type.
