# collections

Plain, single-owner data structures for `O(1)` and `O(log n)` hot paths with zero heap allocations
in steady state once capacity is established.

## Types

| Type | What it provides |
|---|---|
| [`IndexedHeap`](indexed_heap.rs) | Tombstone-free binary min-heap keyed by dense `usize` slot indices (`O(1)` `peek`/`contains`/`get`, `O(log n)` `push`/`pop`/`remove`/`update`/`set`, `O(len)` `clear`). Wrap keys in `std::cmp::Reverse` for max-heap ordering. |
| [`Slab`](slab.rs) | Dense slot table with stable `usize` indices and an intrusive free list stored inside vacant slots (no separate free-list allocation). |
| [`ListHead`, `ListLink`, `SlotStore`](intrusive_list.rs) | Intrusive doubly-linked lists indexing into a `Slab`, `Vec`, or slice; multiple lists can share one backing store, and nodes can embed multiple `ListLink`s. |
| [`IndexPool`](index_pool.rs) | Fixed-capacity free-index stack over `0..capacity` with a compact bitset refusing duplicate or out-of-bounds releases in `O(1)`. |

## Examples

```rust
use std::cmp::Reverse;
use euhedral_data_structures::collections::{
    IndexPool, IndexedHeap, ListHead, ListLink, Slab,
};

// Indexed min-heap and max-heap (via Reverse) keyed by dense slot indices.
let mut deadlines = IndexedHeap::with_capacity(8);
assert_eq!(deadlines.push(0, 50u64), Ok(()));
assert_eq!(deadlines.push(1, 20u64), Ok(()));
assert_eq!(deadlines.update(0, 10u64), Ok(50u64));
assert_eq!(deadlines.pop(), Some((0, 10u64)));
assert_eq!(deadlines.remove(1), Some(20u64));

let mut priorities = IndexedHeap::with_capacity(8);
assert_eq!(priorities.set(0, Reverse(5u32)), None);
assert_eq!(priorities.set(1, Reverse(9u32)), None);
assert_eq!(priorities.pop(), Some((1, Reverse(9u32))));

// Slab + intrusive doubly-linked list (e.g. LRU order over slab slots).
struct Entry {
    name: &'static str,
    link: ListLink,
}

let mut slab = Slab::with_capacity(4);
let a = slab.insert(Entry { name: "a", link: ListLink::new() });
let b = slab.insert(Entry { name: "b", link: ListLink::new() });
let mut lru = ListHead::new();
assert!(lru.push_back(&mut slab, a, |e| &mut e.link));
assert!(lru.push_back(&mut slab, b, |e| &mut e.link));
assert!(lru.move_to_back(&mut slab, a, |e| &mut e.link));
assert_eq!(lru.pop_front(&mut slab, |e| &mut e.link), Some(b));
assert_eq!(slab[a].name, "a");

// Preallocated fixed-capacity free-index pool.
let mut pool = IndexPool::new(2);
let s0 = pool.acquire().unwrap();
let s1 = pool.acquire().unwrap();
assert_eq!(pool.acquire(), None);
assert!(pool.release(s0));
assert!(!pool.release(s0)); // double-release refused
assert_eq!(pool.acquire(), Some(s0));
assert!(pool.release(s1));
```
