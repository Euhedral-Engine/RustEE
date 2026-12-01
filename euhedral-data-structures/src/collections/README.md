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
| [`U32SlotMap`](u32_slot_map.rs) | Fixed power-of-two capacity open-addressing `u32 -> usize` hash map hashed with `euhedral_hashing::hasher_api::mix32` (32-bit `XXH32` avalanche), bitmask indexing, and tombstone-free backward-shift deletion (`<= 50%` load factor, zero steady-state allocations). |

## Examples

```rust
use std::cmp::Reverse;
use euhedral_data_structures::collections::{
    IndexPool, IndexedHeap, ListHead, ListLink, Slab, SlotMapFull, U32SlotMap,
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

// Fixed power-of-two u32 -> usize open-addressing map with backward-shift deletion.
let mut by_id = U32SlotMap::with_max_entries(2).unwrap();
assert_eq!(by_id.table_capacity(), 4);
assert_eq!(by_id.insert(1, a), Ok(None));
assert_eq!(by_id.insert(3, b), Ok(None));
assert_eq!(by_id.insert(5, 99), Err(SlotMapFull)); // full refusal leaves map unchanged
assert_eq!(by_id.insert(3, a), Ok(Some(b))); // updating an existing key still succeeds
assert_eq!(by_id.get(3), Some(a));
assert_eq!(by_id.remove(1), Some(a));
assert_eq!(by_id.insert(5, b), Ok(None));
```
