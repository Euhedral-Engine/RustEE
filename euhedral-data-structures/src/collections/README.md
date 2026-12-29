# collections

Plain, single-owner data structures. They are not safe to share across threads.

## Types

| Type | What it provides |
|---|---|
| [`IndexedHeap`](indexed_heap.rs) | Binary min-heap keyed by reserved `usize` slot indices. Wrap keys in `std::cmp::Reverse` for max-heap ordering. |
| [`Slab`](slab.rs) | Slot table with stable `usize` indices. Insertions use reserved storage and return input when it is full. |
| [`ListHead`, `ListLink`, `SlotStore`](intrusive_list.rs) | Doubly-linked lists indexing into a `Slab`, `Vec` or slice. Several lists can share one store, and a node can hold several `ListLink`s. |
| [`IndexPool`](index_pool.rs) | Fixed-capacity stack of free indices over `0..capacity`; refuses a duplicate or out-of-range release. |
| [`U32SlotMap`](u32_slot_map.rs) | Fixed-capacity `u32 -> usize` hash map; an insert into a full map is refused. |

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
assert_eq!(priorities.set(0, Reverse(5u32)), Ok(None));
assert_eq!(priorities.set(1, Reverse(9u32)), Ok(None));
assert_eq!(priorities.pop(), Some((1, Reverse(9u32))));

// Slab + intrusive doubly-linked list (e.g. LRU order over slab slots).
struct Entry {
    name: &'static str,
    link: ListLink,
}

let mut slab = Slab::with_capacity(4);
let a = slab.insert(Entry { name: "a", link: ListLink::new() }).ok().expect("reserved slot");
let b = slab.insert(Entry { name: "b", link: ListLink::new() }).ok().expect("reserved slot");
let mut lru = ListHead::new();
assert!(lru.push_back(&mut slab, a, |e| &mut e.link));
assert!(lru.push_back(&mut slab, b, |e| &mut e.link));
assert!(lru.move_to_back(&mut slab, a, |e| &mut e.link));
assert_eq!(lru.pop_front(&mut slab, |e| &mut e.link), Some(b));
assert_eq!(slab.get(a).map(|entry| entry.name), Some("a"));

// Preallocated fixed-capacity free-index pool.
let mut pool = IndexPool::new(2);
let s0 = pool.acquire().unwrap();
let s1 = pool.acquire().unwrap();
assert_eq!(pool.acquire(), None);
assert!(pool.release(s0));
assert!(!pool.release(s0)); // double-release refused
assert_eq!(pool.acquire(), Some(s0));
assert!(pool.release(s1));

// Fixed-capacity u32 -> usize map.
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
