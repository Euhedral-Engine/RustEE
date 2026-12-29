//! Heap insertion and reuse of reserved storage.
#![cfg(not(loom))]

use std::hint::black_box;

use euhedral_data_structures::collections::IndexedHeap;

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::allocations;

#[test]
fn reserved_heaps_and_their_clones_insert_without_allocating() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe, "the counting allocator is live");

    let mut empty = IndexedHeap::new();
    empty.reserve_slots(8).unwrap();
    let empty_clone = empty.clone();
    let mut partial = empty.clone();
    assert_eq!(partial.push(6, 60), Ok(()));
    let partial_clone = partial.clone();

    for mut heap in [empty, empty_clone, partial, partial_clone] {
        assert_eq!(heap.slot_capacity(), 8);
        let before = allocations();
        for slot in 0..8 {
            let previous = heap.set(slot, 8 - slot).unwrap();
            assert!(previous.is_none() || slot == 6 && previous == Some(60));
        }
        assert_eq!(heap.push(8, 99), Err(99));
        assert_eq!(heap.pop(), Some((7, 1)));
        assert_eq!(heap.remove(6), Some(2));
        assert_eq!(heap.push(7, 10), Ok(()));
        assert_eq!(heap.update(7, 0), Ok(10));
        assert_eq!(heap.peek(), Some((7, &0)));
        assert_eq!(heap.iter().len(), 7);
        heap.clear();
        assert!(heap.is_empty());
        assert_eq!(heap.push(7, 11), Ok(()));
        assert_eq!(allocations(), before);
    }
}
