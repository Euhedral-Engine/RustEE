//! Reserved slab storage is reused by inserts, removals, and clones.
#![cfg(not(loom))]

use std::hint::black_box;

use euhedral_data_structures::collections::Slab;

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::allocations;

#[test]
fn reserved_slab_slots_and_cloned_slots_are_reused_without_allocating() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe);

    let mut single = Slab::new();
    assert!(single.reserve(1).is_ok());
    let before = allocations();
    assert_eq!(single.insert(1), Ok(0));
    assert_eq!(single.insert(2), Err(2));
    assert_eq!(single.remove(0), Some(1));
    assert_eq!(single.insert(3), Ok(0));
    assert_eq!(allocations(), before);

    let mut partial = Slab::with_capacity(4);
    assert_eq!(partial.insert(4), Ok(0));
    assert_eq!(partial.insert(5), Ok(1));
    assert_eq!(partial.remove(0), Some(4));
    let clone = partial.clone();

    for mut slab in [partial, clone] {
        let before = allocations();
        assert_eq!(slab.get(1), Some(&5));
        assert_eq!(slab.insert(6), Ok(0));
        assert_eq!(slab.insert(7), Ok(2));
        assert_eq!(slab.insert(8), Ok(3));
        assert_eq!(slab.insert(9), Err(9));
        assert_eq!(allocations(), before);
    }
}
