//! The list's steady-state operations allocate nothing after construction.
use std::hint::black_box;

use euhedral_data_structures::collections::{ListHead, ListLink};

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::allocations;

#[test]
fn list_operations_reuse_their_constructed_identities_without_allocating() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe);

    let mut nodes = [ListLink::new(), ListLink::new(), ListLink::new()];
    let before_construction = allocations();
    let mut original = black_box(ListHead::new());
    let mut receiver = black_box(ListHead::new());
    let mut other = black_box(ListHead::new());

    let before = allocations();
    assert_eq!(before - before_construction, 3);
    assert!(original.push_back(&mut nodes[..], 0, |link| link));
    assert!(original.push_front(&mut nodes[..], 1, |link| link));
    assert!(original.move_to_front(&mut nodes[..], 0, |link| link));
    assert!(original.move_to_back(&mut nodes[..], 0, |link| link));

    assert!(receiver.append(&mut original, &mut nodes[..], |link| link));
    assert!(original.is_empty());
    assert_eq!(receiver.front(), Some(1));
    assert!(other.push_back(&mut nodes[..], 2, |link| link));
    assert!(receiver.append(&mut other, &mut nodes[..], |link| link));
    assert!(other.is_empty());
    assert_eq!(receiver.back(), Some(2));
    assert!(receiver.unlink(&mut nodes[..], 0, |link| link));
    assert!(receiver.clear(&mut nodes[..], |link| link));
    assert!(receiver.is_empty());

    assert!(receiver.push_back(&mut nodes[..], 0, |link| link));
    assert!(original.push_back(&mut nodes[..], 1, |link| link));
    assert!(other.push_back(&mut nodes[..], 2, |link| link));
    assert_eq!(allocations(), before);
}
