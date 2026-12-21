//! The list's steady-state operations allocate nothing after construction.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_data_structures::collections::{ListHead, ListLink};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the counter is an atomic.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

#[test]
fn list_operations_reuse_their_constructed_identities_without_allocating() {
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(black_box(Box::new(7u64)));
    assert!(ALLOCATIONS.load(Ordering::Relaxed) > probe);

    let mut nodes = [ListLink::new(), ListLink::new(), ListLink::new()];
    let before_construction = ALLOCATIONS.load(Ordering::Relaxed);
    let mut original = black_box(ListHead::new());
    let mut receiver = black_box(ListHead::new());
    let mut other = black_box(ListHead::new());

    let before = ALLOCATIONS.load(Ordering::Relaxed);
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
    assert_eq!(ALLOCATIONS.load(Ordering::Relaxed), before);
}
