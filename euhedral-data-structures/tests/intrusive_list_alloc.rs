//! The list's steady-state operations allocate nothing after construction.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

use euhedral_data_structures::collections::{ListHead, ListLink};

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

fn record_allocation() {
    // Const, drop-free TLS avoids allocating on access. Ignore unavailable TLS during teardown.
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the thread-local counter cannot unwind.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record_allocation();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        record_allocation();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

#[test]
fn list_operations_reuse_their_constructed_identities_without_allocating() {
    let probe = ALLOCATIONS.with(Cell::get);
    drop(black_box(Box::new(7u64)));
    assert!(ALLOCATIONS.with(Cell::get) > probe);

    let mut nodes = [ListLink::new(), ListLink::new(), ListLink::new()];
    let before_construction = ALLOCATIONS.with(Cell::get);
    let mut original = black_box(ListHead::new());
    let mut receiver = black_box(ListHead::new());
    let mut other = black_box(ListHead::new());

    let before = ALLOCATIONS.with(Cell::get);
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
    assert_eq!(ALLOCATIONS.with(Cell::get), before);
}
