//! The queue allocates on chunk growth and reuses slots in its current ring.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

use euhedral_data_structures::queues::PlainQueue;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static REALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static DEALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator. The counters are thread-local.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|counter| counter.set(counter.get().wrapping_add(1)));
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let _ = DEALLOCATIONS.try_with(|counter| counter.set(counter.get().wrapping_add(1)));
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = REALLOCATIONS.try_with(|counter| counter.set(counter.get().wrapping_add(1)));
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

#[test]
fn queue_slots_are_reused_and_growth_links_a_chunk_only_when_full() {
    let probe = ALLOCATIONS.with(Cell::get);
    drop(black_box(Box::new(7u64)));
    assert!(ALLOCATIONS.with(Cell::get) > probe);

    let mut queue = PlainQueue::new(4);
    let mut input = Vec::with_capacity(5);
    let mut output = Vec::with_capacity(6);
    let before = ALLOCATIONS.with(Cell::get);
    let reallocated = REALLOCATIONS.with(Cell::get);
    assert_eq!(queue.offer(0), Ok(()));
    assert_eq!(queue.offer(1), Ok(()));
    assert_eq!(queue.poll(), Some(0));
    assert_eq!(queue.offer(2), Ok(()));
    assert_eq!(queue.offer(3), Ok(()));
    assert_eq!(ALLOCATIONS.with(Cell::get), before);

    assert_eq!(queue.offer(4), Ok(()));
    let after_growth = ALLOCATIONS.with(Cell::get);
    let before_retiring = DEALLOCATIONS.with(Cell::get);
    assert!(after_growth > before);
    assert_eq!(queue.offer(5), Ok(()));
    assert_eq!(queue.offer(6), Ok(()));
    assert_eq!(queue.drain_all(|value| output.push(value)), 6);
    assert_eq!(output, [1, 2, 3, 4, 5, 6]);
    assert_eq!(ALLOCATIONS.with(Cell::get), after_growth);
    assert!(DEALLOCATIONS.with(Cell::get) > before_retiring);

    for _ in 0..3 {
        input.extend(0..3);
        output.clear();
        assert_eq!(queue.fill(&mut input), 3);
        assert!(input.is_empty());
        assert_eq!(queue.drain_all(|value| output.push(value)), 3);
        assert_eq!(output, [0, 1, 2]);
        assert!(queue.is_empty());
    }
    assert_eq!(ALLOCATIONS.with(Cell::get), after_growth);

    let mut bounded = PlainQueue::bounded(3);
    let before_refusal = ALLOCATIONS.with(Cell::get);
    input.extend(0..5);
    assert_eq!(bounded.fill(&mut input), 3);
    assert_eq!(input, [3, 4]);
    assert_eq!(bounded.offer(8), Err(8));
    output.clear();
    assert_eq!(bounded.drain_all(|item| output.push(item)), 3);
    assert_eq!(output, [0, 1, 2]);
    assert_eq!(ALLOCATIONS.with(Cell::get), before_refusal);
    assert_eq!(REALLOCATIONS.with(Cell::get), reallocated);
}
