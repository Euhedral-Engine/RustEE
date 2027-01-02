//! Counts allocations on the calling test thread.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static TRACKED_LAYOUT: Cell<Option<(Layout, isize)>> = const { Cell::new(None) };
}

/// Allocations the calling thread has made so far.
pub fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

/// Net live allocations of this layout during the operation.
#[allow(dead_code, reason = "only cleanup tests track allocation balance")]
pub fn allocation_balance(layout: Layout, operation: impl FnOnce()) -> isize {
    assert!(TRACKED_LAYOUT.replace(Some((layout, 0))).is_none());
    operation();
    TRACKED_LAYOUT.take().unwrap().1
}

fn count_layout(size: usize, align: usize, change: isize) {
    let _ = TRACKED_LAYOUT.try_with(|tracked| {
        if let Some((layout, balance)) = tracked.get()
            && size == layout.size()
            && align == layout.align()
        {
            tracked.set(Some((layout, balance.wrapping_add(change))));
        }
    });
}

fn count_allocation() {
    // Absent while the thread is being torn down; nothing is measured then.
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
}

struct Counting;

// SAFETY: every call forwards unchanged to the system allocator; the counter is thread-local and
// const-initialized. Fallible TLS access and wrapping arithmetic keep counting from unwinding.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        // SAFETY: the caller's contract, forwarded.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            count_layout(layout.size(), layout.align(), 1);
        }
        pointer
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        count_layout(layout.size(), layout.align(), -1);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count_allocation();
        // SAFETY: the caller's contract, forwarded.
        let pointer = unsafe { System.realloc(ptr, layout, new_size) };
        if !pointer.is_null() {
            count_layout(layout.size(), layout.align(), -1);
            count_layout(new_size, layout.align(), 1);
        }
        pointer
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;
