//! An ordered sequencer registers and concludes tickets without allocating after warm-up. This binary counts allocations only on threads that
//! opt in via `CountGuard`, ignoring `libtest`'s harness thread and any unrelated threads; it still holds one test and
//! runs alone.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_graph::Sequencer;

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static COUNT_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
}

/// Enables allocation counting on the current thread until dropped.
struct CountGuard {
    previous: bool,
}

impl CountGuard {
    fn enable() -> Self {
        let previous = COUNT_THIS_THREAD.with(|flag| flag.replace(true));
        Self { previous }
    }
}

impl Drop for CountGuard {
    fn drop(&mut self) {
        let _ = COUNT_THIS_THREAD.try_with(|flag| flag.set(self.previous));
    }
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; `COUNT_THIS_THREAD` uses
// `const` static TLS and `try_with` so it never allocates or panics during thread teardown.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const DEPTH: usize = 8;
const ROUNDS: usize = 20_000;

#[test]
fn an_ordered_sequencer_registers_without_allocating_after_warm_up() {
    let _count = CountGuard::enable();
    // The counter sees allocations on a counted thread.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    let concluded = Arc::new(AtomicUsize::new(0));
    let counted = concluded.clone();
    let sequencer = Sequencer::ordered(move |_: u64| {
        counted.fetch_add(1, Ordering::Relaxed);
    });
    let mut slots = Vec::with_capacity(DEPTH);
    // A round registers DEPTH slots and completes them newest first (the head is the last to finish).
    let mut round = || {
        for _ in 0..DEPTH {
            slots.push(sequencer.register());
        }
        while let Some(slot) = slots.pop() {
            slot.complete(1);
        }
        assert!(sequencer.is_empty());
    };

    // Warm-up: the order's chunks are made and pooled, and so are the tickets.
    for _ in 0..1_000 {
        round();
    }
    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..ROUNDS {
        round();
    }
    let allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
    assert_eq!(
        concluded.load(Ordering::Relaxed),
        (1_000 + ROUNDS) * DEPTH,
        "every value concluded once per round"
    );
    assert_eq!(
        allocations, 0,
        "registering, completing and concluding allocate nothing after warm-up"
    );
}
