//! A sequencer of pooled entries allocates nothing after warm-up. This binary counts allocations only on threads that
//! opt in via `CountGuard`, ignoring `libtest`'s harness thread and any unrelated threads; it still holds one test and
//! runs alone.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_graph::{Entry, Progress, Sequencer};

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

/// The caller's own entry: made once, offered again and again.
struct Pooled {
    progress: Progress,
}

impl Entry for Pooled {
    fn ready(&self) -> bool {
        self.progress.ready()
    }
}

const DEPTH: usize = 8;
const ROUNDS: usize = 20_000;

#[test]
fn a_sequencer_of_pooled_entries_allocates_nothing_after_warm_up() {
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
    let sequencer = Sequencer::new(move |_: &Arc<Pooled>| {
        counted.fetch_add(1, Ordering::Relaxed);
    });
    // The pool: entries the caller made once. A round offers them all, completes them newest first (the head is the
    // last to finish), and takes them back.
    let pool: Vec<Arc<Pooled>> = (0..DEPTH)
        .map(|_| {
            Arc::new(Pooled {
                progress: Progress::new(),
            })
        })
        .collect();
    let round = |pool: &[Arc<Pooled>]| {
        for entry in pool {
            sequencer.offer(entry.clone());
        }
        for entry in pool.iter().rev() {
            entry.progress.finish();
            sequencer.drain();
        }
        assert!(sequencer.is_empty());
        for entry in pool {
            entry.progress.reset();
        }
    };

    // Warm-up: the order's chunks are made and pooled.
    for _ in 0..1_000 {
        round(&pool);
    }
    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..ROUNDS {
        round(&pool);
    }
    let allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
    assert_eq!(
        concluded.load(Ordering::Relaxed),
        (1_000 + ROUNDS) * DEPTH,
        "every entry concluded once per round"
    );
    assert_eq!(
        allocations, 0,
        "offers, completions and drains allocate nothing after warm-up"
    );
}
