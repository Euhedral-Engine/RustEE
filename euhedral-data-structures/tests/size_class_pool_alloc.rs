//! Verifies zero upfront heap allocations for `SizeClassPool::new()` / `with_max_entries` until
//! the first valid `push()`, and zero steady-state allocations for recycled `SizeClassPool` and
//! `FreeIndexStack` operations. This binary installs a process-wide counting allocator, so it holds
//! one test and runs alone.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_data_structures::pool::{FreeIndexStack, SizeClassPool};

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
fn size_class_pool_lazy_init_and_steady_state_zero_alloc() {
    // Prove the counting allocator observes heap allocations.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    // 1. Construction and read/refused ops on untouched SizeClassPool do zero heap allocations.
    let before_new = ALLOCATIONS.load(Ordering::Relaxed);
    let default_pool = SizeClassPool::<16>::new();
    let bounded_pool = SizeClassPool::<8>::with_max_entries(256).unwrap();
    assert_eq!(default_pool.pop(0), None);
    assert_eq!(default_pool.pop(15), None);
    assert_eq!(default_pool.pop(16), None);
    default_pool.drain_class(0, |_| panic!("empty pool should not drain"));
    assert_eq!(default_pool.push(16, 42), Err(42));
    assert_eq!(bounded_pool.pop(7), None);
    assert_eq!(bounded_pool.push(8, 99), Err(99));
    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_new,
        0,
        "SizeClassPool::new(), with_max_entries(), and untouched ops must perform zero heap allocations"
    );

    // 2. First valid push lazily allocates the chunk directory and chunk 0.
    let before_first_push = ALLOCATIONS.load(Ordering::Relaxed);
    assert_eq!(bounded_pool.push(3, 100), Ok(()));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > before_first_push,
        "first valid push should initialize lazy chunk storage"
    );
    assert_eq!(bounded_pool.pop(3), Some(100));

    // 3. Steady-state push/pop/drain_class reuse within chunk 0 (<= 64 live entries) does zero
    // additional heap allocations across all 8 classes.
    let before_steady = ALLOCATIONS.load(Ordering::Relaxed);
    for round in 0..2_000u64 {
        for i in 0..64u64 {
            let class = (i as usize) & 7;
            assert_eq!(bounded_pool.push(class, round * 64 + i), Ok(()));
        }
        if round & 1 == 0 {
            for class in 0..8 {
                let mut count = 0usize;
                bounded_pool.drain_class(class, |val| {
                    black_box(val);
                    count += 1;
                });
                assert_eq!(count, 8);
            }
        } else {
            for class in 0..8 {
                for _ in 0..8 {
                    black_box(bounded_pool.pop(class).unwrap());
                }
            }
        }
    }
    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_steady,
        0,
        "steady-state SizeClassPool reuse within allocated chunks must not allocate"
    );

    // 4. Crossing into chunk 1 (65th live entry) allocates once, then stays allocation-free.
    for i in 0..65u64 {
        assert_eq!(bounded_pool.push(0, i), Ok(()));
    }
    let before_chunk1_steady = ALLOCATIONS.load(Ordering::Relaxed);
    let mut drained = 0usize;
    bounded_pool.drain_class(0, |_| drained += 1);
    assert_eq!(drained, 65);
    for _ in 0..256 {
        for i in 0..65u64 {
            assert_eq!(bounded_pool.push(1, i), Ok(()));
        }
        for _ in 0..65 {
            black_box(bounded_pool.pop(1).unwrap());
        }
    }
    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_chunk1_steady,
        0,
        "steady-state SizeClassPool reuse across chunks 0..=1 must not allocate"
    );

    // 5. FreeIndexStack performs zero heap allocations after construction.
    let stack = FreeIndexStack::new_full(256).unwrap();
    let before_stack = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..1_000 {
        assert!(!stack.push(0));
        assert!(!stack.push(256));
        for expected in 0..256u32 {
            assert_eq!(stack.pop(), Some(expected));
        }
        assert_eq!(stack.pop(), None);
        for idx in (0..256u32).rev() {
            assert!(stack.push(idx));
        }
    }
    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_stack,
        0,
        "steady-state FreeIndexStack pop/push must not allocate"
    );
}
