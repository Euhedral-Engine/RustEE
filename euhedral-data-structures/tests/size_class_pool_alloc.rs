//! Verifies zero upfront heap allocations for `SizeClassPool::new()` / `with_max_entries` until
//! the first valid `push()`, and zero steady-state allocations for recycled `SizeClassPool` and
//! `FreeIndexStack` operations.
//!
//! This integration binary installs a counting `#[global_allocator]` that counts per thread, so
//! only the allocations made by the measuring thread are counted, not those of other test threads.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::{black_box, spin_loop};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{FreeIndexStack, SizeClassPool};

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

/// Allocations the calling thread has made so far.
fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

fn count_allocation() {
    // Absent while the thread is being torn down; nothing is measured then.
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
}

struct Counting;

// SAFETY: every call forwards unchanged to the system allocator; the counter is thread-local and
// const-initialized, so counting does not allocate.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count_allocation();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn size_class_pool_lazy_init_and_steady_state_zero_alloc() {
    // Prove the counting allocator observes heap allocations.
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe, "the counting allocator is live");

    // 1. Construction and read/refused ops on untouched SizeClassPool do zero heap allocations.
    let before_new = allocations();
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
        allocations() - before_new,
        0,
        "SizeClassPool::new(), with_max_entries(), and untouched ops must perform zero heap allocations"
    );

    // 2. First valid push lazily allocates the chunk directory and chunk 0.
    let before_first_push = allocations();
    assert_eq!(bounded_pool.push(3, 100), Ok(()));
    assert!(
        allocations() > before_first_push,
        "first valid push should initialize lazy chunk storage"
    );
    assert_eq!(bounded_pool.pop(3), Some(100));

    // 3. Steady-state push/pop/drain_class reuse within chunk 0 (<= 64 live entries) does zero
    // additional heap allocations across all 8 classes.
    let before_steady = allocations();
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
        allocations() - before_steady,
        0,
        "steady-state SizeClassPool reuse within allocated chunks must not allocate"
    );

    // 4. Crossing into chunk 1 (65th live entry) allocates once, then stays allocation-free.
    for i in 0..65u64 {
        assert_eq!(bounded_pool.push(0, i), Ok(()));
    }
    let before_chunk1_steady = allocations();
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
        allocations() - before_chunk1_steady,
        0,
        "steady-state SizeClassPool reuse across chunks 0..=1 must not allocate"
    );

    // 5. FreeIndexStack performs zero heap allocations after construction.
    let stack = FreeIndexStack::new_full(256).unwrap();
    let before_stack = allocations();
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
        allocations() - before_stack,
        0,
        "steady-state FreeIndexStack pop/push must not allocate"
    );
}

#[test]
#[allow(
    clippy::disallowed_methods,
    reason = "test fixture gates peer thread while measuring main-thread allocations"
)]
fn other_thread_allocations_do_not_affect_measuring_thread() {
    let stop = AtomicBool::new(false);
    let ready = AtomicBool::new(false);
    let go = AtomicBool::new(false);
    let done = AtomicBool::new(false);
    let release_exit = AtomicBool::new(false);
    let peer_allocs = AtomicUsize::new(0);
    let deadline = Instant::now() + Duration::from_secs(15);

    thread::scope(|scope| {
        let _stop_guard = StopGuard(&stop);

        scope.spawn(|| {
            ready.store(true, Ordering::Release);
            while !go.load(Ordering::Acquire) {
                if stop.load(Ordering::Acquire) {
                    return;
                }
                assert!(
                    Instant::now() < deadline,
                    "peer thread timed out waiting to start allocations"
                );
                spin_loop();
            }

            let peer_before = allocations();
            let boxed = black_box(Box::new(42u64));
            let mut vec = Vec::with_capacity(64);
            vec.push(black_box(*boxed));
            drop(black_box(vec));
            drop(boxed);
            peer_allocs.store(allocations() - peer_before, Ordering::Release);

            done.store(true, Ordering::Release);
            while !release_exit.load(Ordering::Acquire) && !stop.load(Ordering::Acquire) {
                assert!(
                    Instant::now() < deadline,
                    "peer thread timed out waiting for main thread measurement"
                );
                spin_loop();
            }
        });

        while !ready.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for peer thread startup"
            );
            spin_loop();
        }

        let before = allocations();
        go.store(true, Ordering::Release);

        while !done.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for peer thread allocations"
            );
            spin_loop();
        }

        let observed = allocations() - before;
        release_exit.store(true, Ordering::Release);

        assert!(
            peer_allocs.load(Ordering::Acquire) >= 2,
            "peer thread must observe its own Box and Vec heap allocations"
        );
        assert_eq!(
            observed, 0,
            "allocations on another thread must not increment the measuring thread's counter"
        );
    });
}
