//! Verifies that `SizeClassPool` and `FreeIndexStack` operations do not allocate after construction.
//!
//! This integration binary installs a counting `#[global_allocator]` that counts per thread, so
//! only the allocations made by the measuring thread are counted, not those of other test threads.
#![cfg(not(loom))]

use std::hint::{black_box, spin_loop};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{FreeIndexStack, SizeClassPool};

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::allocations;

struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn size_class_pool_fills_drains_and_reuses_preallocated_storage() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe, "the counting allocator is live");

    let default_pool = SizeClassPool::<2>::new();
    let before_default_ops = allocations();
    assert_eq!(default_pool.pop(0), None);
    assert_eq!(default_pool.push(0, 42), Ok(()));
    assert_eq!(default_pool.pop(0), Some(42));
    assert_eq!(
        allocations(),
        before_default_ops,
        "the default pool must serve its first push without allocating"
    );

    const CAPACITY: u64 = 257;
    let pool = SizeClassPool::<2>::with_max_entries(CAPACITY as usize).unwrap();
    let before_pool_ops = allocations();
    assert_eq!(pool.pop(0), None);
    assert_eq!(pool.push(2, 42), Err(42));

    for value in 0..CAPACITY {
        let class = (value as usize) & 1;
        assert_eq!(pool.push(class, value), Ok(()));
    }
    assert_eq!(pool.push(0, u64::MAX), Err(u64::MAX));
    assert_eq!(
        allocations(),
        before_pool_ops,
        "filling the pool to capacity must use only preallocated storage"
    );

    let mut expected = (0..CAPACITY).rev().filter(|value| value & 1 == 0);
    pool.drain_class(0, |value| assert_eq!(Some(value), expected.next()));
    assert_eq!(expected.next(), None);
    assert_eq!(pool.pop(0), None);
    for value in (0..CAPACITY).rev().filter(|value| value & 1 == 1) {
        assert_eq!(pool.pop(1), Some(value));
    }
    assert_eq!(pool.pop(1), None);

    for value in 0..CAPACITY {
        let class = 1 - ((value as usize) & 1);
        assert_eq!(pool.push(class, value), Ok(()));
    }
    assert_eq!(pool.push(1, u64::MAX), Err(u64::MAX));
    for value in (0..CAPACITY).rev() {
        let class = 1 - ((value as usize) & 1);
        assert_eq!(pool.pop(class), Some(value));
    }
    assert_eq!(pool.pop(0), None);
    assert_eq!(pool.pop(1), None);
    assert_eq!(
        allocations(),
        before_pool_ops,
        "refusal, drain, and reuse across classes must not allocate"
    );
}

#[test]
fn free_index_stack_recycles_without_allocating() {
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
