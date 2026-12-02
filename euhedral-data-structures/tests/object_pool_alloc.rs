//! Steady-state operations on `SinglePool<Box<T>>` and `SharedPool<Box<T>>` (`Pooled<T>`) perform
//! zero heap allocations once warmed up. This binary installs a process-wide counting allocator,
//! so it holds one test and runs alone.
#![cfg(not(loom))]
#![allow(
    clippy::disallowed_methods,
    reason = "test fixture gates peer threads during zero-allocation concurrent churn"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::{black_box, spin_loop};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{Pooled, SharedPool, SinglePool};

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

struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

struct ReusablePayload {
    words: Vec<u64>,
    generation: u64,
}

impl ReusablePayload {
    fn new() -> Self {
        Self {
            words: Vec::with_capacity(16),
            generation: 0,
        }
    }

    fn reset(&mut self) {
        self.words.clear();
        self.generation = 0;
    }
}

fn take_pooled_bounded(
    shared: &SharedPool<Box<ReusablePayload>>,
    stop: &AtomicBool,
    deadline: Instant,
) -> Option<Pooled<ReusablePayload>> {
    loop {
        if stop.load(Ordering::Acquire) {
            return None;
        }
        if let Some(item) = shared.take_pooled(ReusablePayload::reset) {
            return Some(item);
        }
        assert!(
            Instant::now() < deadline,
            "worker timed out taking item from warmed SharedPool"
        );
        spin_loop();
    }
}

#[test]
fn single_and_shared_pool_steady_state_churn_allocates_nothing() {
    // Prove the counting allocator observes heap allocations.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    // 1. SinglePool<Box<ReusablePayload>> steady-state zero-allocation churn across batch drains.
    let mut single = SinglePool::<Box<ReusablePayload>>::with_capacity(512).unwrap();
    {
        let mut warm = Vec::with_capacity(300);
        for i in 0..300u64 {
            let mut item =
                single.get_or_create_pooled(ReusablePayload::new, ReusablePayload::reset);
            item.words.extend(0..8);
            item.generation = i;
            warm.push(item);
        }
        drop(warm);
    }

    // Preallocate a reusable burst holder outside the measured window to test multi-batch bursts.
    let mut burst = Vec::with_capacity(300);
    let before_single = ALLOCATIONS.load(Ordering::Relaxed);

    for step in 0..50_000u64 {
        let mut item = single.get_or_create_pooled(ReusablePayload::new, ReusablePayload::reset);
        assert!(item.words.is_empty());
        assert_eq!(item.generation, 0);
        for k in 0..8u64 {
            item.words.push(step ^ k);
        }
        item.generation = step + 1;
        black_box(item.words.len());
        if step & 1 == 0 {
            assert!(item.recycle());
        }
    }

    for cycle in 0..50u64 {
        for idx in 0..300u64 {
            let mut item = single
                .take_pooled(ReusablePayload::reset)
                .expect("warmed SinglePool holds 300 items");
            item.words.push(cycle + idx);
            item.generation = idx;
            burst.push(item);
        }
        burst.clear();
    }

    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_single,
        0,
        "steady-state SinglePool<Box<T>> operations must not allocate"
    );

    // 2. SharedPool<Box<ReusablePayload>> steady-state zero-allocation churn (single-thread and 2-thread).
    let shared = SharedPool::<Box<ReusablePayload>>::with_capacity(64).unwrap();
    {
        let mut warm = Vec::with_capacity(16);
        for i in 0..16u64 {
            let mut item =
                shared.get_or_create_pooled(ReusablePayload::new, ReusablePayload::reset);
            item.words.extend(0..8);
            item.generation = i;
            warm.push(item);
        }
        drop(warm);
    }

    let before_shared = ALLOCATIONS.load(Ordering::Relaxed);
    for step in 0..50_000u64 {
        let mut item = shared.get_or_create_pooled(ReusablePayload::new, ReusablePayload::reset);
        assert!(item.words.is_empty());
        for k in 0..8u64 {
            item.words.push(step.wrapping_add(k));
        }
        item.generation = step;
        black_box(item.generation);
        if step & 1 == 0 {
            assert!(item.recycle());
        }
    }
    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before_shared,
        0,
        "steady-state single-thread SharedPool<Box<T>> operations must not allocate"
    );

    // Pre-spawn two threads, warm their thread-local consumer tokens, then measure concurrent churn
    // before joining so thread stack / TLS setup is outside the measured window.
    let stop = AtomicBool::new(false);
    let warmed = AtomicUsize::new(0);
    let go = AtomicBool::new(false);
    let finished = AtomicUsize::new(0);
    let release_exit = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs(15);

    thread::scope(|scope| {
        let _stop_guard = StopGuard(&stop);

        for _ in 0..2 {
            let (shared, stop, warmed, go, finished, release_exit) =
                (&shared, &stop, &warmed, &go, &finished, &release_exit);
            scope.spawn(move || {
                // Warm thread-local consumer token before measurement starts.
                let Some(warm_item) = take_pooled_bounded(shared, stop, deadline) else {
                    return;
                };
                assert!(warm_item.recycle());

                warmed.fetch_add(1, Ordering::AcqRel);
                while !go.load(Ordering::Acquire) && !stop.load(Ordering::Acquire) {
                    assert!(
                        Instant::now() < deadline,
                        "worker timed out waiting for concurrent alloc window to start"
                    );
                    spin_loop();
                }

                for step in 0..10_000u64 {
                    let Some(mut item) = take_pooled_bounded(shared, stop, deadline) else {
                        return;
                    };
                    for k in 0..4u64 {
                        item.words.push(step ^ k);
                    }
                    item.generation = step;
                    black_box(item.words[0]);
                    if step & 1 == 0 {
                        assert!(item.recycle());
                    }
                }

                finished.fetch_add(1, Ordering::AcqRel);
                while !release_exit.load(Ordering::Acquire) && !stop.load(Ordering::Acquire) {
                    assert!(
                        Instant::now() < deadline,
                        "worker timed out waiting for alloc measurement to finish"
                    );
                    spin_loop();
                }
            });
        }

        while warmed.load(Ordering::Acquire) < 2 {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for workers to warm up"
            );
            spin_loop();
        }

        let before_concurrent = ALLOCATIONS.load(Ordering::Relaxed);
        go.store(true, Ordering::Release);

        while finished.load(Ordering::Acquire) < 2 {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for concurrent SharedPool churn to finish"
            );
            spin_loop();
        }

        let concurrent_allocs = ALLOCATIONS.load(Ordering::Relaxed) - before_concurrent;
        release_exit.store(true, Ordering::Release);
        assert_eq!(
            concurrent_allocs, 0,
            "steady-state concurrent SharedPool<Box<T>> operations must not allocate"
        );
    });
}
