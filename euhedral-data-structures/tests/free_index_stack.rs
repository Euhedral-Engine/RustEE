//! Integration tests for `euhedral_data_structures::pool::FreeIndexStack`.

#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    reason = "test fixtures coordinate peer threads with deadline-bounded gates"
)]

use std::collections::HashSet;
use std::error::Error;
use std::hint;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{FreeIndexStack, FreeIndexStackCapacityError};

fn patience() -> Duration {
    Duration::from_secs(if cfg!(miri) { 600 } else { 15 })
}

fn pause() {
    if cfg!(miri) {
        thread::yield_now();
    } else {
        hint::spin_loop();
    }
}

struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

struct PanicStopGuard<'a>(&'a AtomicBool);

impl Drop for PanicStopGuard<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

struct StartGate {
    expected: usize,
    ready: AtomicUsize,
    open: AtomicBool,
}

impl StartGate {
    const fn new(expected: usize) -> Self {
        Self {
            expected,
            ready: AtomicUsize::new(0),
            open: AtomicBool::new(false),
        }
    }

    fn arrive_and_wait(&self, stop: &AtomicBool, deadline: Instant) {
        self.ready.fetch_add(1, Ordering::AcqRel);
        while !self.open.load(Ordering::Acquire) && !stop.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for start gate to open"
            );
            pause();
        }
    }

    fn wait_ready_and_open(&self, stop: &AtomicBool, deadline: Instant) {
        while self.ready.load(Ordering::Acquire) < self.expected && !stop.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for all workers to reach start gate"
            );
            pause();
        }
        self.open.store(true, Ordering::Release);
    }
}

#[test]
fn free_index_stack_is_send_and_sync_and_debug() {
    fn require_send_sync<T: Send + Sync>() {}
    require_send_sync::<FreeIndexStack>();

    let stack = FreeIndexStack::new_full(4).unwrap();
    let dbg = format!("{stack:?}");
    assert!(dbg.contains("FreeIndexStack"), "unexpected Debug: {dbg}");
    assert!(dbg.contains("capacity: 4"), "unexpected Debug: {dbg}");
}

#[test]
fn capacity_u32_max_is_refused() {
    let err_full = FreeIndexStack::new_full(u32::MAX).unwrap_err();
    assert_eq!(
        err_full,
        FreeIndexStackCapacityError {
            requested: u32::MAX,
        }
    );
    let msg = err_full.to_string();
    assert!(
        msg.contains(&u32::MAX.to_string()),
        "error message should name rejected value: {msg}"
    );
    assert!(
        msg.contains(&FreeIndexStack::MAX_CAPACITY.to_string()),
        "error message should name max capacity: {msg}"
    );
    let _: &dyn Error = &err_full;

    let err_empty = FreeIndexStack::new_empty(u32::MAX).unwrap_err();
    assert_eq!(err_empty, err_full);
}

#[test]
fn new_full_pops_ascending_across_word_boundaries() {
    for capacity in [0u32, 1, 64, 65, 1000] {
        let stack = FreeIndexStack::new_full(capacity).unwrap();
        assert_eq!(stack.capacity(), capacity);
        assert_eq!(stack.is_empty(), capacity == 0);

        for expected in 0..capacity {
            assert!(!stack.is_empty());
            assert_eq!(stack.pop(), Some(expected));
        }
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);

        // Push every index back and verify LIFO pop order.
        for idx in 0..capacity {
            assert!(
                stack.push(idx),
                "push({idx}) should succeed for cap {capacity}"
            );
        }
        assert_eq!(stack.is_empty(), capacity == 0);
        for expected in (0..capacity).rev() {
            assert_eq!(stack.pop(), Some(expected));
        }
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);
    }
}

#[test]
fn new_empty_starts_empty_and_accepts_every_valid_index_once() {
    for capacity in [0u32, 1, 63, 64, 65, 128, 129, 1000] {
        let stack = FreeIndexStack::new_empty(capacity).unwrap();
        assert_eq!(stack.capacity(), capacity);
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);

        // Out-of-bounds indices including high padding bits in the final word are refused.
        assert!(!stack.push(capacity));
        if capacity < u32::MAX - 1 {
            assert!(!stack.push(capacity + 1));
        }
        assert!(!stack.push(u32::MAX));

        for idx in 0..capacity {
            assert!(stack.push(idx), "first push({idx}) must succeed");
            assert!(!stack.push(idx), "duplicate push({idx}) must be refused");
        }
        assert_eq!(stack.is_empty(), capacity == 0);

        for expected in (0..capacity).rev() {
            assert_eq!(stack.pop(), Some(expected));
        }
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);
    }
}

#[test]
fn lifo_reuse_order() {
    let stack = FreeIndexStack::new_full(8).unwrap();
    assert_eq!(stack.pop(), Some(0));
    assert_eq!(stack.pop(), Some(1));
    assert_eq!(stack.pop(), Some(2));
    assert_eq!(stack.pop(), Some(3));

    assert!(stack.push(2));
    assert!(stack.push(0));
    assert_eq!(stack.pop(), Some(0));
    assert_eq!(stack.pop(), Some(2));
    assert_eq!(stack.pop(), Some(4));

    assert!(stack.push(3));
    assert!(stack.push(1));
    assert_eq!(stack.pop(), Some(1));
    assert_eq!(stack.pop(), Some(3));
}

#[test]
fn double_push_and_out_of_bounds_refused_without_corruption() {
    let empty = FreeIndexStack::new_full(0).unwrap();
    assert!(!empty.push(0));
    assert!(!empty.push(1));
    assert!(!empty.push(u32::MAX));
    assert_eq!(empty.pop(), None);

    let stack = FreeIndexStack::new_full(65).unwrap();
    // Already-free indices cannot be pushed again.
    assert!(!stack.push(0));
    assert!(!stack.push(64));
    // Out-of-bounds indices (including padding bits 65..127 in word 1) are refused.
    assert!(!stack.push(65));
    assert!(!stack.push(66));
    assert!(!stack.push(127));
    assert!(!stack.push(u32::MAX));

    let a = stack.pop().unwrap();
    let b = stack.pop().unwrap();
    assert_eq!((a, b), (0, 1));
    assert!(stack.push(a));
    assert!(!stack.push(a), "second push of same index must be refused");
    assert!(stack.push(b));
    assert!(!stack.push(b), "second push of same index must be refused");

    // Drain the entire stack and verify all 65 indices appear exactly once.
    let mut seen = HashSet::with_capacity(65);
    while let Some(idx) = stack.pop() {
        assert!(seen.insert(idx), "duplicate index {idx} popped");
    }
    assert_eq!(seen.len(), 65);
    for idx in 0..65u32 {
        assert!(seen.contains(&idx), "missing index {idx}");
    }
}

#[test]
fn concurrent_double_push_accepts_exactly_one_caller() {
    const THREADS: usize = 8;
    const ROUNDS: usize = if cfg!(miri) { 8 } else { 200 };

    let stack = FreeIndexStack::new_full(65).unwrap();
    let deadline = Instant::now() + patience();

    for round in 0..ROUNDS {
        let target = stack.pop().expect("stack is non-empty");
        let gate = StartGate::new(THREADS);
        let stop = AtomicBool::new(false);
        let accepted = AtomicUsize::new(0);

        thread::scope(|scope| {
            let _guard = StopGuard(&stop);
            let mut handles = Vec::with_capacity(THREADS);
            for _ in 0..THREADS {
                let stack = &stack;
                let gate = &gate;
                let stop = &stop;
                let accepted = &accepted;
                handles.push(scope.spawn(move || {
                    let _panic_guard = PanicStopGuard(stop);
                    gate.arrive_and_wait(stop, deadline);
                    if stack.push(target) {
                        accepted.fetch_add(1, Ordering::Relaxed);
                    }
                }));
            }
            gate.wait_ready_and_open(&stop, deadline);
            for handle in handles {
                handle.join().expect("racing push worker panicked");
            }
        });

        assert_eq!(
            accepted.load(Ordering::Acquire),
            1,
            "round {round}: exactly one racing push({target}) must succeed"
        );
    }

    let mut seen = HashSet::with_capacity(65);
    while let Some(idx) = stack.pop() {
        assert!(seen.insert(idx), "duplicate index {idx} after race");
    }
    assert_eq!(seen.len(), 65);
}

#[test]
fn eight_thread_stress_preserves_disjointness_and_conservation() {
    const THREADS: usize = 8;
    const CAPACITY: u32 = 96;
    const ITERS_PER_THREAD: usize = if cfg!(miri) { 64 } else { 10_000 };

    let stack = FreeIndexStack::new_full(CAPACITY).unwrap();
    let held: Box<[AtomicBool]> = (0..CAPACITY).map(|_| AtomicBool::new(false)).collect();
    let completed = AtomicUsize::new(0);
    let gate = StartGate::new(THREADS);
    let stop = AtomicBool::new(false);
    let deadline = Instant::now() + patience();

    thread::scope(|scope| {
        let _guard = StopGuard(&stop);
        let mut handles = Vec::with_capacity(THREADS);
        for tid in 0..THREADS {
            let stack = &stack;
            let held = &held;
            let completed = &completed;
            let gate = &gate;
            let stop = &stop;
            handles.push(scope.spawn(move || {
                let _panic_guard = PanicStopGuard(stop);
                gate.arrive_and_wait(stop, deadline);
                let mut local = [0u32; 4];
                for iter in 0..ITERS_PER_THREAD {
                    if stop.load(Ordering::Acquire) {
                        return;
                    }
                    assert!(
                        Instant::now() < deadline,
                        "worker {tid} timed out at iteration {iter}"
                    );
                    let batch = 1 + ((iter + tid) & 3);
                    let mut count = 0usize;
                    while count < batch {
                        let Some(idx) = stack.pop() else {
                            break;
                        };
                        assert!(idx < CAPACITY, "popped out-of-bounds index {idx}");
                        assert!(
                            !held[idx as usize].swap(true, Ordering::AcqRel),
                            "index {idx} held by two threads simultaneously"
                        );
                        local[count] = idx;
                        count += 1;
                    }
                    // Release ownership flags before pushing back so the next popper sees false.
                    for &idx in &local[..count] {
                        held[idx as usize].store(false, Ordering::Release);
                        assert!(
                            stack.push(idx),
                            "push({idx}) failed for exclusively owned index"
                        );
                    }
                    completed.fetch_add(1, Ordering::Relaxed);
                }
            }));
        }
        gate.wait_ready_and_open(&stop, deadline);
        for handle in handles {
            handle.join().expect("stress worker panicked");
        }
    });

    assert_eq!(
        completed.load(Ordering::Acquire),
        THREADS * ITERS_PER_THREAD,
        "every worker must finish all iterations"
    );

    for (idx, flag) in held.iter().enumerate() {
        assert!(
            !flag.load(Ordering::Acquire),
            "index {idx} still marked held"
        );
    }

    let mut seen = HashSet::with_capacity(CAPACITY as usize);
    while let Some(idx) = stack.pop() {
        assert!(seen.insert(idx), "duplicate index {idx} after stress");
    }
    assert_eq!(seen.len(), CAPACITY as usize, "lost indices under stress");
    for idx in 0..CAPACITY {
        assert!(seen.contains(&idx), "missing index {idx}");
    }
    assert!(stack.is_empty());
}
