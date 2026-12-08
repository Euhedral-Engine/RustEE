//! Integration tests for `euhedral_data_structures::pool::SizeClassPool`.

#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    reason = "test fixtures coordinate peer threads with deadline-bounded gates"
)]

use std::collections::HashSet;
use std::error::Error;
use std::hint;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{SizeClassPool, SizeClassPoolCapacityError};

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
fn size_class_pool_is_send_sync_default_and_debug() {
    fn require_send_sync<T: Send + Sync>() {}
    require_send_sync::<SizeClassPool<8>>();

    let pool = SizeClassPool::<8>::default();
    assert_eq!(pool.classes(), 8);
    assert_eq!(pool.max_entries(), SizeClassPool::<8>::DEFAULT_MAX_ENTRIES);

    let dbg = format!("{pool:?}");
    assert!(dbg.contains("SizeClassPool"), "unexpected Debug: {dbg}");
    assert!(dbg.contains("classes: 8"), "unexpected Debug: {dbg}");
}

#[test]
fn with_max_entries_validates_bounds() {
    let err_zero = SizeClassPool::<4>::with_max_entries(0).unwrap_err();
    assert_eq!(err_zero, SizeClassPoolCapacityError { requested: 0 });
    let msg_zero = err_zero.to_string();
    assert!(msg_zero.contains('0'), "error should name 0: {msg_zero}");
    let _: &dyn Error = &err_zero;

    let too_big = SizeClassPool::<4>::MAX_ENTRIES + 1;
    let err_big = SizeClassPool::<4>::with_max_entries(too_big).unwrap_err();
    assert_eq!(err_big, SizeClassPoolCapacityError { requested: too_big });
    let msg_big = err_big.to_string();
    assert!(
        msg_big.contains(&too_big.to_string()),
        "error should name rejected value: {msg_big}"
    );
}

#[test]
fn out_of_range_class_and_zero_classes_refuse_without_side_effects() {
    let zero_classes = SizeClassPool::<0>::new();
    assert_eq!(zero_classes.classes(), 0);
    assert_eq!(zero_classes.push(0, 42), Err(42));
    assert_eq!(zero_classes.pop(0), None);
    zero_classes.drain_class(0, |_| panic!("drain_class must not invoke closure"));

    let pool = SizeClassPool::<3>::with_max_entries(4).unwrap();
    assert_eq!(pool.push(3, 99), Err(99));
    assert_eq!(pool.push(usize::MAX, u64::MAX), Err(u64::MAX));
    assert_eq!(pool.pop(3), None);
    assert_eq!(pool.pop(usize::MAX), None);
    pool.drain_class(3, |_| panic!("out-of-range drain must not invoke closure"));
    pool.drain_class(usize::MAX, |_| {
        panic!("out-of-range drain must not invoke closure")
    });

    // Refused out-of-range pushes did not consume any entry capacity.
    for i in 0..4u64 {
        assert_eq!(pool.push(0, i), Ok(()));
    }
    assert_eq!(pool.push(0, 100), Err(100));
}

#[test]
fn lifo_per_class_isolation_and_full_u64_domain() {
    let pool = SizeClassPool::<4>::with_max_entries(256).unwrap();

    // Verify sentinel-free u64 storage including 0 and u64::MAX.
    let edge_values = [0u64, 1, u32::MAX as u64, u64::MAX - 1, u64::MAX];
    for &v in &edge_values {
        assert_eq!(pool.push(0, v), Ok(()));
    }
    for &expected in edge_values.iter().rev() {
        assert_eq!(pool.pop(0), Some(expected));
    }
    assert_eq!(pool.pop(0), None);

    // Push across chunk boundaries (> 64 entries) into 4 independent classes.
    for round in 0..50u64 {
        for class in 0..4usize {
            let val = ((class as u64) << 32) | round;
            assert_eq!(pool.push(class, val), Ok(()));
        }
    }

    for class in 0..4usize {
        for round in (0..50u64).rev() {
            let expected = ((class as u64) << 32) | round;
            assert_eq!(pool.pop(class), Some(expected));
        }
        assert_eq!(pool.pop(class), None);
    }
}

#[test]
fn capacity_limit_refuses_untouched_and_recycling_frees_capacity() {
    for cap in [1usize, 3, 64, 65] {
        let pool = SizeClassPool::<3>::with_max_entries(cap).unwrap();
        assert_eq!(pool.max_entries(), cap);

        for i in 0..cap as u64 {
            assert_eq!(pool.push((i as usize) % 3, i + 10), Ok(()));
        }
        // Pool is full: push to any class returns Err(value) untouched.
        assert_eq!(pool.push(0, 999), Err(999));
        assert_eq!(pool.push(1, 0), Err(0));
        assert_eq!(pool.push(2, u64::MAX), Err(u64::MAX));

        // Popping one item frees exactly one slot for any class.
        let popped = pool.pop(0).expect("class 0 has at least one item");
        assert!(popped >= 10);
        assert_eq!(pool.push(2, 777), Ok(()));
        assert_eq!(pool.push(2, 888), Err(888));

        // Drain all classes and confirm full capacity is reusable again.
        let mut drained = 0usize;
        for class in 0..3 {
            pool.drain_class(class, |_| drained += 1);
        }
        assert_eq!(drained, cap);
        for i in 0..cap as u64 {
            assert_eq!(pool.push(1, i), Ok(()));
        }
        assert_eq!(pool.push(1, 12345), Err(12345));
    }
}

#[test]
fn drain_class_empty_full_reentrant_and_panic_recycles_all_nodes() {
    let pool = SizeClassPool::<2>::with_max_entries(70).unwrap();

    // Draining an empty class is a no-op.
    pool.drain_class(0, |_| panic!("empty drain should not invoke closure"));

    // Push 70 items across two chunks: 68 in class 0, 2 in class 1.
    for i in 0..68u64 {
        assert_eq!(pool.push(0, i), Ok(()));
    }
    assert_eq!(pool.push(1, 1000), Ok(()));
    assert_eq!(pool.push(1, 1001), Ok(()));
    assert_eq!(pool.push(0, 9999), Err(9999));

    // Panic after receiving 3 items from class 0; all 68 nodes must still be recycled.
    let mut seen_before_panic = Vec::new();
    let unwind = catch_unwind(AssertUnwindSafe(|| {
        pool.drain_class(0, |v| {
            seen_before_panic.push(v);
            if seen_before_panic.len() == 3 {
                panic!("intentional drain callback panic");
            }
        });
    }));
    assert!(unwind.is_err(), "panic from callback must propagate");
    assert_eq!(seen_before_panic, vec![67, 66, 65]);
    assert_eq!(
        pool.pop(0),
        None,
        "drained class must be empty after unwind"
    );

    // Class 1 was untouched.
    assert_eq!(pool.pop(1), Some(1001));
    assert_eq!(pool.pop(1), Some(1000));
    assert_eq!(pool.pop(1), None);

    // Every single one of the 70 nodes must be available again (zero leaked nodes).
    for i in 0..70u64 {
        assert_eq!(pool.push(0, 10_000 + i), Ok(()));
    }
    assert_eq!(pool.push(0, 99_999), Err(99_999));

    // Reentrant callback: while draining class 0, re-push the first value into class 1.
    let mut count = 0usize;
    pool.drain_class(0, |v| {
        if count == 0 {
            assert_eq!(pool.push(1, v), Ok(()));
        }
        count += 1;
    });
    assert_eq!(count, 70);
    assert_eq!(pool.pop(0), None);
    assert_eq!(pool.pop(1), Some(10_069));
    assert_eq!(pool.pop(1), None);
}

#[test]
fn concurrent_push_pop_and_drain_class_preserve_every_value_once() {
    const CLASSES: usize = 4;
    const PRODUCERS: usize = 4;
    const POPPERS: usize = 2;
    const DRAINERS: usize = 2;
    const ITEMS_PER_PRODUCER: usize = if cfg!(miri) { 40 } else { 4_000 };
    const TOTAL_ITEMS: usize = PRODUCERS * ITEMS_PER_PRODUCER;
    // Tight capacity forces heavy node recycling across chunk boundaries.
    const MAX_ENTRIES: usize = 96;

    let pool = SizeClassPool::<CLASSES>::with_max_entries(MAX_ENTRIES).unwrap();
    let seen: Box<[AtomicUsize]> = (0..TOTAL_ITEMS).map(|_| AtomicUsize::new(0)).collect();
    let consumed = AtomicUsize::new(0);
    let gate = StartGate::new(PRODUCERS + POPPERS + DRAINERS);
    let stop = AtomicBool::new(false);
    let deadline = Instant::now() + patience();

    let record = |val: u64| {
        let idx = usize::try_from(val).expect("token fits in usize");
        assert!(idx < TOTAL_ITEMS, "corrupted value {val}");
        let prev = seen[idx].fetch_add(1, Ordering::Relaxed);
        assert_eq!(prev, 0, "value {val} observed more than once");
        consumed.fetch_add(1, Ordering::Release);
    };

    thread::scope(|scope| {
        let _guard = StopGuard(&stop);
        let mut handles = Vec::with_capacity(PRODUCERS + POPPERS + DRAINERS);

        for pid in 0..PRODUCERS {
            let pool = &pool;
            let gate = &gate;
            let stop = &stop;
            handles.push(scope.spawn(move || {
                let _panic_guard = PanicStopGuard(stop);
                gate.arrive_and_wait(stop, deadline);
                let base = pid * ITEMS_PER_PRODUCER;
                for seq in 0..ITEMS_PER_PRODUCER {
                    let val = (base + seq) as u64;
                    let class = (pid + seq) % CLASSES;
                    loop {
                        if stop.load(Ordering::Acquire) {
                            return;
                        }
                        match pool.push(class, val) {
                            Ok(()) => break,
                            Err(returned) => {
                                assert_eq!(
                                    returned, val,
                                    "refused push must return value untouched"
                                );
                                assert!(
                                    Instant::now() < deadline,
                                    "producer {pid} timed out pushing token {val}"
                                );
                                pause();
                            }
                        }
                    }
                }
            }));
        }

        for cid in 0..POPPERS {
            let pool = &pool;
            let gate = &gate;
            let stop = &stop;
            let consumed = &consumed;
            let record = &record;
            handles.push(scope.spawn(move || {
                let _panic_guard = PanicStopGuard(stop);
                gate.arrive_and_wait(stop, deadline);
                let mut class = cid % CLASSES;
                while consumed.load(Ordering::Acquire) < TOTAL_ITEMS {
                    if stop.load(Ordering::Acquire) {
                        return;
                    }
                    assert!(
                        Instant::now() < deadline,
                        "popper {cid} timed out with {}/{} consumed",
                        consumed.load(Ordering::Acquire),
                        TOTAL_ITEMS
                    );
                    if let Some(val) = pool.pop(class) {
                        record(val);
                    } else {
                        pause();
                    }
                    class = (class + 1) % CLASSES;
                }
            }));
        }

        for did in 0..DRAINERS {
            let pool = &pool;
            let gate = &gate;
            let stop = &stop;
            let consumed = &consumed;
            let record = &record;
            handles.push(scope.spawn(move || {
                let _panic_guard = PanicStopGuard(stop);
                gate.arrive_and_wait(stop, deadline);
                let mut class = (did + 1) % CLASSES;
                while consumed.load(Ordering::Acquire) < TOTAL_ITEMS {
                    if stop.load(Ordering::Acquire) {
                        return;
                    }
                    assert!(
                        Instant::now() < deadline,
                        "drainer {did} timed out with {}/{} consumed",
                        consumed.load(Ordering::Acquire),
                        TOTAL_ITEMS
                    );
                    let mut got_any = false;
                    pool.drain_class(class, |val| {
                        got_any = true;
                        record(val);
                    });
                    if !got_any {
                        pause();
                    }
                    class = (class + 1) % CLASSES;
                }
            }));
        }

        gate.wait_ready_and_open(&stop, deadline);
        for handle in handles {
            handle.join().expect("pool stress worker panicked");
        }
    });

    // Pool must be empty and every token seen exactly once.
    for class in 0..CLASSES {
        assert_eq!(pool.pop(class), None, "class {class} left non-empty");
    }
    assert_eq!(consumed.load(Ordering::Acquire), TOTAL_ITEMS);
    let mut missing = HashSet::new();
    for (idx, count) in seen.iter().enumerate() {
        let c = count.load(Ordering::Acquire);
        if c == 0 {
            missing.insert(idx);
        } else {
            assert_eq!(c, 1, "token {idx} observed {c} times");
        }
    }
    assert!(missing.is_empty(), "lost tokens: {missing:?}");

    // Verify all MAX_ENTRIES nodes are still reusable after heavy concurrent churn.
    for i in 0..MAX_ENTRIES as u64 {
        assert_eq!(pool.push((i as usize) % CLASSES, i), Ok(()));
    }
    assert_eq!(pool.push(0, u64::MAX), Err(u64::MAX));
}
