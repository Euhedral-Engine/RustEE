//! Integration tests for `euhedral_data_structures::pool`.

#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test fixtures coordinate peer threads and record identities"
)]

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::error::Error;
use std::hint;
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::{
    DEFAULT_CAPACITY, MAX_BATCH, MAX_CAPACITY, PoolCapacityError, PoolRecycler, Pooled, SharedPool,
    SinglePool,
};
use euhedral_data_structures::queues::MpscQueue;
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;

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

/// Drop guard that sets `stop` on normal exit or panic so peer threads never spin forever.
struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

/// Deadline-bounded start gate so concurrent workers enter their loops together without `Barrier`.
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

#[derive(Debug)]
struct DropTracker {
    id: u64,
    dirty: bool,
    drops: Arc<AtomicUsize>,
}

impl DropTracker {
    fn new(id: u64, drops: &Arc<AtomicUsize>) -> Self {
        Self {
            id,
            dirty: true,
            drops: Arc::clone(drops),
        }
    }

    fn clean(&mut self) {
        self.dirty = false;
    }
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

fn panic_message(payload: Box<dyn Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<&'static str>() {
        (*msg).to_owned()
    } else if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else {
        "<non-string panic payload>".to_owned()
    }
}

#[test]
fn pooled_and_pool_auto_traits_preserve_send_and_sync_contracts() {
    fn require_send<T: Send>() {}
    fn require_send_sync<T: Send + Sync>() {}
    fn assert_generic_send<T: Send>() {
        require_send::<Pooled<T>>();
        require_send::<SinglePool<T>>();
        require_send_sync::<SharedPool<T>>();
        require_send_sync::<PoolRecycler<T>>();
    }
    fn assert_generic_send_sync<T: Send + Sync>() {
        require_send_sync::<Pooled<T>>();
        require_send_sync::<Arc<Pooled<T>>>();
    }

    assert_generic_send::<u64>();
    assert_generic_send::<Cell<u64>>();
    assert_generic_send::<RefCell<Vec<u8>>>();
    assert_generic_send_sync::<u64>();
    assert_generic_send_sync::<Vec<u8>>();

    // Concrete `!Sync` type (`Cell<u64>`) can still be pooled and sent across threads.
    let shared = SharedPool::<Box<Cell<u64>>>::with_capacity(4).unwrap();
    let item = shared.get_or_create_pooled(|| Cell::new(41), |cell| cell.set(0));
    let returned = thread::scope(|scope| {
        scope
            .spawn(move || {
                item.set(item.get() + 1);
                assert_eq!(item.get(), 42);
                item.recycle()
            })
            .join()
            .unwrap()
    });
    assert!(returned);
    let reused = shared.take_pooled(|cell| cell.set(0)).unwrap();
    assert_eq!(reused.get(), 0);
}

#[test]
fn invalid_capacities_return_error_naming_requested_value_without_panicking() {
    assert_eq!(DEFAULT_CAPACITY, 8_192);
    assert_eq!(MAX_BATCH, 256);

    let max_ring = usize::try_from(MAX_SIZE).unwrap();
    assert_eq!(MAX_CAPACITY, max_ring / 2);

    // Every value above `MAX_CAPACITY` (`max_ring / 2`), including `max_ring - 1`, rounds up via
    // `checked_next_power_of_two` to `>= max_ring` (`MAX_SIZE`) or overflows `usize` and is
    // refused without panicking.
    let rejected = [
        0usize,
        MAX_CAPACITY + 1,
        max_ring - 1,
        max_ring,
        max_ring.saturating_add(1),
        (usize::MAX >> 1) + 1,
        (usize::MAX >> 1) + 2,
        usize::MAX,
    ];

    for requested in rejected {
        let single_err = SinglePool::<u64>::with_capacity(requested).unwrap_err();
        assert_eq!(single_err, PoolCapacityError { requested });
        let rendered = single_err.to_string();
        assert!(
            rendered.contains(&requested.to_string()),
            "Display '{rendered}' must include rejected capacity {requested}"
        );
        let as_std_err: &dyn Error = &single_err;
        assert!(as_std_err.source().is_none());

        let shared_err = SharedPool::<u64>::with_capacity(requested).unwrap_err();
        assert_eq!(shared_err, PoolCapacityError { requested });
        assert_eq!(shared_err.to_string(), rendered);
    }
}

#[test]
fn capacities_round_up_to_powers_of_two_and_default_uses_default_capacity() {
    let cases = [
        (1usize, 1usize),
        (2, 2),
        (3, 4),
        (4, 4),
        (5, 8),
        (7, 8),
        (255, 256),
        (257, 512),
        (500, 512),
    ];

    for (requested, expected) in cases {
        let single = SinglePool::<u64>::with_capacity(requested).unwrap();
        assert_eq!(single.capacity(), expected);
        assert_eq!(single.buffered(), 0);
        assert_eq!(single.queued(), 0);
        assert_eq!(single.total_recycled(), 0);

        let shared = SharedPool::<u64>::with_capacity(requested).unwrap();
        assert_eq!(shared.capacity(), expected);
        assert_eq!(shared.queued(), 0);
    }

    let default_single = SinglePool::<u64>::default();
    assert_eq!(default_single.capacity(), DEFAULT_CAPACITY);
    let default_shared = SharedPool::<u64>::default();
    assert_eq!(default_shared.capacity(), DEFAULT_CAPACITY);
}

#[test]
fn single_pool_drains_in_batches_and_tracks_buffered_queued_and_total_recycled() {
    let mut pool = SinglePool::<u64>::with_capacity(512).unwrap();
    assert_eq!(pool.take(), None);
    assert_eq!(pool.get_or_create(|| 99), 99);

    for v in 0..400u64 {
        assert!(pool.recycle(v));
    }
    assert_eq!(pool.queued(), 400);
    assert_eq!(pool.buffered(), 0);
    assert_eq!(pool.total_recycled(), 0);

    // First take drains MAX_BATCH (256) items into the local buffer and pops one.
    let first = pool.take().unwrap();
    assert!(first < 256);
    assert_eq!(pool.buffered(), MAX_BATCH - 1);
    assert_eq!(pool.queued(), 400 - MAX_BATCH as u64);
    assert_eq!(pool.total_recycled(), MAX_BATCH as u64);

    let mut seen = HashSet::new();
    seen.insert(first);
    while let Some(v) = pool.take() {
        assert!(seen.insert(v), "duplicate recycled value {v}");
    }
    assert_eq!(seen.len(), 400);
    assert_eq!(pool.buffered(), 0);
    assert_eq!(pool.queued(), 0);
    assert_eq!(pool.total_recycled(), 400);

    // Clear discards both local-buffered and queued items without affecting capacity.
    for v in 0..300u64 {
        assert!(pool.recycle(v));
    }
    assert!(pool.take().is_some());
    assert!(pool.buffered() > 0);
    assert!(pool.queued() > 0);
    pool.clear();
    assert_eq!(pool.buffered(), 0);
    assert_eq!(pool.queued(), 0);
    assert_eq!(pool.take(), None);
}

#[test]
fn overflow_beyond_capacity_drops_excess_items_immediately_without_leaking() {
    // SinglePool overflow check.
    let drops = Arc::new(AtomicUsize::new(0));
    {
        let mut pool = SinglePool::with_capacity(4).unwrap();
        let recycler = pool.recycler();
        for id in 0..4 {
            assert!(pool.recycle(DropTracker::new(id, &drops)));
        }
        assert_eq!(drops.load(Ordering::Relaxed), 0);

        // Return queue is at capacity (4): excess returns drop immediately and return false.
        assert!(!pool.recycle(DropTracker::new(4, &drops)));
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        assert!(!recycler.recycle(DropTracker::new(5, &drops)));
        assert_eq!(drops.load(Ordering::Relaxed), 2);

        let mut kept = HashSet::new();
        while let Some(item) = pool.take() {
            kept.insert(item.id);
        }
        assert_eq!(kept, HashSet::from([0, 1, 2, 3]));
        assert_eq!(drops.load(Ordering::Relaxed), 6);
    }

    // SharedPool overflow and clear check.
    let shared_drops = Arc::new(AtomicUsize::new(0));
    {
        let pool = SharedPool::with_capacity(4).unwrap();
        let recycler = pool.recycler();
        for id in 0..4 {
            assert!(recycler.recycle(DropTracker::new(id, &shared_drops)));
        }
        assert_eq!(shared_drops.load(Ordering::Relaxed), 0);
        assert!(!pool.recycle(DropTracker::new(4, &shared_drops)));
        assert_eq!(shared_drops.load(Ordering::Relaxed), 1);
        assert!(!recycler.recycle(DropTracker::new(5, &shared_drops)));
        assert_eq!(shared_drops.load(Ordering::Relaxed), 2);

        pool.clear();
        assert_eq!(pool.queued(), 0);
        assert_eq!(shared_drops.load(Ordering::Relaxed), 6);
    }
}

#[test]
fn returning_to_a_dropped_pool_returns_false_and_drops_item_cleanly() {
    let drops = Arc::new(AtomicUsize::new(0));
    let other_pool = SharedPool::<Box<DropTracker>>::with_capacity(2).unwrap();
    let other_recycler = other_pool.recycler();

    let (recycler, clone_recycler, held) = {
        let mut pool = SinglePool::<Box<DropTracker>>::with_capacity(2).unwrap();
        let r1 = pool.recycler();
        let r2 = r1.clone();
        assert!(r1.is_alive());
        assert!(r1.same_pool(&r2));
        assert!(!r1.same_pool(&other_recycler));
        assert!(format!("{pool:?}").contains("SinglePool"));
        assert!(format!("{other_pool:?}").contains("SharedPool"));
        assert!(format!("{r1:?}").contains("PoolRecycler"));

        let pooled = pool.get_or_create_pooled(|| DropTracker::new(10, &drops), DropTracker::clean);
        (r1, r2, pooled)
    };

    assert!(!recycler.is_alive());
    assert!(!clone_recycler.is_alive());
    assert!(recycler.same_pool(&clone_recycler));
    assert_eq!(drops.load(Ordering::Relaxed), 0);

    // Explicit recycle after pool drop runs reset, sees dead pool, drops the box, and returns false.
    assert!(!held.recycle());
    assert_eq!(drops.load(Ordering::Relaxed), 1);

    // Direct recycler call after pool drop drops the item and returns false.
    assert!(!recycler.recycle(Box::new(DropTracker::new(11, &drops))));
    assert_eq!(drops.load(Ordering::Relaxed), 2);
}

#[test]
fn pooled_deref_into_box_and_explicit_recycle_honor_ownership_and_reset_contracts() {
    let reset_calls = AtomicUsize::new(0);
    fn clear_vec(v: &mut Vec<u32>) {
        v.clear();
    }

    let mut pool = SinglePool::<Box<Vec<u32>>>::with_capacity(2).unwrap();
    assert!(pool.take_pooled(clear_vec).is_none());

    let mut first = pool.get_or_create_pooled(
        || {
            reset_calls.fetch_add(1, Ordering::Relaxed);
            Vec::with_capacity(16)
        },
        clear_vec,
    );
    first.push(7);
    first.as_mut().push(9);
    assert_eq!(first.as_ref(), &[7, 9]);
    assert!(format!("{first:?}").contains("[7, 9]"));

    // into_box detaches ownership without resetting or returning to the pool.
    let detached: Box<Vec<u32>> = first.into_box();
    assert_eq!(&*detached, &[7, 9]);
    assert_eq!(pool.queued(), 0);
    assert_eq!(pool.buffered(), 0);

    // Re-wrap via Pooled::new and explicitly recycle.
    let rewrapped = Pooled::new(detached, pool.recycler(), clear_vec);
    assert!(rewrapped.recycle());
    assert_eq!(pool.queued(), 1);

    let second = pool.take_pooled(clear_vec).unwrap();
    assert!(second.is_empty());
    assert!(second.capacity() >= 16);
    drop(second);
    assert_eq!(pool.queued(), 1);
    assert_eq!(reset_calls.load(Ordering::Relaxed), 1);
}

#[test]
fn panicking_reset_drops_item_without_recycling_dirty_state() {
    static DROPS: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug)]
    struct Guarded {
        dirty: bool,
    }
    impl Drop for Guarded {
        fn drop(&mut self) {
            DROPS.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn panicking_reset(item: &mut Guarded) {
        assert!(item.dirty);
        panic!("reset invariant violated");
    }

    DROPS.store(0, Ordering::Relaxed);
    let pool = SharedPool::<Box<Guarded>>::with_capacity(4).unwrap();

    // Case 1: panic inside Drop (not already unwinding) drops the box, does not recycle, and rethrows.
    let drop_err = catch_unwind(AssertUnwindSafe(|| {
        let mut item = pool.get_or_create_pooled(|| Guarded { dirty: true }, panicking_reset);
        item.dirty = true;
    }))
    .expect_err("Drop must propagate reset panic when not already unwinding");
    assert_eq!(panic_message(drop_err), "reset invariant violated");
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);
    assert_eq!(pool.queued(), 0);
    assert!(pool.take().is_none());

    // Case 2: panic inside explicit Pooled::recycle drops the box, does not recycle, and unwinds.
    let recycle_err = catch_unwind(AssertUnwindSafe(|| {
        let item = pool.get_or_create_pooled(|| Guarded { dirty: true }, panicking_reset);
        let _ = item.recycle();
    }))
    .expect_err("Pooled::recycle must propagate reset panic");
    assert_eq!(panic_message(recycle_err), "reset invariant violated");
    assert_eq!(DROPS.load(Ordering::Relaxed), 2);
    assert_eq!(pool.queued(), 0);
    assert!(pool.take().is_none());
}

#[test]
fn try_recycle_returns_rejected_item_untouched_when_pool_is_full_or_dropped() {
    let drops = Arc::new(AtomicUsize::new(0));

    // Full SinglePool and PoolRecycler preserve rejected items intact without dropping them.
    let recycler = {
        let pool = SinglePool::with_capacity(2).unwrap();
        let recycler = pool.recycler();
        assert!(pool.try_recycle(DropTracker::new(1, &drops)).is_ok());
        assert!(recycler.try_recycle(DropTracker::new(2, &drops)).is_ok());

        let rejected_by_pool = pool.try_recycle(DropTracker::new(3, &drops)).unwrap_err();
        assert_eq!(rejected_by_pool.id, 3);
        assert!(rejected_by_pool.dirty);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(rejected_by_pool);
        assert_eq!(drops.load(Ordering::Relaxed), 1);

        let rejected_by_recycler = recycler
            .try_recycle(DropTracker::new(4, &drops))
            .unwrap_err();
        assert_eq!(rejected_by_recycler.id, 4);
        assert!(rejected_by_recycler.dirty);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        drop(rejected_by_recycler);
        assert_eq!(drops.load(Ordering::Relaxed), 2);

        recycler
    };

    // Pool is now dropped (2 queued items dropped -> drops == 4); try_recycle returns Err(item) intact.
    assert_eq!(drops.load(Ordering::Relaxed), 4);
    let rejected_dead = recycler
        .try_recycle(DropTracker::new(99, &drops))
        .unwrap_err();
    assert_eq!(rejected_dead.id, 99);
    assert!(rejected_dead.dirty);
    assert_eq!(drops.load(Ordering::Relaxed), 4);
    drop(rejected_dead);
    assert_eq!(drops.load(Ordering::Relaxed), 5);

    // Full SharedPool also returns Err(item) intact.
    let shared = SharedPool::with_capacity(1).unwrap();
    assert!(shared.try_recycle(DropTracker::new(10, &drops)).is_ok());
    let rejected_shared = shared
        .try_recycle(DropTracker::new(11, &drops))
        .unwrap_err();
    assert_eq!(rejected_shared.id, 11);
    assert_eq!(drops.load(Ordering::Relaxed), 5);
    drop(rejected_shared);
    assert_eq!(drops.load(Ordering::Relaxed), 6);
}

#[test]
fn panicking_reset_with_panicking_item_drop_propagates_reset_panic_without_abort() {
    static TORN_DROPS: AtomicUsize = AtomicUsize::new(0);

    struct SecondaryPayload;
    impl Drop for SecondaryPayload {
        fn drop(&mut self) {
            panic!("secondary payload drop panicked");
        }
    }

    struct TornItem {
        torn: bool,
    }
    impl Drop for TornItem {
        fn drop(&mut self) {
            TORN_DROPS.fetch_add(1, Ordering::Relaxed);
            if self.torn {
                panic_any(SecondaryPayload);
            }
        }
    }

    fn tear_and_panic(item: &mut TornItem) {
        item.torn = true;
        panic!("reset tore item");
    }

    TORN_DROPS.store(0, Ordering::Relaxed);
    let pool = SharedPool::<Box<TornItem>>::with_capacity(4).unwrap();

    // 1. Pooled::drop when reset panics AND TornItem::drop panics with an explosive payload.
    let drop_err = catch_unwind(AssertUnwindSafe(|| {
        let _item = pool.get_or_create_pooled(|| TornItem { torn: false }, tear_and_panic);
    }))
    .expect_err("Pooled::drop must propagate original reset panic without aborting");
    assert_eq!(panic_message(drop_err), "reset tore item");
    assert_eq!(TORN_DROPS.load(Ordering::Relaxed), 1);
    assert_eq!(pool.queued(), 0);

    // 2. Pooled::recycle when reset panics AND TornItem::drop panics with an explosive payload.
    let recycle_err = catch_unwind(AssertUnwindSafe(|| {
        let item = pool.get_or_create_pooled(|| TornItem { torn: false }, tear_and_panic);
        let _ = item.recycle();
    }))
    .expect_err("Pooled::recycle must propagate original reset panic without aborting");
    assert_eq!(panic_message(recycle_err), "reset tore item");
    assert_eq!(TORN_DROPS.load(Ordering::Relaxed), 2);
    assert_eq!(pool.queued(), 0);

    // 3. Explicit Pooled::recycle invoked from a destructor during an active unwind.
    struct RecycleOnDrop(Option<Pooled<TornItem>>);
    impl Drop for RecycleOnDrop {
        fn drop(&mut self) {
            if let Some(item) = self.0.take() {
                assert!(!item.recycle());
            }
        }
    }

    let unwind_err = catch_unwind(AssertUnwindSafe(|| {
        let _guard = RecycleOnDrop(Some(
            pool.get_or_create_pooled(|| TornItem { torn: false }, tear_and_panic),
        ));
        panic!("outer panic around explicit recycle");
    }))
    .expect_err("outer unwind must complete without aborting");
    assert_eq!(
        panic_message(unwind_err),
        "outer panic around explicit recycle"
    );
    assert_eq!(TORN_DROPS.load(Ordering::Relaxed), 3);
    assert_eq!(pool.queued(), 0);
}

#[test]
fn active_unwind_drop_with_full_or_dropped_pool_and_panicking_item_drop_never_aborts() {
    static REJECTED_DROPS: AtomicUsize = AtomicUsize::new(0);

    struct SecondaryPayload;
    impl Drop for SecondaryPayload {
        fn drop(&mut self) {
            panic!("secondary payload drop panicked");
        }
    }

    struct ExplosiveRejected {
        explode_on_drop: bool,
    }
    impl Drop for ExplosiveRejected {
        fn drop(&mut self) {
            if self.explode_on_drop {
                REJECTED_DROPS.fetch_add(1, Ordering::Relaxed);
                panic_any(SecondaryPayload);
            }
        }
    }

    fn ok_reset(_: &mut ExplosiveRejected) {}

    REJECTED_DROPS.store(0, Ordering::Relaxed);

    // Case 1: full pool rejects recycled box during an active unwind while T::drop panics.
    let full_pool = SharedPool::<Box<ExplosiveRejected>>::with_capacity(1).unwrap();
    assert!(full_pool.recycle(Box::new(ExplosiveRejected {
        explode_on_drop: false,
    })));
    assert_eq!(full_pool.queued(), 1);

    let full_err = catch_unwind(AssertUnwindSafe(|| {
        let _extra = Pooled::new(
            Box::new(ExplosiveRejected {
                explode_on_drop: true,
            }),
            full_pool.recycler(),
            ok_reset,
        );
        panic!("outer unwind on full pool");
    }))
    .expect_err("outer unwind on full pool must complete without aborting");
    assert_eq!(panic_message(full_err), "outer unwind on full pool");
    assert_eq!(REJECTED_DROPS.load(Ordering::Relaxed), 1);
    assert_eq!(full_pool.queued(), 1);

    // Case 2: dropped pool rejects recycled box during an active unwind while T::drop panics.
    let dead_recycler = {
        let temp_pool = SinglePool::<Box<ExplosiveRejected>>::with_capacity(2).unwrap();
        temp_pool.recycler()
    };
    assert!(!dead_recycler.is_alive());

    let dead_err = catch_unwind(AssertUnwindSafe(|| {
        let _orphaned = Pooled::new(
            Box::new(ExplosiveRejected {
                explode_on_drop: true,
            }),
            dead_recycler,
            ok_reset,
        );
        panic!("outer unwind on dropped pool");
    }))
    .expect_err("outer unwind on dropped pool must complete without aborting");
    assert_eq!(panic_message(dead_err), "outer unwind on dropped pool");
    assert_eq!(REJECTED_DROPS.load(Ordering::Relaxed), 2);
}

#[test]
fn panicking_reset_during_active_unwind_drops_item_and_never_aborts() {
    static DROPS: AtomicUsize = AtomicUsize::new(0);

    struct SecondaryPayloadWhoseDropPanics;
    impl Drop for SecondaryPayloadWhoseDropPanics {
        fn drop(&mut self) {
            panic!("secondary panic payload drop also panicked");
        }
    }

    struct PayloadWhoseDropPanics;
    impl Drop for PayloadWhoseDropPanics {
        fn drop(&mut self) {
            panic_any(SecondaryPayloadWhoseDropPanics);
        }
    }

    struct Item;
    impl Drop for Item {
        fn drop(&mut self) {
            DROPS.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn reset_panics_with_explosive_payload(_: &mut Item) {
        panic_any(PayloadWhoseDropPanics);
    }

    DROPS.store(0, Ordering::Relaxed);
    let mut pool = SinglePool::<Box<Item>>::with_capacity(4).unwrap();

    let outer = catch_unwind(AssertUnwindSafe(|| {
        let _held = pool.get_or_create_pooled(|| Item, reset_panics_with_explosive_payload);
        panic!("outer scope panic");
    }))
    .expect_err("outer panic must unwind cleanly without aborting");

    assert_eq!(panic_message(outer), "outer scope panic");
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);
    assert_eq!(pool.queued(), 0);
    assert_eq!(pool.buffered(), 0);
    assert!(pool.take().is_none());
}

#[test]
fn concurrent_returns_to_single_pool_preserve_every_identity_without_duplication() {
    let item_count: usize = if cfg!(miri) { 16 } else { 128 };
    let rounds: usize = if cfg!(miri) { 3 } else { 20 };

    let mut pool = SinglePool::<Box<u64>>::with_capacity(item_count).unwrap();
    for id in 0..item_count as u64 {
        assert!(pool.recycle(Box::new(id)));
    }

    let work_a = MpscQueue::<Box<u64>>::bounded(item_count);
    let work_b = MpscQueue::<Box<u64>>::bounded(item_count);
    let (prod_a, cons_a) = (work_a.producer(), work_a.consumer());
    let (prod_b, cons_b) = (work_b.producer(), work_b.consumer());

    let stop = AtomicBool::new(false);
    let gate = StartGate::new(2);
    let deadline = Instant::now() + patience();
    let expected_returns_per_worker = (item_count / 2) * rounds;

    thread::scope(|scope| {
        let _stop_guard = StopGuard(&stop);

        for (recycler, mut inbox) in [(pool.recycler(), cons_a), (pool.recycler(), cons_b)] {
            let (gate, stop) = (&gate, &stop);
            scope.spawn(move || {
                gate.arrive_and_wait(stop, deadline);
                let mut processed = 0usize;
                while processed < expected_returns_per_worker && !stop.load(Ordering::Acquire) {
                    if let Some(boxed) = inbox.poll() {
                        assert!(recycler.recycle(boxed));
                        processed += 1;
                    } else {
                        assert!(
                            Instant::now() < deadline,
                            "worker timed out waiting for dispatched SinglePool item"
                        );
                        pause();
                    }
                }
            });
        }

        gate.wait_ready_and_open(&stop, deadline);

        for round in 0..rounds {
            let mut checked_out = Vec::with_capacity(item_count);
            while checked_out.len() < item_count {
                if let Some(boxed) = pool.take() {
                    checked_out.push(boxed);
                } else {
                    assert!(
                        Instant::now() < deadline,
                        "owner timed out waiting for recycled items in round {round}"
                    );
                    pause();
                }
            }

            let ids: HashSet<u64> = checked_out.iter().map(|b| **b).collect();
            assert_eq!(
                ids.len(),
                item_count,
                "duplicate or lost id in round {round}"
            );

            for (idx, boxed) in checked_out.into_iter().enumerate() {
                if idx % 2 == 0 {
                    prod_a.offer(boxed).unwrap();
                } else {
                    prod_b.offer(boxed).unwrap();
                }
            }
        }

        let mut final_ids = HashSet::with_capacity(item_count);
        while final_ids.len() < item_count {
            if let Some(boxed) = pool.take() {
                assert!(final_ids.insert(*boxed), "duplicate id on final drain");
            } else {
                assert!(
                    Instant::now() < deadline,
                    "owner timed out waiting for final concurrent returns"
                );
                pause();
            }
        }
        assert_eq!(final_ids, (0..item_count as u64).collect::<HashSet<u64>>());
    });
}

#[test]
fn concurrent_checkouts_and_returns_on_shared_pool_preserve_every_identity() {
    struct CheckedItem {
        id: u64,
        in_use: AtomicBool,
        touches: u64,
    }

    fn reset_checked(item: &mut CheckedItem) {
        let was_in_use = item.in_use.swap(false, Ordering::AcqRel);
        assert!(was_in_use, "reset observed item that was not marked in_use");
    }

    let seeded: usize = if cfg!(miri) { 8 } else { 32 };
    let iters_per_worker: usize = if cfg!(miri) { 24 } else { 2_000 };
    let pool = SharedPool::<Box<CheckedItem>>::with_capacity(seeded * 2).unwrap();

    for id in 0..seeded as u64 {
        assert!(pool.recycle(Box::new(CheckedItem {
            id,
            in_use: AtomicBool::new(false),
            touches: 0,
        })));
    }

    let stop = AtomicBool::new(false);
    let done = AtomicUsize::new(0);
    let gate = StartGate::new(2);
    let deadline = Instant::now() + patience();
    let seen_by_workers = Mutex::new(Vec::new());

    thread::scope(|scope| {
        let _stop_guard = StopGuard(&stop);

        for _ in 0..2 {
            let (pool, gate, stop, done, seen_by_workers) =
                (&pool, &gate, &stop, &done, &seen_by_workers);
            scope.spawn(move || {
                gate.arrive_and_wait(stop, deadline);
                let mut local_touches = 0u64;
                for step in 0..iters_per_worker {
                    if stop.load(Ordering::Acquire) {
                        break;
                    }
                    let mut item = loop {
                        if stop.load(Ordering::Acquire) {
                            return;
                        }
                        if let Some(item) = pool.take_pooled(reset_checked) {
                            break item;
                        }
                        assert!(
                            Instant::now() < deadline,
                            "worker timed out taking item from non-starved SharedPool at step {step}"
                        );
                        pause();
                    };
                    assert!(
                        !item.in_use.swap(true, Ordering::AcqRel),
                        "concurrent exclusive ownership violated for item {}",
                        item.id
                    );
                    item.touches += 1;
                    local_touches += 1;
                    if step % 2 == 0 {
                        assert!(item.recycle());
                    }
                    // Odd steps exercise automatic Drop recycling.
                }
                seen_by_workers.lock().unwrap().push(local_touches);
                done.fetch_add(1, Ordering::AcqRel);
            });
        }

        gate.wait_ready_and_open(&stop, deadline);
        while done.load(Ordering::Acquire) < 2 {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for SharedPool workers to finish"
            );
            pause();
        }
    });

    let mut final_ids = HashSet::with_capacity(seeded);
    let mut total_touches = 0u64;
    while let Some(boxed) = pool.take() {
        assert!(!boxed.in_use.load(Ordering::Acquire));
        total_touches += boxed.touches;
        assert!(
            final_ids.insert(boxed.id),
            "duplicate item id {} in SharedPool",
            boxed.id
        );
    }

    assert_eq!(final_ids, (0..seeded as u64).collect::<HashSet<u64>>());
    let worker_totals: u64 = seen_by_workers.lock().unwrap().iter().sum();
    assert_eq!(worker_totals, (2 * iters_per_worker) as u64);
    assert_eq!(total_touches, worker_totals);
}

/// Item whose drop reports that the consumer lock is held (the pool's `clear` drops it under that
/// lock) and then waits for the test to let go.
struct HoldsConsumer {
    held: Arc<AtomicBool>,
    release: Arc<AtomicBool>,
}

impl Drop for HoldsConsumer {
    fn drop(&mut self) {
        self.held.store(true, Ordering::Release);
        let deadline = Instant::now() + patience();
        while !self.release.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "the test never released the consumer"
            );
            pause();
        }
    }
}

#[test]
fn a_take_that_meets_a_held_consumer_misses_and_the_caller_constructs() {
    let held = Arc::new(AtomicBool::new(false));
    let release = Arc::new(AtomicBool::new(false));
    let pool = SharedPool::with_capacity(4).unwrap();
    for _ in 0..2 {
        assert!(pool.recycle(HoldsConsumer {
            held: Arc::clone(&held),
            release: Arc::clone(&release),
        }));
    }
    let stop = AtomicBool::new(false);
    let deadline = Instant::now() + patience();

    thread::scope(|scope| {
        let _stop_on_exit = StopGuard(&stop);
        let _release_on_exit = StopGuard(&release);
        scope.spawn(|| pool.clear());
        while !held.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "clear never reached the first item's drop"
            );
            pause();
        }

        assert!(pool.take().is_none());
        let mut constructed = false;
        let item = pool.get_or_create(|| {
            constructed = true;
            HoldsConsumer {
                held: Arc::new(AtomicBool::new(false)),
                release: Arc::new(AtomicBool::new(true)),
            }
        });
        assert!(constructed);
        drop(item);
    });
    assert_eq!(pool.queued(), 0);
}
