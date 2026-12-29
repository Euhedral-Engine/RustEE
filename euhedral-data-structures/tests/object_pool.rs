//! Boundary and smoke tests for `euhedral_data_structures::pool`.

#![forbid(unsafe_code)]

use std::any::Any;
use std::collections::HashSet;
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_data_structures::pool::{MAX_BATCH, Pooled, SharedPool, SinglePool};

#[test]
fn pool_handles_preserve_their_thread_traits() {
    use euhedral_data_structures::pool::{FreeIndexStack, PoolRecycler, SizeClassPool};
    use std::cell::Cell;
    use std::sync::Arc;

    fn send<T: Send>() {}
    fn shared<T: Send + Sync>() {}

    fn movable<T: Send>() {
        send::<Pooled<T>>();
        send::<SinglePool<T>>();
        shared::<SharedPool<T>>();
        shared::<PoolRecycler<T>>();
    }

    fn shareable<T: Send + Sync>() {
        shared::<Pooled<T>>();
        shared::<Arc<Pooled<T>>>();
    }

    movable::<Cell<u64>>();
    shareable::<u64>();
    shared::<FreeIndexStack>();
    shared::<SizeClassPool<4>>();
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
fn single_pool_drains_in_batches_and_clear_discards_buffered_and_queued_items() {
    let mut pool = SinglePool::<u64>::with_capacity(512).unwrap();
    assert_eq!(pool.take(), None);
    assert_eq!(pool.get_or_create(|| 99), 99);

    for v in 0..400u64 {
        assert!(pool.recycle(v));
    }

    let first = pool.take().unwrap();
    assert_eq!(first, MAX_BATCH as u64 - 1);
    let mut seen = HashSet::from([first]);
    while let Some(v) = pool.take() {
        assert!(seen.insert(v), "duplicate recycled value {v}");
    }
    assert_eq!(seen.len(), 400);

    for v in 0..300u64 {
        assert!(pool.recycle(v));
    }
    assert!(pool.take().is_some());
    pool.clear();
    assert_eq!(pool.take(), None);
    assert_eq!(pool.capacity(), 512);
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

    let drop_err = catch_unwind(AssertUnwindSafe(|| {
        let _item = pool.get_or_create_pooled(|| TornItem { torn: false }, tear_and_panic);
    }))
    .expect_err("Pooled::drop must propagate original reset panic without aborting");
    assert_eq!(panic_message(drop_err), "reset tore item");
    assert_eq!(TORN_DROPS.load(Ordering::Relaxed), 1);
    assert!(pool.take().is_none());

    let recycle_err = catch_unwind(AssertUnwindSafe(|| {
        let item = pool.get_or_create_pooled(|| TornItem { torn: false }, tear_and_panic);
        let _ = item.recycle();
    }))
    .expect_err("Pooled::recycle must propagate original reset panic without aborting");
    assert_eq!(panic_message(recycle_err), "reset tore item");
    assert_eq!(TORN_DROPS.load(Ordering::Relaxed), 2);
    assert!(pool.take().is_none());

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
    assert!(pool.take().is_none());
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

    let full_pool = SharedPool::<Box<ExplosiveRejected>>::with_capacity(1).unwrap();
    assert!(full_pool.recycle(Box::new(ExplosiveRejected {
        explode_on_drop: false,
    })));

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
    assert!(full_pool.take().is_some());

    let dead_recycler = {
        let temp_pool = SinglePool::<Box<ExplosiveRejected>>::with_capacity(2).unwrap();
        temp_pool.recycler()
    };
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
    assert!(pool.take().is_none());
}
