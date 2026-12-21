use super::*;
use crate::pool::{SharedPool, SinglePool};
use std::cell::Cell;

#[test]
fn a_dropped_owner_refuses_new_returns_while_an_admitted_return_finishes() {
    fn check(recycler: PoolRecycler<Box<u64>>, drop_owner: impl FnOnce()) {
        let admitted = upgrade(&recycler.producer).expect("the owner is still alive");
        assert!(admitted.gate.accepts_return());
        drop_owner();

        let item = Box::new(7);
        let address = std::ptr::from_ref(item.as_ref());
        let refused = recycler
            .try_recycle(item)
            .expect_err("a new return after owner drop must be refused");
        assert_eq!(*refused, 7);
        assert_eq!(std::ptr::from_ref(refused.as_ref()), address);

        assert_eq!(offer(&admitted.producer, Box::new(11)).0, Ok(()));
    }

    let single = SinglePool::with_capacity(1).unwrap();
    check(single.recycler(), || drop(single));

    let shared = SharedPool::with_capacity(1).unwrap();
    check(shared.recycler(), || drop(shared));
}

#[test]
fn the_last_producer_refuses_with_the_original_item_after_owner_drop() {
    #[derive(Debug)]
    struct Item<'a> {
        dropped: &'a Cell<usize>,
        panics: bool,
    }

    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.dropped.set(self.dropped.get() + 1);
            assert!(!self.panics, "stored item destructor panicked");
        }
    }

    fn check<'a>(
        recycler: PoolRecycler<Box<Item<'a>>>,
        drop_owner: impl FnOnce(),
        stored: &'a Cell<usize>,
        rejected: &'a Cell<usize>,
    ) {
        let admitted = upgrade(&recycler.producer).expect("the owner is live");
        assert!(admitted.gate.accepts_return());
        let refusing = upgrade(&recycler.producer).expect("the owner is live");
        drop_owner();
        for panics in [true, false] {
            let item = Box::new(Item {
                dropped: stored,
                panics,
            });
            assert!(offer(&admitted.producer, item).0.is_ok());
        }
        drop(admitted);
        assert_eq!(Arc::strong_count(&refusing), 1);
        assert_eq!(stored.get(), 0);

        let input = Box::new(Item {
            dropped: rejected,
            panics: false,
        });
        let address = std::ptr::from_ref(input.as_ref());
        let returned = recycler
            .try_recycle_with_producer(refusing, input)
            .unwrap_err();

        assert_eq!(std::ptr::from_ref(returned.as_ref()), address);
        assert_eq!(stored.get(), 2);
        assert_eq!(rejected.get(), 0);
        drop(returned);
        assert_eq!(rejected.get(), 1);
        assert!(upgrade(&recycler.producer).is_none());
    }

    let (single_stored, single_rejected) = (Cell::new(0), Cell::new(0));
    let single = SinglePool::with_capacity(2).unwrap();
    check(
        single.recycler(),
        || drop(single),
        &single_stored,
        &single_rejected,
    );

    let (shared_stored, shared_rejected) = (Cell::new(0), Cell::new(0));
    let shared = SharedPool::with_capacity(2).unwrap();
    check(
        shared.recycler(),
        || drop(shared),
        &shared_stored,
        &shared_rejected,
    );
}
