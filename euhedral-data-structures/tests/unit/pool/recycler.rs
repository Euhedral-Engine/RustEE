use super::*;
use crate::pool::{SharedPool, SinglePool};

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
