use super::*;

#[test]
fn validate_capacity_exact_boundaries() {
    assert_eq!(
        validate_capacity(0),
        Err(PoolCapacityError { requested: 0 })
    );
    assert_eq!(validate_capacity(1), Ok(1));
    assert_eq!(validate_capacity(MAX_CAPACITY - 1), Ok(MAX_CAPACITY));
    assert_eq!(validate_capacity(MAX_CAPACITY), Ok(MAX_CAPACITY));
    assert_eq!(
        validate_capacity(MAX_CAPACITY + 1),
        Err(PoolCapacityError {
            requested: MAX_CAPACITY + 1,
        })
    );
    let max_ring = usize::try_from(MAX_SIZE).unwrap();
    assert_eq!(
        validate_capacity(max_ring - 1),
        Err(PoolCapacityError {
            requested: max_ring - 1,
        })
    );
    assert_eq!(
        validate_capacity(max_ring),
        Err(PoolCapacityError {
            requested: max_ring,
        })
    );
}

#[test]
fn a_dropped_owner_refuses_new_returns_while_an_admitted_return_finishes() {
    fn check(recycler: PoolRecycler<Box<u64>>, drop_owner: impl FnOnce()) {
        let admitted = recycler
            .producer
            .upgrade()
            .expect("the owner is still alive");
        drop_owner();

        let item = Box::new(7);
        let address = std::ptr::from_ref(item.as_ref());
        let refused = recycler
            .try_recycle(item)
            .expect_err("a new return after owner drop must be refused");
        assert_eq!(*refused, 7);
        assert_eq!(std::ptr::from_ref(refused.as_ref()), address);

        assert_eq!(admitted.offer(Box::new(11)), Ok(()));
    }

    let single = SinglePool::with_capacity(1).unwrap();
    check(single.recycler(), || drop(single));

    let shared = SharedPool::with_capacity(1).unwrap();
    check(shared.recycler(), || drop(shared));
}
