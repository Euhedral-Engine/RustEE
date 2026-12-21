use super::SizeClassPool;

#[test]
fn an_unpublished_push_holds_capacity_until_its_value_is_removed() {
    let pool = SizeClassPool::<2>::with_max_entries(1).unwrap();

    let slot = pool.available.acquire_for_class::<2>(0, 10).unwrap();
    assert_eq!(pool.push(1, 20), Err(20));
    assert_eq!(pool.pop(0), None);
    assert_eq!(pool.pop(1), None);

    pool.publish(0, slot, 10);
    assert_eq!(pool.pop(0), Some(10));
    assert_eq!(pool.push(1, 20), Ok(()));
    assert_eq!(pool.pop(1), Some(20));
}

#[test]
fn returning_an_unpublished_slot_restores_capacity_to_other_classes() {
    let pool = SizeClassPool::<2>::with_max_entries(1).unwrap();

    let slot = pool.available.acquire_for_class::<2>(0, 10).unwrap();
    assert_eq!(pool.push(1, 20), Err(20));
    pool.available.release(slot);

    assert_eq!(pool.push(1, 20), Ok(()));
    assert_eq!(pool.pop(1), Some(20));
}
