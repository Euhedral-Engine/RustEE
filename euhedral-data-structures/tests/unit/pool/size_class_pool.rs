use super::SizeClassPool;

#[test]
fn an_unpublished_push_holds_capacity_until_its_value_is_removed() {
    let pool = SizeClassPool::<2>::with_max_entries(1).unwrap();

    let slot = pool.slots.acquire::<2>(0, 10).unwrap();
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

    let slot = pool.slots.acquire::<2>(0, 10).unwrap();
    assert_eq!(pool.push(1, 20), Err(20));
    pool.slots.release(slot);

    assert_eq!(pool.push(1, 20), Ok(()));
    assert_eq!(pool.pop(1), Some(20));
}

#[test]
fn an_admitted_pop_takes_the_intervening_push_and_preserves_the_older_pair() {
    for inline in [false, true] {
        let pool = SizeClassPool::<2>::with_max_entries(3).unwrap();
        let head = pool.class_head(0);
        if !inline {
            pool.lifo.stage_open_cohort(head);
        }
        assert_eq!(pool.push(0, 10), Ok(()));
        assert_eq!(pool.push(0, 20), Ok(()));
        if inline {
            pool.lifo.stage_open_cohort(head);
        }
        let slot = pool.lifo.pop_across_push(head, || {
            assert_eq!(pool.push(0, 30), Ok(()));
        });
        assert_eq!(pool.finish_pop(slot), 30);
        assert_eq!(pool.pop(0), Some(20));
        assert_eq!(pool.pop(0), Some(10));
        assert_eq!(pool.pop(0), None);
    }
}
