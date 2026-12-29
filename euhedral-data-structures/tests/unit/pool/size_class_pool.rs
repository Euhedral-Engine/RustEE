use super::SizeClassPool;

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
