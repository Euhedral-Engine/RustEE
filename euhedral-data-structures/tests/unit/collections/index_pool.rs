use super::*;

#[test]
fn zero_capacity_pool_behaves_cleanly() {
    let mut pool = IndexPool::new(0);
    assert_eq!(pool.capacity(), 0);
    assert_eq!(pool.available(), 0);
    assert_eq!(pool.in_use(), 0);
    assert_eq!(pool.acquire(), None);
    assert!(!pool.release(0));
    assert!(!pool.is_in_use(0));
    pool.reset();
    assert_eq!(pool.available(), 0);
}

#[test]
fn acquire_yields_ascending_order_then_reuses_lifo_without_reallocating() {
    let mut pool = IndexPool::new(4);
    let free_cap = pool.free.capacity();
    assert_eq!(pool.available(), 4);
    assert_eq!(pool.in_use(), 0);

    assert_eq!(pool.acquire(), Some(0));
    assert_eq!(pool.acquire(), Some(1));
    assert_eq!(pool.acquire(), Some(2));
    assert_eq!(pool.acquire(), Some(3));
    assert_eq!(pool.acquire(), None);
    assert_eq!(pool.available(), 0);
    assert_eq!(pool.in_use(), 4);

    assert!(pool.release(1));
    assert!(pool.release(3));
    assert_eq!(pool.available(), 2);
    assert_eq!(pool.in_use(), 2);
    assert!(!pool.is_in_use(1));
    assert!(pool.is_in_use(2));

    assert_eq!(pool.acquire(), Some(3));
    assert_eq!(pool.acquire(), Some(1));
    assert_eq!(pool.acquire(), None);
    assert_eq!(pool.free.capacity(), free_cap);
}

#[test]
fn double_release_and_out_of_bounds_release_are_refused() {
    let mut pool = IndexPool::new(3);
    let a = pool.acquire().unwrap();
    assert_eq!(a, 0);

    // Out of bounds and already-free releases are refused.
    assert!(!pool.release(3));
    assert!(!pool.release(usize::MAX));
    assert!(!pool.release(1));

    // First release succeeds; second release of the same index is refused.
    assert!(pool.release(0));
    assert!(!pool.release(0));
    assert_eq!(pool.available(), 3);
    assert_eq!(pool.in_use(), 0);
}

#[test]
fn bitset_word_boundaries_work_across_64_and_65_slots() {
    for cap in [64, 65, 128, 129] {
        let mut pool = IndexPool::new(cap);
        for expected in 0..cap {
            let got = pool.acquire().unwrap();
            assert_eq!(got, expected);
            assert!(pool.is_in_use(got));
        }
        assert_eq!(pool.acquire(), None);
        assert!(!pool.is_in_use(cap));

        for idx in (0..cap).rev() {
            assert!(pool.release(idx));
            assert!(!pool.release(idx));
            assert!(!pool.is_in_use(idx));
        }
        assert_eq!(pool.available(), cap);
        assert_eq!(pool.in_use(), 0);

        // Acquire a few, then reset restores ascending order.
        assert_eq!(pool.acquire(), Some(0));
        assert_eq!(pool.acquire(), Some(1));
        pool.reset();
        assert_eq!(pool.available(), cap);
        assert_eq!(pool.in_use(), 0);
        assert!(!pool.is_in_use(0));
        assert_eq!(pool.acquire(), Some(0));
    }
}

#[test]
fn a_cloned_pool_releases_and_resets_without_reallocating() {
    let mut pool = IndexPool::new(2);
    assert_eq!(pool.acquire(), Some(0));
    assert_eq!(pool.acquire(), Some(1));

    let mut released = pool.clone();
    let release_capacity = released.free.capacity();
    assert!(released.release(0));
    assert_eq!(released.free.capacity(), release_capacity);
    assert_eq!(released.acquire(), Some(0));

    let mut reset = pool.clone();
    let reset_capacity = reset.free.capacity();
    reset.reset();
    assert_eq!(reset.free.capacity(), reset_capacity);
    assert_eq!(reset.acquire(), Some(0));
    assert_eq!(reset.acquire(), Some(1));
}
