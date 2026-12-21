use super::*;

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
