//! Boundary and smoke tests for `euhedral_data_structures::pool::SizeClassPool`.

#![forbid(unsafe_code)]

use std::panic::{AssertUnwindSafe, catch_unwind};

use euhedral_data_structures::pool::SizeClassPool;

#[test]
fn lifo_per_class_isolation_and_full_u64_domain() {
    let pool = SizeClassPool::<4>::with_max_entries(256).unwrap();

    let edge_values = [0u64, 1, u32::MAX as u64, u64::MAX - 1, u64::MAX];
    for &v in &edge_values {
        assert_eq!(pool.push(0, v), Ok(()));
    }
    for &expected in edge_values.iter().rev() {
        assert_eq!(pool.pop(0), Some(expected));
    }
    assert_eq!(pool.pop(0), None);

    for round in 0..16u64 {
        for class in 0..4usize {
            let val = ((class as u64) << 32) | round;
            assert_eq!(pool.push(class, val), Ok(()));
        }
    }
    for class in 0..4usize {
        for round in (0..16u64).rev() {
            let expected = ((class as u64) << 32) | round;
            assert_eq!(pool.pop(class), Some(expected));
        }
        assert_eq!(pool.pop(class), None);
    }
}

#[test]
fn drain_class_empty_full_reentrant_and_panic_recycles_all_nodes() {
    let pool = SizeClassPool::<2>::with_max_entries(70).unwrap();

    pool.drain_class(0, |_| panic!("empty drain should not invoke closure"));

    for i in 0..68u64 {
        assert_eq!(pool.push(0, i), Ok(()));
    }
    assert_eq!(pool.push(1, 1000), Ok(()));
    assert_eq!(pool.push(1, 1001), Ok(()));
    assert_eq!(pool.push(0, 9999), Err(9999));

    let mut seen_before_panic = Vec::new();
    let unwind = catch_unwind(AssertUnwindSafe(|| {
        pool.drain_class(0, |v| {
            seen_before_panic.push(v);
            if seen_before_panic.len() == 3 {
                panic!("intentional drain callback panic");
            }
        });
    }));
    assert!(unwind.is_err(), "panic from callback must propagate");
    assert_eq!(seen_before_panic, vec![67, 66, 65]);
    assert_eq!(
        pool.pop(0),
        None,
        "drained class must be empty after unwind"
    );

    assert_eq!(pool.pop(1), Some(1001));
    assert_eq!(pool.pop(1), Some(1000));
    assert_eq!(pool.pop(1), None);

    for i in 0..70u64 {
        assert_eq!(pool.push(0, 10_000 + i), Ok(()));
    }
    assert_eq!(pool.push(0, 99_999), Err(99_999));

    let mut count = 0usize;
    pool.drain_class(0, |v| {
        if count == 0 {
            assert_eq!(pool.push(1, v), Ok(()));
        }
        count += 1;
    });
    assert_eq!(count, 70);
    assert_eq!(pool.pop(0), None);
    assert_eq!(pool.pop(1), Some(10_069));
    assert_eq!(pool.pop(1), None);
}
