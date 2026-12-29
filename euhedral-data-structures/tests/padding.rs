use euhedral_data_structures::atomics::{
    AtomicDouble, CachePadded, PaddedAtomicDouble, PaddedAtomicDoubleArray, PaddedAtomicLong,
    PaddedAtomicLongArray, PaddedDoubleAdder, PaddedLongAdder,
};
use std::mem::{align_of, size_of};

#[test]
fn cache_padded_layout_deref_and_debug_smoke() {
    assert_eq!(align_of::<CachePadded<u8>>(), 128);
    assert_eq!(size_of::<CachePadded<u8>>(), 128);
    assert_eq!(size_of::<CachePadded<[u8; 129]>>(), 256);

    let mut padded = CachePadded::new(5u32);
    assert_eq!(std::ptr::from_ref(&padded).addr() % 128, 0);
    *padded += 1;
    assert_eq!(padded.0, 6);
    assert_eq!(format!("{padded:?}"), "CachePadded(6)");

    let pair = [PaddedAtomicLong::new(1), PaddedAtomicLong::new(2)];
    let a = std::ptr::from_ref(&pair[0]).addr();
    let b = std::ptr::from_ref(&pair[1]).addr();
    assert_eq!(a % 128, 0);
    assert_eq!(b - a, 128);
}

#[test]
fn integer_padded_atomics_and_adder_smoke() {
    let counter = PaddedAtomicLong::new(10);
    assert_eq!(counter.get_and_add(5), 10);
    assert_eq!(counter.get_acquire(), 15);

    let array = PaddedAtomicLongArray::new(4);
    array.set_release(2, 42);
    assert_eq!(array.get_acquire(2), 42);

    let adder = PaddedLongAdder::with_length(4);
    adder.add_at(1, 7);
    adder.add_at(3, 8);
    adder.add(5);
    assert_eq!(adder.sum_and_reset(), 20);
    assert_eq!(adder.sum(), 0);
}

#[test]
fn floating_point_atomics_and_adder_smoke() {
    let scalar = AtomicDouble::new(1.5);
    assert_eq!(scalar.get_and_add(2.25), 1.5);
    assert_eq!(scalar.get_acquire(), 3.75);

    let padded = PaddedAtomicDouble::new(4.0);
    assert_eq!(size_of::<PaddedAtomicDouble>(), 128);
    assert!(padded.compare_and_set(4.0, 9.0));
    assert_eq!(padded.get_acquire(), 9.0);

    let array = PaddedAtomicDoubleArray::new(3);
    array.set_release(1, 2.5);
    assert_eq!(array.get_acquire(1), 2.5);

    let adder = PaddedDoubleAdder::with_length(2);
    adder.add_at(0, 1.25);
    adder.add_at(1, 2.75);
    adder.add(1.0);
    assert_eq!(adder.sum_and_reset(), 5.0);
    assert_eq!(adder.sum(), 0.0);
}

#[test]
fn invalid_indices_panic_before_invoking_the_update_callback() {
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    for logical_indexing in [true, false] {
        let array = PaddedAtomicDoubleArray::with_options(1, logical_indexing, false);
        array.set(0, -0.0);
        let callback_called = Cell::new(false);
        let bad_index = if logical_indexing { 1 } else { usize::MAX };
        let result = catch_unwind(AssertUnwindSafe(|| {
            array.get_and_update(bad_index, |_| {
                callback_called.set(true);
                1.0
            });
        }));

        assert!(result.is_err());
        assert!(!callback_called.get());
        assert_eq!(array.get(0).to_bits(), (-0.0f64).to_bits());
    }
}

#[test]
#[should_panic(expected = "cannot map an index onto an empty array")]
fn an_empty_integer_adder_rejects_an_unindexed_update() {
    PaddedLongAdder::with_length(0).add(1);
}

#[test]
#[should_panic(expected = "cannot map an index onto an empty array")]
fn an_empty_floating_point_adder_rejects_an_unindexed_update() {
    PaddedDoubleAdder::with_length(0).add(1.0);
}

#[test]
fn floating_point_addition_preserves_signed_zero_and_rounds_halfway_to_even() {
    let tiny = f64::from_bits(1);
    let halfway = f64::EPSILON / 2.0;
    for (initial, delta, result) in [
        (-0.0, -0.0, -0.0),
        (tiny, tiny, f64::from_bits(2)),
        (1.0, halfway, 1.0),
        (1.0 + f64::EPSILON, halfway, 1.0 + 2.0 * f64::EPSILON),
        (f64::MAX, f64::MAX, f64::INFINITY),
    ] {
        let atomic = AtomicDouble::new(initial);
        let sum = atomic.add_and_get(delta);
        assert_eq!(sum.to_bits(), result.to_bits());
        assert_eq!(atomic.get().to_bits(), result.to_bits());
    }
    let infinite = AtomicDouble::new(f64::INFINITY);
    assert!(infinite.add_and_get(f64::NEG_INFINITY).is_nan());
}
