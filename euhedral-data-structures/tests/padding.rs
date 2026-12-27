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
