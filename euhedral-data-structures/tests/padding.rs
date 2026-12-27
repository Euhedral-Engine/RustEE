use euhedral_data_structures::atomics::{CachePadded, PaddedAtomicLong};
use std::mem::{align_of, size_of};

#[test]
fn cache_padded_occupies_a_full_128_byte_line() {
    assert_eq!(align_of::<CachePadded<u8>>(), 128);
    assert_eq!(size_of::<CachePadded<u8>>(), 128);
    assert_eq!(size_of::<CachePadded<[u8; 129]>>(), 256);
}

#[test]
fn cache_padded_derefs_to_the_wrapped_value() {
    const PADDED: CachePadded<u32> = CachePadded::new(5);
    let mut padded = PADDED;
    assert_eq!(std::ptr::from_ref(&padded).addr() % 128, 0);
    assert_eq!(*padded, 5);
    *padded += 1;
    assert_eq!(padded.0, 6);
}

#[test]
fn cache_padded_has_the_wrapped_default_and_tuple_debug_output() {
    #[derive(Debug, Default)]
    struct DerivedPadding<T>(T);

    let padded = CachePadded::<[u8; 3]>::default();
    assert_eq!(padded.0, DerivedPadding::<[u8; 3]>::default().0);

    let padded = CachePadded::new([8, 13, 21]);
    let expected = DerivedPadding([8, 13, 21]);
    assert_eq!(
        format!("{padded:?}"),
        format!("{expected:?}").replacen("DerivedPadding", "CachePadded", 1)
    );
    assert_eq!(
        format!("{padded:#?}"),
        format!("{expected:#?}").replacen("DerivedPadding", "CachePadded", 1)
    );
}

#[test]
fn padded_atomics_never_share_a_128_byte_line_with_a_neighbour() {
    let pair = [PaddedAtomicLong::new(1), PaddedAtomicLong::new(2)];
    let a = &pair[0] as *const _ as usize;
    let b = &pair[1] as *const _ as usize;

    assert_eq!(a % 128, 0);
    assert_eq!(b - a, 128);
}
