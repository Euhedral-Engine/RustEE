use super::{FIRST_EPOCH, UNINITIALIZED};

#[test]
fn the_head_encoding_preserves_the_largest_logical_capacity() {
    use super::encoding::Encoding;

    let capacity = u32::MAX - 1;
    let encoding = Encoding::new(capacity);
    for available in [capacity, capacity - 1, capacity / 2, 1, 0] {
        let bound = encoding.bound(available);
        for id in [0, bound - 1, FIRST_EPOCH] {
            let word = encoding.pack(available, id);
            assert_ne!(word, UNINITIALIZED);
            assert_eq!(encoding.unpack(word), (available, id));
        }
    }
    let empty = capacity as usize * 2;
    assert_eq!(encoding.unpack(encoding.pack(0, empty)), (0, empty));
}
