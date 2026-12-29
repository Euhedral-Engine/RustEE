use super::*;
use std::mem::{align_of, offset_of, size_of};

#[test]
fn its_state_is_padded_like_upstreams_queue_holder() {
    // Upstream surrounds head, tail and the chunk with 128 bytes of dead longs on each side.
    assert_eq!(align_of::<PlainQueue<u64>>(), 128);
    assert_eq!(size_of::<PlainQueue<u64>>() % 128, 0);
    assert_eq!(offset_of!(PlainQueue<u64>, items), 0);
    assert!(size_of::<QueueState<u64>>() <= 128);
    assert!(
        offset_of!(PlainQueue<u64>, capacity) >= 128,
        "the configuration sits in a block of its own, away from the hot state"
    );
}
