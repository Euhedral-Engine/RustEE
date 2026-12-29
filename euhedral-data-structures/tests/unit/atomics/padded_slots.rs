use super::*;

#[test]
#[should_panic(expected = "is too large to pad")]
fn padding_rejects_lengths_that_exceed_the_limit_at_the_smallest_stride() {
    let _ = PaddedLayout::new((i32::MAX as usize / 2) + 1, true, false);
}

#[test]
#[should_panic(expected = "is too large to pad")]
fn padding_rejects_an_oversized_length_before_shifting_it() {
    let _ = PaddedLayout::new(usize::MAX, true, true);
}
