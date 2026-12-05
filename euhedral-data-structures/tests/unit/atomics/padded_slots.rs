use super::*;

#[test]
fn stride_shift_layout_matches_64_and_128_byte_padding() {
    let narrow = PaddedSlots::<u64>::new(4, true, false);
    assert_eq!(narrow.stride_shift, 3);
    assert_eq!(narrow.array.len(), ((4 + 1) << 3) - 1);
    assert_eq!(narrow.logical_to_physical(0), 7);
    assert_eq!(narrow.logical_to_physical(1), 15);
    assert_eq!(narrow.logical_to_physical(3), 31);

    let wide = PaddedSlots::<u64>::new(4, true, true);
    assert_eq!(wide.stride_shift, 4);
    assert_eq!(wide.array.len(), ((4 + 1) << 4) - 1);
    assert_eq!(wide.logical_to_physical(0), 15);
    assert_eq!(wide.logical_to_physical(1), 31);
    assert_eq!(wide.logical_to_physical(3), 63);
}

#[test]
fn stride_shift_steps_down_when_padded_length_exceeds_i32_max() {
    // Fits at shift 4 (16x): length = 100
    assert_eq!(compute_layout(100, true), (4, ((100 + 1) << 4) - 1));
    // Exceeds i32::MAX at shift 4, fits at shift 3 (8x): length = (i32::MAX / 16) + 1
    let len_shift3 = (i32::MAX as usize / 16) + 1;
    assert_eq!(
        compute_layout(len_shift3, true),
        (3, ((len_shift3 + 1) << 3) - 1)
    );
    // Exceeds i32::MAX at shift 3, fits at shift 2 (4x)
    let len_shift2 = (i32::MAX as usize / 8) + 1;
    assert_eq!(
        compute_layout(len_shift2, false),
        (2, ((len_shift2 + 1) << 2) - 1)
    );
    // Exceeds i32::MAX at shift 2, fits at shift 1 (2x)
    let len_shift1 = (i32::MAX as usize / 4) + 1;
    assert_eq!(
        compute_layout(len_shift1, false),
        (1, ((len_shift1 + 1) << 1) - 1)
    );
}

#[test]
#[should_panic(expected = "is too large to pad")]
fn stride_shift_panics_when_even_shift_1_exceeds_i32_max() {
    let too_large = (i32::MAX as usize / 2) + 1;
    let _ = compute_layout(too_large, false);
}

#[test]
fn compute_layout_rejects_huge_lengths_without_shift_overflow() {
    for (length, pad128) in [
        (1usize << 60, true),
        (1usize << 61, false),
        (usize::MAX, false),
        (usize::MAX, true),
    ] {
        let result = std::panic::catch_unwind(|| compute_layout(length, pad128));
        assert!(
            result.is_err(),
            "expected panic for length={length} pad128={pad128}"
        );
    }
}
