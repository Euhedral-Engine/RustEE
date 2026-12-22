use super::*;

#[test]
fn stride_shift_layout_matches_64_and_128_byte_padding() {
    let narrow = numbered_slots(4, false);
    assert_eq!(narrow.array.len(), ((4 + 1) << 3) - 1);
    assert_eq!(*narrow.logical_slot(0), 7);
    assert_eq!(*narrow.logical_slot(1), 15);
    assert_eq!(*narrow.logical_slot(3), 31);

    let wide = numbered_slots(4, true);
    assert_eq!(wide.array.len(), ((4 + 1) << 4) - 1);
    assert_eq!(*wide.logical_slot(0), 15);
    assert_eq!(*wide.logical_slot(1), 31);
    assert_eq!(*wide.logical_slot(3), 63);
}

#[test]
#[should_panic(expected = "is too large to pad")]
fn stride_shift_panics_when_even_shift_1_exceeds_i32_max() {
    let too_large = (i32::MAX as usize / 2) + 1;
    let _ = layout_lengths(too_large, false);
}

#[test]
fn compute_layout_rejects_huge_lengths_without_shift_overflow() {
    for (length, pad128) in [
        (1usize << 60, true),
        (1usize << 61, false),
        (usize::MAX, false),
        (usize::MAX, true),
    ] {
        let result = std::panic::catch_unwind(|| layout_lengths(length, pad128));
        assert!(
            result.is_err(),
            "expected panic for length={length} pad128={pad128}"
        );
    }
}

fn layout_lengths(length: usize, pad128: bool) -> (u8, usize) {
    let layout = PaddedLayout::new(length, true, pad128);
    let stride = layout.logical_slot(0) + 1;
    (stride.trailing_zeros() as u8, layout.physical_len())
}

fn numbered_slots(length: usize, pad128: bool) -> PaddedSlots<usize> {
    let layout = PaddedLayout::new(length, true, pad128);
    let values = (0..layout.physical_len()).collect();
    PaddedSlots::from_initialized(layout, values)
}
