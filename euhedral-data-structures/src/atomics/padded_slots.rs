/// Storage shared by the padded array types: logical element `i` lives at physical slot
/// `((i + 1) << stride_shift) - 1`, so every element has `(1 << stride_shift) - 1` unused slots
/// on each side.
#[derive(Debug)]
pub(crate) struct PaddedSlots<A> {
    pub(crate) stride_shift: u8,
    pub(crate) array: Box<[A]>,
    pub(crate) bounds_check: bool,
    pow2: bool,
    length: usize,
}

impl<A: Default> PaddedSlots<A> {
    /// Stride shift keeping an 8-byte element on its own 64-byte line (`1 << 3 = 8` slots).
    const SHIFT_64: u8 = 3;
    /// Stride shift keeping an 8-byte element on its own 128-byte pair (`1 << 4 = 16` slots).
    const SHIFT_128: u8 = 4;

    pub(crate) fn new(length: usize, bounds_check: bool, pad128: bool) -> Self {
        let (stride_shift, padded) = compute_layout(length, pad128);
        Self {
            stride_shift,
            array: (0..padded).map(|_| A::default()).collect(),
            bounds_check,
            pow2: length.is_power_of_two(),
            length,
        }
    }
}

/// Computes `(stride_shift, padded_len)`, stepping `stride_shift` down by 1 until the backing
/// array fits in `i32::MAX`.
fn compute_layout(length: usize, pad128: bool) -> (u8, usize) {
    assert!(
        length <= i32::MAX as usize,
        "length {length} is too large to pad"
    );
    let mut stride_shift = if pad128 {
        PaddedSlots::<()>::SHIFT_128
    } else {
        PaddedSlots::<()>::SHIFT_64
    };
    let padded = loop {
        assert!(stride_shift > 0, "length {length} is too large to pad");
        let padded = ((length as u64 + 1) << stride_shift) - 1;
        if padded <= i32::MAX as u64 {
            break padded as usize;
        }
        stride_shift -= 1;
    };
    (stride_shift, padded)
}

impl<A> PaddedSlots<A> {
    #[inline]
    pub(crate) fn length(&self) -> usize {
        self.length
    }

    #[inline]
    pub(crate) fn slot(&self, idx: usize) -> &A {
        &self.array[self.physical_idx(idx)]
    }

    /// Physical slot of logical element `idx`, ignoring `bounds_check`.
    #[inline]
    pub(crate) fn logical_to_physical(&self, idx: usize) -> usize {
        ((idx + 1) << self.stride_shift) - 1
    }

    #[inline]
    pub(crate) fn logical_slots(&self) -> impl Iterator<Item = &A> {
        (0..self.length).map(|idx| &self.array[self.logical_to_physical(idx)])
    }

    /// Maps an arbitrary hash or counter onto a physical slot. Power-of-two lengths mask the low bits;
    /// other lengths take `floorMod((int) raw, length)`, truncating to 32 bits first like upstream.
    #[inline]
    pub(crate) fn physical_idx_for_raw(&self, raw_idx: i64) -> usize {
        assert!(self.length > 0, "cannot map an index onto an empty array");
        let logical = if self.pow2 {
            (raw_idx & (self.length as i64 - 1)) as usize
        } else {
            (raw_idx as i32).rem_euclid(self.length as i32) as usize
        };
        self.logical_to_physical(logical)
    }

    #[inline]
    fn physical_idx(&self, idx: usize) -> usize {
        if !self.bounds_check {
            return idx;
        }
        assert!(
            idx < self.length,
            "Index {idx} out of bounds for length {}",
            self.length
        );
        self.logical_to_physical(idx)
    }
}

#[cfg(test)]
mod tests {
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
}
