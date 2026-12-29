// verus: proven
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::padded_index::euclidean_remainder;

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::bits::lemma_u64_shl_is_mul;

verus! {

/// Geometry shared by the two padded atomic array types.
pub struct PaddedLayout {
    length: usize,
    physical_length: usize,
    stride_shift: u8,
    pow2: bool,
    logical_indexing: bool,
}

impl PaddedLayout {
    pub closed spec fn valid(&self) -> bool {
        &&& 1 <= self.stride_shift <= 4
        &&& self.length <= i32::MAX as usize
        &&& self.physical_length == physical_index(self.length as int, self.stride_shift)
        &&& self.physical_length <= i32::MAX as usize
        &&& self.pow2 == uses_mask(self.length)
    }

    pub closed spec fn logical_length(&self) -> usize {
        self.length
    }

    pub closed spec fn shift(&self) -> u8 {
        self.stride_shift
    }

    pub closed spec fn physical_length(&self) -> usize {
        self.physical_length
    }

    pub closed spec fn uses_logical_indices(&self) -> bool {
        self.logical_indexing
    }

    pub open spec fn logical_index(&self, index: int) -> int {
        physical_index(index, self.shift())
    }

    /// Distinct logical elements have ordered physical positions, even at a reduced stride.
    pub proof fn ordered_positions(&self, left: int, right: int)
        requires self.valid(), 0 <= left < right <= self.logical_length(),
        ensures
            0 <= self.logical_index(left) < self.logical_index(right),
            self.logical_index(self.logical_length() as int) == self.physical_length(),
    {
        let stride = slot_stride(self.shift());
        assert(1 <= stride);
        assert(1 <= (left + 1) * stride < (right + 1) * stride) by (nonlinear_arith)
            requires 1 <= stride, 0 <= left < right;
    }

    /// The exact slot stride and extent selected by the constructor.
    pub open spec fn configured_for(&self, length: usize, logical_indexing: bool, pad128: bool) -> bool {
        &&& self.valid()
        &&& self.logical_length() == length
        &&& self.uses_logical_indices() == logical_indexing
        &&& 1 <= self.shift() <= requested_shift(pad128)
        &&& self.physical_length() == physical_index(length as int, self.shift())
        &&& self.physical_length() <= i32::MAX as usize
        &&& self.shift() < requested_shift(pad128)
            ==> physical_index(length as int, (self.shift() + 1) as u8) > i32::MAX
    }

    /// Whether this physical position belongs to a logical element.
    pub open spec fn element_position(&self, physical: int) -> bool {
        exists|index: int| 0 <= index < self.logical_length()
            && #[trigger] self.logical_index(index) == physical
    }

    /// Resolves an index in the configured index space.
    pub open spec fn resolve(&self, index: usize) -> Option<int> {
        if self.uses_logical_indices() {
            if index < self.logical_length() { Some(self.logical_index(index as int)) } else { None }
        } else {
            if index < self.physical_length() { Some(index as int) } else { None }
        }
    }

    /// Chooses the largest allowed stride for which the padded length fits in i32.
    pub(crate) fn new(length: usize, logical_indexing: bool, pad128: bool) -> (layout: Self)
        requires length <= (i32::MAX as usize) / 2,
        ensures layout.configured_for(length, logical_indexing, pad128),
    {
        assert!(length <= i32::MAX as usize, "length {length} is too large to pad");
        let mut shift = if pad128 { 4u8 } else { 3u8 };
        let ghost max_shift = shift;
        let mut padded = shift_index(length, shift);
        while padded > i32::MAX as u64
            invariant
                1 <= shift <= max_shift,
                max_shift == requested_shift(pad128),
                length <= (i32::MAX as usize) / 2,
                padded == physical_index(length as int, shift),
                shift < max_shift ==> physical_index(length as int, (shift + 1) as u8) > i32::MAX,
            decreases shift,
        {
            assert!(shift > 1, "length {length} is too large to pad");
            shift -= 1;
            padded = shift_index(length, shift);
        }
        let physical_length = padded as usize;
        let pow2 = length > 0 && (length & (length - 1)) == 0;
        Self { length, physical_length, stride_shift: shift, pow2, logical_indexing }
    }

    #[inline]
    pub(crate) fn len(&self) -> (length: usize)
        ensures length == self.logical_length(), self.valid() ==> length <= i32::MAX as usize,
        opens_invariants none
    no_unwind
    {
        self.length
    }

    #[inline]
    pub(crate) fn physical_len(&self) -> (length: usize)
        ensures length == self.physical_length(),
        opens_invariants none
    no_unwind
    {
        self.physical_length
    }

    #[inline]
    pub(crate) fn logical_indexing(&self) -> (is_logical: bool)
        ensures is_logical == self.uses_logical_indices(),
        opens_invariants none
    no_unwind
    {
        self.logical_indexing
    }

    #[inline]
    pub(crate) fn logical_slot(&self, index: usize) -> (slot: usize)
        requires self.valid(), index < self.logical_length(),
        ensures slot == self.logical_index(index as int), slot < self.physical_length(),
        opens_invariants none
    no_unwind
    {
        let slot = shift_index(index, self.stride_shift);
        proof {
            let stride = slot_stride(self.stride_shift);
            assert(0 < stride);
            assert((index as int + 1) * stride < (self.length as int + 1) * stride) by (nonlinear_arith)
                requires 0 < stride, index < self.length;
        }
        slot as usize
    }

    #[inline]
    pub(crate) fn slot(&self, index: usize) -> (slot: Option<usize>)
        requires self.valid(),
        ensures slot matches Some(i) ==> i < self.physical_length(),
            (match slot { Some(i) => Some(i as int), None => None }) == self.resolve(index),
        opens_invariants none
    no_unwind
    {
        if self.logical_indexing {
            if index >= self.length {
                return None;
            }
            return Some(self.logical_slot(index));
        }
        if index >= self.physical_length {
            return None;
        }
        Some(index)
    }

    /// Maps a raw counter or hash onto a logical element's physical slot.
    #[inline]
    pub(crate) fn slot_for_raw(&self, raw: i64) -> (slot: Option<usize>)
        requires self.valid(),
        ensures
            slot.is_none() == (self.logical_length() == 0),
            self.logical_length() > 0 ==> {
                let index = raw_index(raw, self.logical_length());
                &&& 0 <= index < self.logical_length()
                &&& slot.is_some()
                &&& slot.unwrap() == self.logical_index(index)
                &&& slot.unwrap() < self.physical_length()
            },
        opens_invariants none
    no_unwind
    {
        if self.length == 0 {
            return None;
        }
        let logical = if self.pow2 {
            let mask = self.length as i64 - 1;
            let index = raw & mask;
            proof {
                assert(0 <= (raw & mask) <= mask) by (bit_vector) requires 0 <= mask;
            }
            index as usize
        } else {
            let low = (raw << 32) >> 32;
            proof {
                assert(i32::MIN as i64 <= (raw << 32) >> 32 <= i32::MAX as i64) by (bit_vector);
            }
            let truncated = low as i32;
            let length = self.length as i32;
            let remainder = truncated % length;
            let index = if remainder < 0 { remainder + length } else { remainder };
            proof { euclidean_remainder(truncated as int, length as int, remainder as int, index as int); }
            index as usize
        };
        Some(self.logical_slot(logical))
    }
}

pub open spec fn uses_mask(length: usize) -> bool {
    length > 0 && (length & ((length - 1) as usize)) == 0
}

pub open spec fn raw_index(raw: i64, length: usize) -> int
    recommends length > 0,
{
    if uses_mask(length) {
        (raw & ((length - 1) as i64)) as int
    } else {
        (((raw << 32) >> 32) as int) % (length as int)
    }
}

pub open spec fn requested_shift(pad128: bool) -> u8 {
    if pad128 { 4 } else { 3 }
}

pub open spec fn slot_stride(shift: u8) -> int {
    if shift == 1 { 2 } else if shift == 2 { 4 } else if shift == 3 { 8 } else { 16 }
}

pub open spec fn physical_index(index: int, shift: u8) -> int {
    (index + 1) * slot_stride(shift) - 1
}

#[inline]
fn shift_index(index: usize, shift: u8) -> (slot: u64)
    requires index <= i32::MAX as usize, 1 <= shift <= 4,
    ensures slot == physical_index(index as int, shift),
    opens_invariants none
    no_unwind
{
    let first = index as u64 + 1;
    let shifted = first << shift;
    proof {
        reveal_with_fuel(vstd::arithmetic::power::pow, 5);
        if shift == 1 {
            assert(pow2(1) == 2) by (compute);
        } else if shift == 2 {
            assert(pow2(2) == 4) by (compute);
        } else if shift == 3 {
            assert(pow2(3) == 8) by (compute);
        } else {
            assert(pow2(4) == 16) by (compute);
        }
        assert(first as int * pow2(shift as nat) <= u64::MAX) by (nonlinear_arith)
            requires first <= 0x80000000u64, pow2(shift as nat) <= 16;
        lemma_u64_shl_is_mul(first, shift as u64);
        assert(first as int * slot_stride(shift) >= 2) by (nonlinear_arith)
            requires first >= 1, slot_stride(shift) >= 2;
    }
    shifted - 1
}

} // verus!
