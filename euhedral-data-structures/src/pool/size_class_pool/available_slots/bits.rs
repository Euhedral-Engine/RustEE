// verus: proven
//! Bit selection and tail initialization for available slots.

#[cfg(verus_keep_ghost)]
use super::credits::axiom_u64_trailing_zeros;
use vstd::prelude::*;

verus! {

pub(super) open spec fn has_bit(word: u64, bit: u32) -> bool {
    (word >> bit as u64) & 1 == 1
}

/// Builds a free word with exactly its low `count` slots available.
#[inline]
pub(super) fn low_bits(count: u32) -> (bits: u64)
    requires count < 64,
    ensures
        bits == ((1u64 << count as u64) - 1) as u64,
        forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(bits, bit) <==> bit < count),
    opens_invariants none
    no_unwind
{
    let high = 1u64 << count;
    proof {
        assert(high != 0) by (bit_vector)
            requires high == 1u64 << count as u64, count < 64;
    }
    let bits = high - 1;
    proof {
        assert forall|bit: u32| bit < 64 implies (#[trigger] has_bit(bits, bit) <==> bit < count) by {
            assert(has_bit(bits, bit) <==> bit < count) by (bit_vector)
                requires count < 64, bit < 64, bits == ((1u64 << count as u64) - 1) as u64;
        }
    }
    bits
}

/// Selects the least free slot in a nonempty word and clears its bit.
#[inline]
pub(in crate::pool::size_class_pool::available_slots) fn take_low_bit(bits: u64) -> (selected: (u32, u64))
    requires bits != 0,
    ensures
        selected.0 < 64,
        has_bit(bits, selected.0),
        !has_bit(selected.1, selected.0),
        selected.1 == bits & !(1u64 << selected.0 as u64),
        forall|other: u32| other < selected.0 ==> !(#[trigger] has_bit(bits, other)),
        forall|other: u32| other < 64 && other != selected.0
            ==> #[trigger] has_bit(selected.1, other) == has_bit(bits, other),
{
    let bit = bits.trailing_zeros();
    proof {
        axiom_u64_trailing_zeros(bits);
    }
    let next = bits & !(1u64 << bit);
    proof {
        assert(!has_bit(next, bit)) by (bit_vector)
            requires next == bits & !(1u64 << bit as u64), bit < 64;
        assert forall|other: u32| other < 64 && other != bit
            implies #[trigger] has_bit(next, other) == has_bit(bits, other) by {
            assert(has_bit(next, other) == has_bit(bits, other)) by (bit_vector)
                requires next == bits & !(1u64 << bit as u64), bit < 64, other < 64, other != bit;
        }
        assert forall|other: u32| other < bit implies !(#[trigger] has_bit(bits, other)) by {
            assert((bits >> other as u64) & 1u64 == 0u64);
        }
    }
    (bit, next)
}

} // verus!
