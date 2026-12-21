// verus: proven
//! Head words and progression within one stamp range.

use vstd::prelude::*;

verus! {

pub const MAX_READERS: u64 = 0x7fff_ffff_ffff_ffff;
pub(super) const CLOSED: u64 = MAX_READERS + 1;

pub(in crate::pool) const END: u32 = u32::MAX;

pub(super) const COHORT: u32 = u32::MAX;

pub(super) const INIT: u32 = END - 1;

pub(super) const FROZEN: u32 = u32::MAX - 1;
pub(super) const UNINITIALIZED: u64 = u64::MAX;

#[inline]
pub(super) fn cursor(slot: u32, tag: u32) -> (word: u64)
    ensures
        word == ((tag as u64) << 32) | slot as u64,
        word as u32 == slot,
        (word >> 32) as u32 == tag,
    opens_invariants none
    no_unwind
{
    let word = ((tag as u64) << 32) | slot as u64;
    proof {
        assert(word as u32 == slot) by (bit_vector)
            requires word == ((tag as u64) << 32) | slot as u64,;
        assert((word >> 32) as u32 == tag) by (bit_vector)
            requires word == ((tag as u64) << 32) | slot as u64,;
    }
    word
}

#[inline]
pub(super) fn low_index(word: u64) -> (slot: u32)
    ensures slot == word as u32,
    opens_invariants none
    no_unwind
{
    let low = word & u32::MAX as u64;
    proof {
        assert(low <= u32::MAX as u64) by (bit_vector)
            requires low == word & 0xffff_ffffu64,;
        assert(low as u32 == word as u32) by (bit_vector)
            requires low == word & 0xffff_ffffu64,;
    }
    low as u32
}

#[inline]
pub(super) fn advance_tag(previous: u32) -> (next: u32)
    requires previous < FROZEN,
    ensures
        previous < next <= FROZEN,
        next == FROZEN <==> previous >= FROZEN - 2,
        next < FROZEN ==> next == previous + 2 && next & 1 == previous & 1,
    opens_invariants none
    no_unwind
{
    if previous >= FROZEN - 2 {
        FROZEN
    } else {
        let next = previous + 2;
        proof {
            assert(next & 1 == previous & 1) by (bit_vector)
                requires next == (previous + 2) as u32,;
        }
        next
    }
}

} // verus!
