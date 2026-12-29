// verus: proven
//! Sizing and counter arithmetic for the chunk reuse ring.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{
    capacity_fits, capacity_limit, cell_identity, counter, rounding_length, rounding_width,
    word_modulus, wrapping_distance,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::axiom_usize_leading_zeros;

verus! {

#[inline]
pub(super) fn ring_length(max: usize) -> (capacity: Option<usize>)
    ensures
        capacity.is_some() <==> capacity_fits(max),
        max == 0 ==> capacity == Some(0),
        max > 0 && capacity.is_some() ==> {
            &&& max <= capacity.unwrap()
            &&& exists|shift: nat| shift < usize::BITS && capacity.unwrap() == #[trigger] pow2(shift)
            &&& (capacity.unwrap() == 1 || capacity.unwrap() / 2 < max)
        },
{
    if max == 0 {
        proof { capacity_limit(); }
        return Some(0);
    }

    let below = max - 1;
    let leading = below.leading_zeros();
    proof { axiom_usize_leading_zeros(below); }
    let width = usize::BITS - leading;
    proof { rounding_width(below, width); }
    if width == usize::BITS {
        proof { capacity_limit(); }
        return None;
    }

    let length = 1usize << width;
    proof { rounding_length(below, width, length); }
    Some(length)
}

#[inline(always)]
pub(super) fn has_room(max: usize, tail: usize, head: usize) -> (room: bool)
    ensures room == (tail.wrapping_sub(head) < max),
    opens_invariants none
    no_unwind
{
    tail.wrapping_sub(head) < max
}

#[inline(always)]
pub(super) fn cell_index(position: usize, mask: usize) -> (cell: usize)
    ensures
        cell == position & mask,
        forall |logical: int, shift: nat| #![trigger counter(logical), pow2(shift)]
            position == counter(logical) && shift < usize::BITS && mask == pow2(shift) - 1
                ==> cell as int == logical % pow2(shift) as int && cell < pow2(shift),
    opens_invariants none
    no_unwind
{
    let cell = position & mask;
    proof {
        assert forall |logical: int, shift: nat| #![trigger counter(logical), pow2(shift)]
            position == counter(logical) && shift < usize::BITS && mask == pow2(shift) - 1
            implies cell as int == logical % pow2(shift) as int && cell < pow2(shift) by {
            cell_identity(logical, shift, mask);
        };
    }
    cell
}

#[inline(always)]
pub(super) fn observed_count(max: usize, tail: usize, head: usize) -> (estimate: Option<usize>)
    ensures
        estimate.is_some() == (tail.wrapping_sub(head) <= max),
        estimate.is_some() ==> estimate.unwrap() == tail.wrapping_sub(head),
        estimate.is_some() ==> estimate.unwrap() <= max,
        forall |logical_head: int, logical_tail: int|
            #![trigger counter(logical_head), counter(logical_tail)]
            head == counter(logical_head) && tail == counter(logical_tail)
                && 0 <= logical_tail - logical_head <= max
                ==> estimate == Some((logical_tail - logical_head) as usize),
    opens_invariants none
    no_unwind
{
    let count = tail.wrapping_sub(head);
    let estimate = if count <= max { Some(count) } else { None };
    proof {
        assert forall |logical_head: int, logical_tail: int|
            #![trigger counter(logical_head), counter(logical_tail)]
            head == counter(logical_head) && tail == counter(logical_tail)
                && 0 <= logical_tail - logical_head <= max
            implies estimate == Some((logical_tail - logical_head) as usize) by {
            assert(max < word_modulus());
            wrapping_distance(logical_head, logical_tail);
        };
    }
    estimate
}

} // verus!
