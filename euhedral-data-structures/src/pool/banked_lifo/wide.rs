// verus: proven
//! Full-width availability-row packing.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::trusted::wide_model::{advance, end, fits, representable, row_start, row_width};

verus! {

fn start(row: u64) -> (start: u64)
    requires row <= u32::MAX,
    ensures start == row_start(row as int),
    opens_invariants none
    no_unwind
{
    proof { representable(row as int); }
    row * (row + 2)
}

#[inline]
pub(super) fn pack(_capacity: u64, row: u64, id: u64) -> (word: u64)
    requires
        row <= _capacity < u32::MAX,
        id < row_width(_capacity as int, row as int),
    ensures
        word == row_start(row as int) + id,
        word < end(_capacity as int) < u64::MAX,
    opens_invariants none
    no_unwind
{
    proof { fits(_capacity as int, row as int, id as int); }
    start(row) + id
}

#[inline]
pub(super) fn unpack(capacity: u64, word: u64) -> (decoded: (u64, u64))
    requires
        capacity < u32::MAX,
        word < end(capacity as int),
    ensures
        decoded.0 <= capacity,
        decoded.1 < row_width(capacity as int, decoded.0 as int),
        word == row_start(decoded.0 as int) + decoded.1,
    opens_invariants none
    no_unwind
{
    let mut lower = 0u64;
    let mut upper = capacity + 1;
    proof { advance(capacity as int); }
    while upper - lower > 1
        invariant
            lower < upper <= capacity + 1,
            capacity < u32::MAX,
            word < end(capacity as int),
            row_start(lower as int) <= word < row_start(upper as int),
        decreases upper - lower,
    {
        let middle = lower + (upper - lower) / 2;
        let first = start(middle);
        if word < first {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    proof { advance(lower as int); }
    (lower, word - start(lower))
}

} // verus!
