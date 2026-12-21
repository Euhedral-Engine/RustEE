// verus: proven
//! Mathematical boundaries and uniqueness of full-width availability rows.

use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) open spec fn row_start(row: int) -> int {
    row * (row + 2)
}

pub(in crate::pool::banked_lifo) open spec fn row_width(capacity: int, row: int) -> int {
    if row == capacity { 2 * row + 2 } else { 2 * row + 3 }
}

pub(in crate::pool::banked_lifo) open spec fn end(capacity: int) -> int {
    row_start(capacity) + row_width(capacity, capacity)
}

pub(in crate::pool::banked_lifo) proof fn advance(row: int)
    ensures row_start(row + 1) == row_start(row) + 2 * row + 3,
{
    assert((row + 1) * (row + 3) == row * (row + 2) + 2 * row + 3) by (nonlinear_arith);
}

pub(in crate::pool::banked_lifo) proof fn increasing(lower: int, upper: int)
    requires 0 <= lower < upper,
    ensures row_start(lower) < row_start(upper),
{
    assert(row_start(lower) < row_start(upper)) by (nonlinear_arith)
        requires 0 <= lower < upper,;
}

pub(in crate::pool::banked_lifo) proof fn representable(row: int)
    requires 0 <= row <= u32::MAX,
    ensures 0 <= row_start(row) <= u64::MAX,
{
    if row < u32::MAX {
        increasing(row, u32::MAX as int);
    }
    assert(row_start(u32::MAX as int) == u64::MAX);
    assert(row_start(row) >= 0) by (nonlinear_arith)
        requires 0 <= row,;
}

pub(in crate::pool::banked_lifo) proof fn fits(capacity: int, row: int, id: int)
    requires
        0 <= row <= capacity < u32::MAX,
        0 <= id < row_width(capacity, row),
    ensures
        row_start(row) + id < end(capacity) < u64::MAX,
        row_start(row) + id < row_start(row + 1),
{
    advance(row);
    advance(capacity);
    representable(capacity + 1);
    if row < capacity {
        if row + 1 < capacity {
            increasing(row + 1, capacity);
        }
        assert(row_start(row + 1) <= row_start(capacity));
    }
}

/// Each valid word has exactly one availability row and one index within that row.
pub(in crate::pool::banked_lifo) proof fn unique(capacity: int, left: int, left_id: int, right: int, right_id: int)
    requires
        0 <= left <= capacity < u32::MAX,
        0 <= right <= capacity,
        0 <= left_id < row_width(capacity, left),
        0 <= right_id < row_width(capacity, right),
        row_start(left) + left_id == row_start(right) + right_id,
    ensures
        left == right,
        left_id == right_id,
{
    fits(capacity, left, left_id);
    fits(capacity, right, right_id);
    if left < right {
        if left + 1 < right {
            increasing(left + 1, right);
        }
        assert(row_start(left + 1) <= row_start(right));
    }
    if right < left {
        if right + 1 < left {
            increasing(right + 1, left);
        }
        assert(row_start(right + 1) <= row_start(left));
    }
}

} // verus!
