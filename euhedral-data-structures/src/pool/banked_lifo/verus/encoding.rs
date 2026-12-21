// verus: proven
//! Valid packed head states.

use vstd::prelude::*;

use super::super::encoding::{COMPACT_LIMIT, Encoding, FIRST_EPOCH};
use super::wide_model::{end, fits, row_start, row_width, unique};

verus! {

impl Encoding {
    pub(in crate::pool::banked_lifo) open spec fn capacity(&self) -> u32 {
        self.capacity
    }

    pub(in crate::pool::banked_lifo) open spec fn wf(&self) -> bool {
        self.capacity < u32::MAX && 2 * (self.capacity as int) + 1 < usize::MAX
    }

    pub(in crate::pool::banked_lifo) open spec fn row(&self, available: u32) -> int {
        self.capacity as int - available as int
    }

    pub(in crate::pool::banked_lifo) open spec fn physical_bound(&self, available: u32) -> int {
        if available == 0 { 2 * (self.capacity as int) } else { 2 * (self.row(available) + 1) }
    }

    pub(in crate::pool::banked_lifo) open spec fn valid(&self, available: u32, id: usize) -> bool {
        &&& available <= self.capacity
        &&& (id == FIRST_EPOCH || (id as int) < self.physical_bound(available)
            || (available == 0 && id as int == self.physical_bound(available)))
    }

    pub(in crate::pool::banked_lifo) open spec fn empty_id(&self) -> usize {
        (2 * (self.capacity as int)) as usize
    }

    pub(in crate::pool::banked_lifo) open spec fn record_id(&self, id: usize) -> bool {
        (id as int) < 2 * (self.capacity as int) && id != FIRST_EPOCH
    }

    pub(in crate::pool::banked_lifo) proof fn same_word(
        &self, left: (u32, usize), right: (u32, usize),
    )
        requires
            self.wf(), self.valid(left.0, left.1), self.valid(right.0, right.1),
            self.word(left.0, left.1) == self.word(right.0, right.1),
        ensures left == right,
    {
        let word = self.word(left.0, left.1);
        if self.capacity <= COMPACT_LIMIT {
            self.compact_split(left.0, left.1, word);
            self.compact_split(right.0, right.1, word);
        } else {
            self.wide_bounds(right.0, right.1);
            self.wide_equal(left.0, left.1, self.row(right.0) as u64, self.raw(right.0, right.1) as u64, word);
            self.wide_equal(right.0, right.1, self.row(right.0) as u64, self.raw(right.0, right.1) as u64, word);
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn raw(&self, available: u32, id: usize) -> int {
        if id != FIRST_EPOCH {
            id as int
        } else if self.capacity <= COMPACT_LIMIT || available == 0 {
            2 * (self.capacity as int) + 1
        } else {
            self.physical_bound(available)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn word(&self, available: u32, id: usize) -> u64 {
        let raw = self.raw(available, id);
        if self.capacity <= COMPACT_LIMIT {
            ((available as u64) << 32) | raw as u64
        } else {
            (row_start(self.row(available)) + raw) as u64
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn valid_word(&self, word: u64) -> bool {
        exists|p: (u32, usize)| self.valid(p.0, p.1) && #[trigger] self.word(p.0, p.1) == word
    }

    pub(in crate::pool::banked_lifo) proof fn compact_split(&self, available: u32, id: usize, word: u64)
        requires
            self.wf(),
            self.valid(available, id),
            self.capacity <= COMPACT_LIMIT,
            word == self.word(available, id),
        ensures
            (word >> 32) as u32 == available,
            word as u32 as int == self.raw(available, id),
            self.raw(available, id) == 2 * (self.capacity as int) + 1 <==> id == FIRST_EPOCH,
    {
        let raw = self.raw(available, id) as u64;
        assert(raw <= u32::MAX);
        assert((word >> 32) as u32 == available) by (bit_vector)
            requires word == ((available as u64) << 32) | raw, raw <= u32::MAX as u64,;
        assert(word as u32 as u64 == raw) by (bit_vector)
            requires word == ((available as u64) << 32) | raw, raw <= u32::MAX as u64,;
    }

    pub(in crate::pool::banked_lifo) proof fn wide_bounds(&self, available: u32, id: usize)
        requires
            self.wf(),
            self.valid(available, id),
            self.capacity > COMPACT_LIMIT,
        ensures
            self.word(available, id) == row_start(self.row(available)) + self.raw(available, id),
            self.word(available, id) < end(self.capacity as int),
            self.raw(available, id) < row_width(self.capacity as int, self.row(available)),
    {
        fits(self.capacity as int, self.row(available), self.raw(available, id));
    }

    pub(in crate::pool::banked_lifo) proof fn wide_equal(&self, available: u32, id: usize, row: u64, raw: u64, word: u64)
        requires
            self.wf(),
            self.valid(available, id),
            self.capacity > COMPACT_LIMIT,
            row <= self.capacity,
            raw < row_width(self.capacity as int, row as int),
            word == self.word(available, id),
            word == row_start(row as int) + raw,
        ensures
            row == self.row(available),
            raw == self.raw(available, id),
            (if available == 0 { raw == 2 * (row as int) + 1 } else { raw == 2 * (row as int) + 2 })
                <==> id == FIRST_EPOCH,
    {
        self.wide_bounds(available, id);
        unique(self.capacity as int, self.row(available), self.raw(available, id), row as int, raw as int);
    }
}

} // verus!
