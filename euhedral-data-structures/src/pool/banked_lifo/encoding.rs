// verus: proven
//! Packed availability rows and snapshot indices.

use vstd::prelude::*;

use super::word::cursor;

use super::wide;

verus! {

pub(super) const FIRST_EPOCH: usize = usize::MAX - 1;
pub(super) const COMPACT_LIMIT: u32 = i32::MAX as u32;

pub(super) struct Encoding {
    pub(super) capacity: u32,
}

impl Encoding {
    pub(super) fn new(capacity: u32) -> (encoding: Self)
        requires
            capacity < u32::MAX,
            2 * (capacity as int) + 1 < usize::MAX,
        ensures
            encoding.capacity() == capacity,
            encoding.wf(),
        opens_invariants none
        no_unwind
    {
        Self { capacity }
    }

    #[inline]
    pub(super) fn pack(&self, available: u32, id: usize) -> (word: u64)
        requires self.wf(), self.valid(available, id),
        ensures
            word == self.word(available, id),
            word < u64::MAX,
        opens_invariants none
        no_unwind
    {
        let capacity = self.capacity as u64;
        let row = capacity - available as u64;
        if self.capacity <= COMPACT_LIMIT {
            let raw = if id == FIRST_EPOCH { 2 * capacity + 1 } else { id as u64 };
            let word = cursor(raw as u32, available);
            proof {
                assert(word < u64::MAX) by (bit_vector)
                    requires (word >> 32) as u32 == available, available <= 0x7fff_ffffu32,;
            }
            word
        } else {
            let raw = if id != FIRST_EPOCH {
                id as u64
            } else if available == 0 {
                2 * row + 1
            } else {
                2 * row + 2
            };
            wide::pack(capacity, row, raw)
        }
    }

    #[inline]
    pub(super) fn unpack(&self, word: u64) -> (decoded: (u32, usize))
        requires
            self.wf(),
            self.valid_word(word),
        ensures
            self.valid(decoded.0, decoded.1),
            word == self.word(decoded.0, decoded.1),
        opens_invariants none
        no_unwind
    {
        let ghost expected = choose|p: (u32, usize)| self.valid(p.0, p.1)
            && #[trigger] self.word(p.0, p.1) == word;
        if self.capacity <= COMPACT_LIMIT {
            let raw = word as u32;
            let available = (word >> 32) as u32;
            let id = if raw as u64 == 2 * self.capacity as u64 + 1 {
                FIRST_EPOCH
            } else {
                raw as usize
            };
            proof {
                self.compact_split(expected.0, expected.1, word);
                assert(id == expected.1);
            }
            (available, id)
        } else {
            proof {
                self.wide_bounds(expected.0, expected.1);
            }
            let (row, raw) = wide::unpack(self.capacity as u64, word);
            let available = (self.capacity as u64 - row) as u32;
            let special = if available == 0 { 2 * row + 1 } else { 2 * row + 2 };
            let id = if raw == special { FIRST_EPOCH } else { raw as usize };
            proof {
                self.wide_equal(expected.0, expected.1, row, raw, word);
                assert(id == expected.1);
            }
            (available, id)
        }
    }

    #[inline]
    pub(super) fn bound(&self, available: u32) -> (bound: usize)
        requires self.wf(), available <= self.capacity(),
        ensures bound == self.physical_bound(available),
        opens_invariants none
        no_unwind
    {
        let capacity = self.capacity as u64;
        if available == 0 {
            (2 * capacity) as usize
        } else {
            (2 * (capacity - available as u64 + 1)) as usize
        }
    }
}

} // verus!
