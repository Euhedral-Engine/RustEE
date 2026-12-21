//! Packed availability rows and snapshot indices.

use super::FIRST_EPOCH;

pub(super) struct Encoding {
    capacity: u64,
    record_bits: u32,
}

impl Encoding {
    pub(super) fn new(capacity: u32) -> Self {
        let full = u64::from(capacity) * 2 + 1;
        let record_bits = 64 - full.leading_zeros();
        let count_bits = 32 - capacity.leading_zeros();
        let record_bits = if record_bits + count_bits <= 64 {
            record_bits
        } else {
            0
        };
        Self {
            capacity: u64::from(capacity),
            record_bits,
        }
    }

    pub(super) fn pack(&self, available: u32, id: usize) -> u64 {
        let row = self.capacity - u64::from(available);
        if self.record_bits != 0 {
            let id = if id == FIRST_EPOCH {
                2 * self.capacity + 1
            } else {
                id as u64
            };
            (u64::from(available) << self.record_bits) | id
        } else {
            let special = if available == 0 {
                2 * row + 1
            } else {
                2 * row + 2
            };
            let id = if id == FIRST_EPOCH {
                special
            } else {
                id as u64
            };
            row * (row + 2) + id
        }
    }

    pub(super) fn unpack(&self, word: u64) -> (u32, usize) {
        if self.record_bits != 0 {
            let id = word & ((1 << self.record_bits) - 1);
            let id = if id == 2 * self.capacity + 1 {
                FIRST_EPOCH
            } else {
                id as usize
            };
            ((word >> self.record_bits) as u32, id)
        } else {
            let row = (word + 1).isqrt() - 1;
            let available = (self.capacity - row) as u32;
            let id = word - row * (row + 2);
            let special = if available == 0 {
                2 * row + 1
            } else {
                2 * row + 2
            };
            (
                available,
                if id == special {
                    FIRST_EPOCH
                } else {
                    id as usize
                },
            )
        }
    }

    pub(super) fn bound(&self, available: u32) -> usize {
        if available == 0 {
            2 * self.capacity as usize
        } else {
            (2 * (self.capacity - u64::from(available) + 1)) as usize
        }
    }
}
