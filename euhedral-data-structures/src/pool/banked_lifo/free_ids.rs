//! Reusable metadata IDs with a bounded prefix search.

use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering::{AcqRel, Relaxed, Release};

use super::{StorageError, allocate};

pub(super) struct FreeIds {
    words: Vec<AtomicU64>,
}

impl FreeIds {
    pub(super) fn new(capacity: usize) -> Result<Self, StorageError> {
        Ok(Self {
            words: allocate(capacity.div_ceil(64), |i| {
                AtomicU64::new(u64::MAX >> (64 - (capacity - i * 64).min(64)))
            })?,
        })
    }

    pub(super) fn take_below(&self, bound: usize) -> Option<usize> {
        for (index, word) in self.words[..bound.div_ceil(64)].iter().enumerate() {
            let mask = u64::MAX >> (64 - (bound - index * 64).min(64));
            let mut current = word.load(Relaxed);
            loop {
                let options = current & mask;
                if options == 0 {
                    current = word.fetch_or(0, Relaxed);
                    if current & mask == 0 {
                        break;
                    }
                    continue;
                }
                let bit = options.trailing_zeros();
                match word.compare_exchange(current, current & !(1u64 << bit), AcqRel, Relaxed) {
                    Ok(_) => return Some(index * 64 + bit as usize),
                    Err(actual) => current = actual,
                }
            }
        }
        None
    }

    pub(super) fn release(&self, index: usize) {
        let bit = 1u64 << (index & 63);
        let before = self.words[index / 64].fetch_or(bit, Release);
        debug_assert_eq!(before & bit, 0);
    }
}
