//! Reusable metadata IDs with a bounded prefix search.

use std::sync::atomic::AtomicU64;

use super::{StorageError, allocate};

mod word;

use word::FreeWord;

const _: () = assert!(size_of::<FreeWord>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<FreeWord>() == align_of::<AtomicU64>());

pub(super) struct FreeIds {
    words: Vec<FreeWord>,
}

impl FreeIds {
    pub(super) fn new(capacity: usize) -> Result<Self, StorageError> {
        Ok(Self {
            words: allocate(capacity.div_ceil(64), |i| {
                FreeWord::new(u64::MAX >> (64 - (capacity - i * 64).min(64)))
            })?,
        })
    }

    pub(super) fn take_below(&self, bound: usize) -> Option<usize> {
        for (index, word) in self.words[..bound.div_ceil(64)].iter().enumerate() {
            let mask = u64::MAX >> (64 - (bound - index * 64).min(64));
            let mut current = word.read();
            loop {
                let options = current & mask;
                if options == 0 {
                    current = word.sample();
                    if current & mask == 0 {
                        break;
                    }
                    continue;
                }
                let bit = options.trailing_zeros();
                match word.claim(current, bit) {
                    Ok(_) => return Some(index * 64 + bit as usize),
                    Err(actual) => current = actual,
                }
            }
        }
        None
    }

    pub(super) fn release(&self, index: usize) {
        let bit = (index & 63) as u32;
        let before = self.words[index / 64].release(bit);
        debug_assert_eq!(before & (1u64 << bit), 0);
    }
}
