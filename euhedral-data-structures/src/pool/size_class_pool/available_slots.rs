//! Exact admission and lock-free checkout of reusable slots.

use std::sync::atomic::{AtomicU64, Ordering};

use crate::atomics::CachePadded;

use bits::{low_bits, take_low_bit};
use credits::Credits;

mod bits;
mod credits;

const WORD_SHIFT: u32 = 6;
const WORD_MASK: u32 = 63;

pub(super) struct AvailableSlots {
    credits: CachePadded<Credits>,
    words: Box<[AtomicU64]>,
}

impl AvailableSlots {
    pub(super) fn new(capacity: u32) -> Self {
        let word_count = (capacity as usize).div_ceil(64);
        let tail_bits = capacity & WORD_MASK;
        let mut words = Vec::with_capacity(word_count);
        for _ in 0..word_count {
            words.push(AtomicU64::new(u64::MAX));
        }
        if tail_bits != 0 {
            *words[word_count - 1].get_mut() = low_bits(tail_bits);
        }
        Self {
            credits: CachePadded::new(Credits::new(capacity)),
            words: words.into_boxed_slice(),
        }
    }

    #[inline]
    pub(super) fn acquire(&self) -> Option<u32> {
        let available = self.reserve();
        if available == 0 {
            return None;
        }
        Some(self.claim_reserved(available))
    }

    #[inline]
    fn reserve(&self) -> u32 {
        self.credits.reserve()
    }

    #[inline]
    fn claim_reserved(&self, available: u32) -> u32 {
        if let Some(first) = self.words.first()
            && let Some(bit) = Self::claim_bit(first, first.load(Ordering::Relaxed))
        {
            return bit;
        }
        self.scan_reserved(available)
    }

    #[cold]
    fn scan_reserved(&self, available: u32) -> u32 {
        // Start near the end of an occupied prefix, then visit the rest.
        let start = (self.words.len() - (available as usize).div_ceil(64)).max(1);
        let words = self.words.iter().enumerate().skip(1);
        for (index, word) in words.clone().skip(start - 1).chain(words.take(start - 1)) {
            if let Some(bit) = Self::claim_bit(word, word.load(Ordering::Relaxed)) {
                return (index as u32) << WORD_SHIFT | bit;
            }
        }
        self.claim_reserved_after_miss()
    }

    #[cold]
    fn claim_reserved_after_miss(&self) -> u32 {
        // A credit guarantees a free bit. RMW sampling sees a stable bit even if the first sweep
        // read stale words or the bit was published by a return that has yet to credit the count.
        loop {
            for (index, word) in self.words.iter().enumerate() {
                if let Some(bit) = Self::claim_bit(word, word.fetch_or(0, Ordering::Relaxed)) {
                    return (index as u32) << WORD_SHIFT | bit;
                }
            }
        }
    }

    #[inline]
    fn claim_bit(word: &AtomicU64, mut bits: u64) -> Option<u32> {
        loop {
            if bits == 0 {
                return None;
            }
            let (bit, next) = take_low_bit(bits);
            // Acquire the physical slot from the RMW chain that last returned it.
            match word.compare_exchange(bits, next, Ordering::AcqRel, Ordering::Relaxed) {
                Ok(_) => return Some(bit),
                Err(actual) => bits = actual,
            }
        }
    }

    #[inline]
    pub(super) fn release(&self, idx: u32) {
        let word = &self.words[(idx >> WORD_SHIFT) as usize];
        let mask = 1u64 << (idx & WORD_MASK);
        // Publish the slot before making its credit available to another reserver.
        word.fetch_or(mask, Ordering::Release);
        self.credits.return_credit();
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/pool/size_class_pool/available_slots.rs"]
mod tests;
