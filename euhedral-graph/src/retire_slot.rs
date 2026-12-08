//! The slot a lane retirement fills.

use std::fmt;

use crate::sync::{AtomicU64, Ordering};

/// Set in the word once the callback arrived; the status is the low 32 bits.
const ARRIVED: u64 = 1 << 32;

/// Where a lane's retirement callback leaves its status ([`LaneControl::notify_retired`](crate::LaneControl)), and
/// where whoever waits for the retirement reads it: the callback stores one word and does nothing else, so nothing
/// polls.
///
/// A caller arms it once at a time. The callback makes no outside call, takes no lock and allocates nothing. Thread
/// safe.
pub struct RetireSlot {
    /// The arrived bit and the status as `u32`, stored together.
    word: AtomicU64,
}

impl RetireSlot {
    /// A slot no callback has filled.
    pub fn new() -> Self {
        Self {
            word: AtomicU64::new(0),
        }
    }

    /// The callback's one call: stores the status of the work before the retirement (0 for success) and marks the
    /// slot arrived.
    pub fn arrive(&self, status: i32) {
        self.word
            .store(ARRIVED | u64::from(status as u32), Ordering::Release);
    }

    /// Whether the callback arrived.
    pub fn arrived(&self) -> bool {
        self.word.load(Ordering::Acquire) & ARRIVED != 0
    }

    /// The status the callback stored, once it arrived.
    pub fn status(&self) -> Option<i32> {
        let word = self.word.load(Ordering::Acquire);
        (word & ARRIVED != 0).then_some(word as u32 as i32)
    }

    /// Readies the slot for another retirement, clearing the arrived flag and stored status.
    ///
    /// Caller must ensure no prior retirement callback is still pending on this slot (either the
    /// last one arrived and was settled, or none was ever armed) and no waiter is still reading
    /// [`arrived`](Self::arrived) or [`status`](Self::status) for the previous arrival: a late
    /// arrival from an earlier retirement would falsely mark the next one, and a live reader
    /// could miss the previous arrival. Thread safe.
    pub fn rearm(&self) {
        self.word.store(0, Ordering::Release);
    }
}

impl Default for RetireSlot {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for RetireSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetireSlot")
            .field("status", &self.status())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../tests/unit/retire_slot.rs"]
mod tests;
