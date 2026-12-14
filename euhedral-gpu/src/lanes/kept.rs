//! Values an owned submitter holds until a retirement is confirmed.
//!
//! Single-owner FIFO (`&mut self`, not thread safe). Values kept by recordings and shared-lane
//! runs live in [`hold`](super::hold).

use std::any::Any;

use euhedral_data_structures::queues::PlainQueue;

/// Single-owner queue of `(retirement_seq, value)` pairs released in order on confirmation.
pub struct Kept {
    values: PlainQueue<(u64, Box<dyn Any + Send>)>,
}

impl Default for Kept {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Kept {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Kept")
            .field("values", &self.values.size_long())
            .finish()
    }
}

impl Kept {
    /// Creates an empty retention queue.
    pub fn new() -> Self {
        Self {
            values: PlainQueue::new(16),
        }
    }

    /// Retains `value` until retirement sequence `seq` (or a higher sequence) is confirmed.
    pub fn push(&mut self, seq: u64, value: Box<dyn Any + Send>) {
        // An unbounded queue never refuses; if it did, the value would be dropped here rather than lost.
        let _ = self.values.offer((seq, value));
    }

    /// Drops every value kept for a retirement numbered `seq` or lower.
    pub fn release_through(&mut self, seq: u64) {
        self.values
            .drain_while(drop, |(kept_for, _)| *kept_for > seq, u64::MAX);
    }

    /// Drops everything kept.
    pub fn clear(&mut self) {
        self.values.clear();
    }

    /// Returns the number of retained values currently queued.
    pub fn len(&self) -> usize {
        self.values.size_long() as usize
    }

    /// Returns `true` when no values are currently retained.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/kept.rs"]
mod tests;
