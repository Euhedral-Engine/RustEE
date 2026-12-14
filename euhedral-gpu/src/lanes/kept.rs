//! Values an owned submitter holds until a retirement is confirmed.
//!
//! Single-owner FIFO (`&mut self`, not thread safe). Values kept by recordings and shared-lane
//! runs live in [`hold`](super::hold).

use std::any::Any;

use euhedral_data_structures::queues::PlainQueue;

/// Single-owner queue of `(retirement_seq, value)` pairs released in order on confirmation.
pub(crate) struct Kept {
    values: PlainQueue<(u64, Box<dyn Any + Send>)>,
}

impl Default for Kept {
    fn default() -> Self {
        Self {
            values: PlainQueue::new(16),
        }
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
    pub(crate) fn push(&mut self, seq: u64, value: Box<dyn Any + Send>) {
        // An unbounded queue never refuses; if it did, the value would be dropped here rather than lost.
        let _ = self.values.offer((seq, value));
    }

    /// Drops every value kept for a retirement numbered `seq` or lower.
    pub(crate) fn release_through(&mut self, seq: u64) {
        self.values
            .drain_while(drop, |(kept_for, _)| *kept_for > seq, u64::MAX);
    }

    /// Drops everything kept.
    #[cfg_attr(
        not(feature = "cuda"),
        allow(dead_code, reason = "used by the CUDA stream's drop")
    )]
    pub(crate) fn clear(&mut self) {
        self.values.clear();
    }
}

#[cfg(test)]
#[path = "../../tests/unit/kept.rs"]
mod tests;
