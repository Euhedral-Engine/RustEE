use euhedral_data_structures::atomics::CachePadded;

#[cfg(loom)]
use loom::sync::atomic::{AtomicI64, Ordering};
#[cfg(not(loom))]
use std::sync::atomic::{AtomicI64, Ordering};

/// The sign bit of the count: set once the source is closed to offers.
const CLOSED: i64 = i64::MIN;

/// Offers that entered and frames still queued, in one signed count. Closed is the sign bit, set for good: a
/// closed count is `i64::MIN` plus the entries not yet left, which cannot climb back to positive.
pub(super) struct Entries(CachePadded<AtomicI64>);

impl Entries {
    pub(super) fn new() -> Self {
        Self(CachePadded::new(AtomicI64::new(0)))
    }

    /// Counts an offer in. `false` when the source is closed; that entry is not undone.
    #[inline]
    pub(super) fn enter(&self) -> bool {
        self.0.fetch_add(1, Ordering::AcqRel) >= 0
    }

    /// Counts `frames` out: removed from the queue, or never queued.
    #[inline]
    pub(super) fn leave(&self, frames: u64) {
        if frames > 0 {
            self.0.fetch_sub(frames as i64, Ordering::AcqRel);
        }
    }

    /// Closes the source whatever has entered.
    pub(super) fn close(&self) {
        self.0.fetch_or(CLOSED, Ordering::SeqCst);
    }

    /// Closes the source if nothing has entered and not left; `false` when an offer is in or the source is closed.
    pub(super) fn close_if_empty(&self) -> bool {
        self.0
            .compare_exchange(0, CLOSED, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    #[inline]
    pub(super) fn is_closed(&self) -> bool {
        self.0.load(Ordering::Acquire) < 0
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/ingest/queue/entries.rs"]
mod tests;
