use super::CachePadded;

use std::sync::atomic::{AtomicI64, Ordering};

/// The sign bit of the count: set once the count is closed.
const CLOSED: i64 = i64::MIN;

/// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
/// count was open; [`leave`](Self::leave) takes entries off. Closing sets the sign bit for good: a closed count is
/// `i64::MIN` plus the entries not yet left, so it cannot climb back to open.
pub struct ClosableCount(CachePadded<AtomicI64>);

impl ClosableCount {
    /// Creates an open count of zero.
    pub fn new() -> Self {
        Self(CachePadded::new(AtomicI64::new(0)))
    }

    /// Counts one entry in. `false` when the count is closed; that entry is not undone.
    #[inline]
    pub fn enter(&self) -> bool {
        self.0.fetch_add(1, Ordering::AcqRel) >= 0
    }

    /// Takes `entries` off the count.
    #[inline]
    pub fn leave(&self, entries: u64) {
        if entries > 0 {
            self.0.fetch_sub(entries as i64, Ordering::AcqRel);
        }
    }

    /// Closes the count whatever has entered.
    pub fn close(&self) {
        self.0.fetch_or(CLOSED, Ordering::SeqCst);
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    pub fn close_if_empty(&self) -> bool {
        self.0
            .compare_exchange(0, CLOSED, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// Whether the count is closed.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.0.load(Ordering::Acquire) < 0
    }

    /// The entries not yet left, whether or not the count is closed.
    #[inline]
    pub fn count(&self) -> u64 {
        (self.0.load(Ordering::SeqCst) & i64::MAX) as u64
    }
}

impl Default for ClosableCount {
    fn default() -> Self {
        Self::new()
    }
}
