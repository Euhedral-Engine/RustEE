use super::CachePadded;

use std::cell::Cell;
use std::sync::atomic::{AtomicI64, Ordering};

/// The sign bit of the count: set once the count is closed.
const CLOSED: i64 = i64::MIN;

/// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
/// count was open; [`leave`](Self::leave) takes entries off. Once closed it stays closed;
/// [`count`](Self::count) still reports the entries not yet left.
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

    /// Takes `entries` off the count: at most the entries in. Leaving more turns an open count negative, so it reads
    /// as closed, and wraps a closed one open again.
    #[inline]
    pub fn leave(&self, entries: u64) {
        if entries > 0 {
            let before = self.0.fetch_sub(entries as i64, Ordering::AcqRel);
            debug_assert!(
                (before & i64::MAX) as u64 >= entries,
                "left more entries than entered"
            );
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

/// Leaves a [`ClosableCount`] for the entries it holds, once, when dropped: also when the holder unwinds. Add
/// entries as they are taken, so a panic in between still leaves them.
pub struct Leaving<'a> {
    count: &'a ClosableCount,
    entries: Cell<u64>,
}

impl<'a> Leaving<'a> {
    /// Holds no entries yet.
    pub fn new(count: &'a ClosableCount) -> Self {
        Self {
            count,
            entries: Cell::new(0),
        }
    }

    /// Holds `entries` more.
    #[inline]
    pub fn add(&self, entries: u64) {
        self.entries.set(self.entries.get() + entries);
    }

    /// The entries held and not yet left.
    #[inline]
    pub fn held(&self) -> u64 {
        self.entries.get()
    }

    /// Leaves the held entries now and holds none, so the drop leaves nothing more.
    #[inline]
    pub fn leave_now(&self) {
        self.count.leave(self.entries.replace(0));
    }

    /// Holds none: the held entries stay in the count.
    #[inline]
    pub fn keep(&self) {
        self.entries.set(0);
    }
}

impl Drop for Leaving<'_> {
    fn drop(&mut self) {
        self.leave_now();
    }
}
