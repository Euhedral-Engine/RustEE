use std::fmt;

use super::loom::{AtomicUsize, Ordering};

/// High bit set once the counter stops accepting top-level admissions.
const CLOSED: usize = 1 << (usize::BITS - 1);

/// Result of retiring one unit from a [`DrainCount`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetireOutcome {
    /// No live unit was present; the counter state did not change.
    Empty,
    /// One live unit retired, and the counter has not drained.
    Live,
    /// The last live unit retired on a closed counter, completing the drain transition.
    Drained,
}

/// Lock-free live-unit counter with one-shot graceful drain and follow-up admission. Thread safe.
///
/// - [`admit`](Self::admit) increments the count only while open.
/// - [`admit_follow_up`](Self::admit_follow_up) increments the count while open or while closed
///   with at least one live unit, refusing once drained.
/// - [`close`](Self::close) closes top-level admission and returns `true` only when it closed an
///   open empty counter.
/// - [`retire`](Self::retire) decrements the count, returning [`RetireOutcome::Drained`] only
///   when the last live unit retires on a closed counter.
///
/// Across all concurrent [`close`](Self::close) and [`retire`](Self::retire) calls, at most one
/// call observes the drain transition (`close() == true` or `retire() == RetireOutcome::Drained`).
pub struct DrainCount {
    state: AtomicUsize,
}

impl DrainCount {
    /// Creates an open counter with zero live units.
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self {
            state: AtomicUsize::new(0),
        }
    }

    /// Creates an open counter with zero live units.
    #[cfg(loom)]
    pub fn new() -> Self {
        Self {
            state: AtomicUsize::new(0),
        }
    }

    /// Admits one unit while open. Returns `false` without changing state once closed or at
    /// capacity. Thread safe.
    #[inline]
    pub fn admit(&self) -> bool {
        let mut current = self.state.load(Ordering::Acquire);
        while current < CLOSED - 1 {
            match self.state.compare_exchange_weak(
                current,
                current + 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(now) => current = now,
            }
        }
        false
    }

    /// Admits one follow-up unit while open or while closed with at least one live unit. Returns
    /// `false` without changing state once drained or at capacity. Thread safe.
    #[inline]
    pub fn admit_follow_up(&self) -> bool {
        let mut current = self.state.load(Ordering::Acquire);
        while current != CLOSED && (current & !CLOSED) < CLOSED - 1 {
            match self.state.compare_exchange_weak(
                current,
                current + 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(now) => current = now,
            }
        }
        false
    }

    /// Retires one live unit.
    ///
    /// Returns [`RetireOutcome::Empty`] without changing state when no unit is live,
    /// [`RetireOutcome::Drained`] when this call retires the last live unit on a closed counter,
    /// and [`RetireOutcome::Live`] otherwise. Thread safe.
    #[must_use]
    #[inline]
    pub fn retire(&self) -> RetireOutcome {
        let mut current = self.state.load(Ordering::Acquire);
        while current & !CLOSED != 0 {
            match self.state.compare_exchange_weak(
                current,
                current - 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    return if current == CLOSED | 1 {
                        RetireOutcome::Drained
                    } else {
                        RetireOutcome::Live
                    };
                }
                Err(now) => current = now,
            }
        }
        RetireOutcome::Empty
    }

    /// Closes top-level admission. Returns `true` if and only if this call closed an open counter
    /// with zero live units. Idempotent and thread safe.
    #[inline]
    pub fn close(&self) -> bool {
        self.state.fetch_or(CLOSED, Ordering::AcqRel) == 0
    }

    /// The number of live units not yet retired. Thread safe.
    #[inline]
    pub fn live(&self) -> usize {
        self.state.load(Ordering::Acquire) & !CLOSED
    }

    /// Whether [`close`](Self::close) has been called. Thread safe.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.state.load(Ordering::Acquire) & CLOSED != 0
    }

    /// Whether the counter is closed and has zero live units. Thread safe.
    #[inline]
    pub fn is_drained(&self) -> bool {
        self.state.load(Ordering::Acquire) == CLOSED
    }
}

impl Default for DrainCount {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for DrainCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.state.load(Ordering::Relaxed);
        f.debug_struct("DrainCount")
            .field("live", &(state & !CLOSED))
            .field("closed", &(state & CLOSED != 0))
            .finish()
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/sync/drain_count.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/drain_count_loom.rs"]
mod loom_tests;
