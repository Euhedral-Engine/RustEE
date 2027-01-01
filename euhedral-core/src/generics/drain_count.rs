mod state;

use state::{CLOSED, State};
use std::fmt;
use std::sync::atomic::Ordering;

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
    state: State,
}

impl DrainCount {
    /// Creates an open counter with zero live units.
    pub const fn new() -> Self {
        Self {
            state: State::new(0),
        }
    }

    /// Admits one unit while open. Returns `false` without changing state once closed or at
    /// capacity. Thread safe.
    #[inline]
    pub fn admit(&self) -> bool {
        self.state.change::<false, false>().is_some()
    }

    /// Admits one follow-up unit while open or while closed with at least one live unit. Returns
    /// `false` without changing state once drained or at capacity. Thread safe.
    #[inline]
    pub fn admit_follow_up(&self) -> bool {
        self.state.change::<false, true>().is_some()
    }

    /// Retires one live unit.
    ///
    /// Returns [`RetireOutcome::Empty`] without changing state when no unit is live,
    /// [`RetireOutcome::Drained`] when this call retires the last live unit on a closed counter,
    /// and [`RetireOutcome::Live`] otherwise. Thread safe.
    #[must_use]
    #[inline]
    pub fn retire(&self) -> RetireOutcome {
        match self.state.change::<true, false>() {
            None => RetireOutcome::Empty,
            Some(previous) if previous == CLOSED | 1 => RetireOutcome::Drained,
            Some(_) => RetireOutcome::Live,
        }
    }

    /// Closes top-level admission. Returns `true` if and only if this call closed an open counter
    /// with zero live units. Idempotent and thread safe.
    #[inline]
    pub fn close(&self) -> bool {
        self.state.close()
    }

    /// The number of live units not yet retired. Thread safe.
    #[inline]
    pub fn live(&self) -> usize {
        self.state.read(Ordering::Acquire) & !CLOSED
    }

    /// Whether [`close`](Self::close) has been called. Thread safe.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.state.read(Ordering::Acquire) & CLOSED != 0
    }

    /// Whether the counter is closed and has zero live units. Thread safe.
    #[inline]
    pub fn is_drained(&self) -> bool {
        self.state.read(Ordering::Acquire) == CLOSED
    }
}

impl Default for DrainCount {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for DrainCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.state.read(Ordering::Relaxed);
        f.debug_struct("DrainCount")
            .field("live", &(state & !CLOSED))
            .field("closed", &(state & CLOSED != 0))
            .finish()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/generics/drain_count.rs"]
mod tests;
