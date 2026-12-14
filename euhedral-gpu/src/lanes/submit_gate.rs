//! Writer-prioritized shared/exclusive atomic gate for coordinating shared-lane submissions.
//!
//! Multiple callers may hold [`SharedSubmitGuard`] concurrently (for plain kernel launches and
//! copies), while [`ExclusiveSubmitGuard`] runs alone (for cross-lane waits paired with
//! `cuGraphLaunch` or lent raw-stream library calls). Waiting exclusive callers block new shared
//! entries so continuous bursts of shared launches cannot starve exclusive work.
//!
//! Thread safe (`Send + Sync`). Zero `unsafe` code.

#![forbid(unsafe_code)]

use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};

use euhedral_core::utils::spin_wait::await_while;

/// High bit set in `state` when an exclusive guard is active.
const EXCLUSIVE_BIT: u32 = 1 << 31;
/// Maximum concurrent shared guards (bits `0..=30`).
const MAX_SHARED: u32 = EXCLUSIVE_BIT - 1;

/// Writer-prioritized shared/exclusive atomic gate (`Send + Sync`).
pub struct SubmitGate {
    /// Bit 31: exclusive active; bits `0..=30`: active shared count.
    state: AtomicU32,
    /// Number of callers waiting to acquire exclusive access.
    waiting: AtomicU32,
}

impl SubmitGate {
    /// Creates an unlocked gate with zero active shared or exclusive holders.
    pub const fn new() -> Self {
        Self {
            state: AtomicU32::new(0),
            waiting: AtomicU32::new(0),
        }
    }

    /// Acquires shared access, waiting if an exclusive holder is active or waiting.
    ///
    /// Multiple threads may hold [`SharedSubmitGuard`] concurrently.
    #[must_use = "dropping the guard immediately releases shared access"]
    pub fn enter_shared(&self) -> SharedSubmitGuard<'_> {
        loop {
            if self.waiting.load(Ordering::Relaxed) == 0 {
                let mut s = self.state.load(Ordering::Relaxed);
                while (s & EXCLUSIVE_BIT) == 0 && s < MAX_SHARED {
                    match self.state.compare_exchange_weak(
                        s,
                        s + 1,
                        Ordering::Acquire,
                        Ordering::Relaxed,
                    ) {
                        Ok(_) => return SharedSubmitGuard { gate: self },
                        Err(next) => s = next,
                    }
                }
            }
            await_while(|| {
                if self.waiting.load(Ordering::Relaxed) != 0 {
                    return true;
                }
                let s = self.state.load(Ordering::Relaxed);
                (s & EXCLUSIVE_BIT) != 0 || s >= MAX_SHARED
            });
        }
    }

    /// Attempts to acquire shared access without waiting.
    ///
    /// Returns `None` without modifying state if an exclusive holder is active or waiting, or if
    /// the shared count is at its maximum.
    #[must_use = "dropping the guard immediately releases shared access"]
    pub fn try_enter_shared(&self) -> Option<SharedSubmitGuard<'_>> {
        let mut s = self.state.load(Ordering::Relaxed);
        while self.waiting.load(Ordering::Relaxed) == 0
            && (s & EXCLUSIVE_BIT) == 0
            && s < MAX_SHARED
        {
            match self
                .state
                .compare_exchange_weak(s, s + 1, Ordering::Acquire, Ordering::Relaxed)
            {
                Ok(_) => return Some(SharedSubmitGuard { gate: self }),
                Err(next) => s = next,
            }
        }
        None
    }

    /// Acquires exclusive access, blocking new shared entries while waiting for active holders to
    /// finish.
    #[must_use = "dropping the guard immediately releases exclusive access"]
    pub fn enter_exclusive(&self) -> ExclusiveSubmitGuard<'_> {
        if self
            .state
            .compare_exchange(0, EXCLUSIVE_BIT, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            return ExclusiveSubmitGuard { gate: self };
        }
        // Decrements `waiting` even if an unexpected unwind occurs.
        struct WaitingGuard<'a>(&'a AtomicU32);
        impl Drop for WaitingGuard<'_> {
            fn drop(&mut self) {
                self.0.fetch_sub(1, Ordering::Release);
            }
        }
        self.waiting.fetch_add(1, Ordering::AcqRel);
        let _waiting = WaitingGuard(&self.waiting);
        loop {
            if self
                .state
                .compare_exchange(0, EXCLUSIVE_BIT, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                return ExclusiveSubmitGuard { gate: self };
            }
            await_while(|| self.state.load(Ordering::Relaxed) != 0);
        }
    }

    /// Attempts to acquire exclusive access without waiting.
    ///
    /// Returns `None` without modifying state if any shared or exclusive holder is active.
    #[must_use = "dropping the guard immediately releases exclusive access"]
    pub fn try_enter_exclusive(&self) -> Option<ExclusiveSubmitGuard<'_>> {
        self.state
            .compare_exchange(0, EXCLUSIVE_BIT, Ordering::Acquire, Ordering::Relaxed)
            .ok()
            .map(|_| ExclusiveSubmitGuard { gate: self })
    }

    /// Returns `true` if an exclusive guard is currently held.
    pub fn is_exclusive(&self) -> bool {
        (self.state.load(Ordering::Acquire) & EXCLUSIVE_BIT) != 0
    }

    /// Returns the number of currently active shared guards.
    pub fn shared_count(&self) -> u32 {
        self.state.load(Ordering::Acquire) & !EXCLUSIVE_BIT
    }
}

impl Default for SubmitGate {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for SubmitGate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = self.state.load(Ordering::Relaxed);
        f.debug_struct("SubmitGate")
            .field("exclusive", &((s & EXCLUSIVE_BIT) != 0))
            .field("shared", &(s & !EXCLUSIVE_BIT))
            .field("waiting", &self.waiting.load(Ordering::Relaxed))
            .finish()
    }
}

/// Guard holding shared access on a [`SubmitGate`]. Releases on drop.
#[must_use = "dropping the guard immediately releases shared access"]
pub struct SharedSubmitGuard<'a> {
    gate: &'a SubmitGate,
}

impl Drop for SharedSubmitGuard<'_> {
    fn drop(&mut self) {
        let prev = self.gate.state.fetch_sub(1, Ordering::Release);
        debug_assert!(
            (prev & EXCLUSIVE_BIT) == 0 && prev > 0,
            "shared guard dropped in invalid state {prev:#x}"
        );
    }
}

impl fmt::Debug for SharedSubmitGuard<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedSubmitGuard").finish_non_exhaustive()
    }
}

/// Guard holding exclusive access on a [`SubmitGate`]. Releases on drop.
#[must_use = "dropping the guard immediately releases exclusive access"]
pub struct ExclusiveSubmitGuard<'a> {
    gate: &'a SubmitGate,
}

impl Drop for ExclusiveSubmitGuard<'_> {
    fn drop(&mut self) {
        debug_assert_eq!(self.gate.state.load(Ordering::Relaxed), EXCLUSIVE_BIT);
        self.gate.state.store(0, Ordering::Release);
    }
}

impl fmt::Debug for ExclusiveSubmitGuard<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExclusiveSubmitGuard")
            .finish_non_exhaustive()
    }
}
