//! Cold-path thread waiter list backed by [`LifecycleMutex`].
//!
//! Intended for start, stop, and rebalance waits where normal hot-path traffic never touches the
//! list and a cold transition wakes every parked waiter.

use super::LifecycleMutex;
use std::fmt;
use std::mem;
use std::thread::{self, Thread, ThreadId};
use std::time::Instant;

/// Removes the calling thread from a [`Waiters`] list on return or unwind.
struct WaiterGuard<'a> {
    waiters: &'a Waiters,
    id: ThreadId,
}

impl Drop for WaiterGuard<'_> {
    fn drop(&mut self) {
        let mut threads = self.waiters.threads.lock();
        threads.retain(|thread| thread.id() != self.id);
    }
}

/// A cold-path list of parked threads waiting for a condition to become true.
///
/// Thread safe. Cold-path only: every operation acquires a [`LifecycleMutex`], so calling it
/// inside a [`HotScope`](super::HotScope) triggers a violation in debug builds.
pub struct Waiters {
    threads: LifecycleMutex<Vec<Thread>>,
}

impl Waiters {
    /// Creates an empty waiter list.
    pub const fn new() -> Self {
        Self {
            threads: LifecycleMutex::new(Vec::new()),
        }
    }

    /// Registers `thread` once if it is not already present.
    fn register(&self, thread: &Thread) {
        let id = thread.id();
        let mut threads = self.threads.lock();
        if !threads.iter().any(|existing| existing.id() == id) {
            threads.push(thread.clone());
        }
    }

    /// Parks the calling thread until `done()` returns `true`.
    ///
    /// Removes the calling thread from the waiter list on return or unwind.
    pub fn park_until(&self, mut done: impl FnMut() -> bool) {
        if done() {
            return;
        }
        let current = thread::current();
        let _guard = WaiterGuard {
            waiters: self,
            id: current.id(),
        };
        loop {
            self.register(&current);
            if done() {
                return;
            }
            #[allow(
                clippy::disallowed_methods,
                reason = "LIFECYCLE(C16): cold waiter list park"
            )]
            thread::park();
            if done() {
                return;
            }
        }
    }

    /// Parks the calling thread until `done()` returns `true` or `Instant::now() >= deadline`.
    ///
    /// Returns `true` if `done()` became `true`, or `false` if `deadline` elapsed first. Removes
    /// the calling thread from the waiter list on return or unwind.
    pub fn park_until_deadline(&self, deadline: Instant, mut done: impl FnMut() -> bool) -> bool {
        if done() {
            return true;
        }
        if Instant::now() >= deadline {
            return false;
        }
        let current = thread::current();
        let _guard = WaiterGuard {
            waiters: self,
            id: current.id(),
        };
        loop {
            self.register(&current);
            if done() {
                return true;
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return false;
            }
            #[allow(
                clippy::disallowed_methods,
                reason = "LIFECYCLE(H10): cold waiter list timed park"
            )]
            thread::park_timeout(remaining);
            if done() {
                return true;
            }
        }
    }

    /// Drains and unparks every waiting thread.
    pub fn wake_all(&self) {
        let threads = mem::take(&mut *self.threads.lock());
        for thread in threads {
            thread.unpark();
        }
    }
}

impl Default for Waiters {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Waiters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Waiters").finish_non_exhaustive()
    }
}
