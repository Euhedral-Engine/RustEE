//! Thread-safe countdown latch invoking a one-shot callback once `count` ticks arrive.

use euhedral_data_structures::sync::LifecycleMutex;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// One-shot callback fired when a [`Countdown`] reaches zero.
pub type Done = Box<dyn FnOnce() + Send>;

/// Calls its action once `count` ticks have arrived; at once for a count of zero.
///
/// Thread safe. Extra ticks after the countdown reaches zero are no-ops.
pub struct Countdown {
    remaining: AtomicUsize,
    done: LifecycleMutex<Option<Done>>,
}

impl Countdown {
    /// Creates a countdown requiring `count` calls to [`tick`](Self::tick) before running `done`.
    /// If `count == 0`, runs `done` immediately on the calling thread.
    pub fn new(count: usize, done: Done) -> Arc<Self> {
        if count == 0 {
            done();
            return Arc::new(Self {
                remaining: AtomicUsize::new(0),
                done: LifecycleMutex::new(None),
            });
        }
        Arc::new(Self {
            remaining: AtomicUsize::new(count),
            done: LifecycleMutex::new(Some(done)),
        })
    }

    /// Decrements the remaining count and runs the callback on the tick that reaches zero.
    pub fn tick(&self) {
        let prev = self
            .remaining
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1));
        if prev == Ok(1)
            && let Some(done) = self.done.lock().take()
        {
            done();
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/countdown.rs"]
mod tests;
