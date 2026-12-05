use euhedral_data_structures::sync::LifecycleMutex;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) type Done = Box<dyn FnOnce() + Send>;

/// Calls its action once `count` ticks have arrived; at once for a count of zero.
pub(super) struct Countdown {
    remaining: AtomicUsize,
    done: LifecycleMutex<Option<Done>>,
}

impl Countdown {
    pub(super) fn new(count: usize, done: Done) -> Arc<Self> {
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

    pub(super) fn tick(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1
            && let Some(done) = self.done.lock().take()
        {
            done();
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/countdown/tests.rs"]
mod tests;
