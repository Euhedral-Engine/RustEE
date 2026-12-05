//! Where a component reads the current instant: the wall clock, or a `StepClock` a test sets.

#[cfg(feature = "testing")]
use std::time::Duration;
use std::time::Instant;

#[cfg(feature = "testing")]
use std::sync::Arc;

#[cfg(feature = "testing")]
use crate::testing::StepClock;

/// A source of the current instant: made with [`wall`](Self::wall) or, under feature `testing`,
/// [`stepped`](Self::stepped), read with [`now`](Self::now). Cloning shares the same time. Thread safe.
#[derive(Clone, Debug)]
pub struct Clock(Source);

#[derive(Clone, Debug)]
enum Source {
    Wall,
    #[cfg(feature = "testing")]
    Stepped {
        epoch: Instant,
        clock: Arc<StepClock>,
    },
}

impl Clock {
    /// The wall clock.
    pub fn wall() -> Self {
        Self(Source::Wall)
    }

    /// Time that moves only when the test moves `clock`. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn stepped(clock: Arc<StepClock>) -> Self {
        Self(Source::Stepped {
            epoch: Instant::now(),
            clock,
        })
    }

    /// The instant now.
    pub fn now(&self) -> Instant {
        match &self.0 {
            Source::Wall => Instant::now(),
            #[cfg(feature = "testing")]
            Source::Stepped { epoch, clock } => *epoch + Duration::from_nanos(clock.now_ns()),
        }
    }
}
