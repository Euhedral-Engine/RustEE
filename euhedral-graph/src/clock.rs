//! Where a component reads the current instant: the wall clock, or a [`StepClock`] a test sets.

#[cfg(feature = "testing")]
use std::time::Duration;
use std::time::Instant;

#[cfg(feature = "testing")]
use std::sync::Arc;

#[cfg(feature = "testing")]
use crate::testing::StepClock;

/// A source of the current instant. Cloning shares the same time. Thread safe.
#[derive(Clone, Debug)]
pub enum Clock {
    Wall(Instant),
    #[cfg(feature = "testing")]
    Stepped {
        epoch: Instant,
        clock: Arc<StepClock>,
    },
}

impl Clock {
    /// The wall clock.
    pub fn wall() -> Self {
        Self::Wall(Instant::now())
    }

    /// Time that moves only when the test moves `clock`. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn stepped(clock: Arc<StepClock>) -> Self {
        Self::Stepped {
            epoch: Instant::now(),
            clock,
        }
    }

    /// The instant the clock started at.
    pub(crate) fn epoch(&self) -> Instant {
        match self {
            Self::Wall(epoch) => *epoch,
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, .. } => *epoch,
        }
    }

    /// The instant now.
    pub fn now(&self) -> Instant {
        match self {
            Self::Wall(_) => Instant::now(),
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, clock } => *epoch + Duration::from_nanos(clock.now_ns()),
        }
    }
}
