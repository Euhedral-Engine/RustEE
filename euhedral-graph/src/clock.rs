//! The instant a source reads: the wall clock, or a stepped one under feature `testing`.

#[cfg(feature = "testing")]
use std::sync::Arc;
#[cfg(feature = "testing")]
use std::time::Duration;
use std::time::Instant;

#[cfg(feature = "testing")]
use crate::testing::StepClock;

/// Where a source reads its current instant.
pub(crate) enum Clock {
    Wall(Instant),
    #[cfg(feature = "testing")]
    Stepped {
        epoch: Instant,
        clock: Arc<StepClock>,
    },
}

impl Clock {
    pub(crate) fn wall() -> Self {
        Self::Wall(Instant::now())
    }

    #[cfg(feature = "testing")]
    pub(crate) fn stepped(clock: Arc<StepClock>) -> Self {
        Self::Stepped {
            epoch: Instant::now(),
            clock,
        }
    }

    pub(crate) fn epoch(&self) -> Instant {
        match self {
            Self::Wall(epoch) => *epoch,
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, .. } => *epoch,
        }
    }

    pub(crate) fn now(&self) -> Instant {
        match self {
            Self::Wall(_) => Instant::now(),
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, clock } => *epoch + Duration::from_nanos(clock.now_ns()),
        }
    }
}
