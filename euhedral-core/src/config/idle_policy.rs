use super::{IdleTimingFunction, TimingProvider};
use std::error::Error;
use std::fmt;
use std::sync::Arc;
use std::time::Duration;

/// Policy for workers that remain idle across consecutive empty cycles.
///
/// Trades wake latency for lower idle CPU and power usage: longer deep-idle parks (or indefinite
/// parking under [`ExternalWake`](Self::ExternalWake)) reduce idle wakeups at the cost of extra
/// latency when new work arrives.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DeepIdlePolicy {
    /// No deep-idle tracking or parking; workers stay on the normal [`IdlePolicy`].
    #[default]
    Disabled,
    /// After `after` of continuous empty cycles, every worker (including the primary worker)
    /// parks for `park` on each empty cycle until it processes work or is woken.
    Timed { after: Duration, park: Duration },
    /// After `after` of continuous empty cycles, non-primary workers (`rank > 1`) park
    /// indefinitely until woken via [`ControlPlaneLattice::wake`](crate::control_plane::ControlPlaneLattice::wake)
    /// (or a topology update, reset, or close). The primary worker (`rank <= 1`, or when at most
    /// one worker is registered) stays on the normal [`IdlePolicy`] so user work can still run
    /// and decide when to wake the remaining workers.
    ExternalWake { after: Duration },
}

/// Timing for workers that have no work.
#[derive(Clone, Debug)]
pub struct IdlePolicy {
    idle_park: Duration,
    contention_half_life: Duration,
    function: Arc<dyn TimingProvider>,
    unproductive_park: Duration,
    probe_interval: Duration,
    deep_idle: DeepIdlePolicy,
}

/// A contention half-life of zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroHalfLife;

impl fmt::Display for ZeroHalfLife {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the contention half-life must be positive")
    }
}

impl Error for ZeroHalfLife {}

impl IdlePolicy {
    /// Default fallback park duration on the Idle execution path (`15 us`).
    pub const DEFAULT_IDLE_PARK: Duration = Duration::from_micros(15);
    /// Default park duration when all upstream handles appear unproductive (`15 us`).
    pub const DEFAULT_UNPRODUCTIVE_PARK: Duration = Duration::from_micros(15);
    /// Default exponential decay half-life for upstream acquisition contention (`1 ms`).
    pub const DEFAULT_CONTENTION_HALF_LIFE: Duration = Duration::from_millis(1);
    /// Default maximum interval a worker sits out on the Idle path before probing an upstream (`1 ms`).
    pub const DEFAULT_PROBE_INTERVAL: Duration = Duration::from_millis(1);

    /// A policy whose park and half-life `function` picks, falling back to `idle_park` and
    /// `contention_half_life`, with the default unproductive park.
    pub fn new(
        idle_park: Duration,
        contention_half_life: Duration,
        function: Arc<dyn TimingProvider>,
    ) -> Result<Self, ZeroHalfLife> {
        if contention_half_life.is_zero() {
            return Err(ZeroHalfLife);
        }
        Ok(Self {
            idle_park,
            contention_half_life,
            function,
            unproductive_park: Self::DEFAULT_UNPRODUCTIVE_PARK,
            probe_interval: Self::DEFAULT_PROBE_INTERVAL,
            deep_idle: DeepIdlePolicy::Disabled,
        })
    }

    /// A policy that always parks for `idle_park` and keeps `contention_half_life`.
    pub fn fixed(
        idle_park: Duration,
        contention_half_life: Duration,
    ) -> Result<Self, ZeroHalfLife> {
        Self::new(
            idle_park,
            contention_half_life,
            Arc::new(super::FixedTiming),
        )
    }

    /// This policy with a different [`unproductive_park`](Self::unproductive_park).
    pub fn with_unproductive_park(self, unproductive_park: Duration) -> Self {
        Self {
            unproductive_park,
            ..self
        }
    }

    /// This policy with a different [`probe_interval`](Self::probe_interval).
    pub fn with_probe_interval(self, probe_interval: Duration) -> Self {
        Self {
            probe_interval,
            ..self
        }
    }

    /// This policy with a different [`deep_idle`](Self::deep_idle) policy.
    pub fn with_deep_idle(self, deep_idle: DeepIdlePolicy) -> Self {
        Self { deep_idle, ..self }
    }

    /// The park of an idle worker where the function has no answer.
    pub fn idle_park(&self) -> Duration {
        self.idle_park
    }

    /// The half-life of acquisition contention history where the function has no answer, and
    /// until it first installs one.
    pub fn contention_half_life(&self) -> Duration {
        self.contention_half_life
    }

    /// Picks the idle park and contention half-life.
    pub fn function(&self) -> &Arc<dyn TimingProvider> {
        &self.function
    }

    /// The park of a worker that processed nothing while none of its upstream handles emitted work
    /// on their last attempt. Longer parks save power at the cost of the time a parked worker takes
    /// to notice new work. Zero disables the park.
    pub fn unproductive_park(&self) -> Duration {
        self.unproductive_park
    }

    /// The longest a worker sits out the Idle path without entering a handle. A worker that sits out never services
    /// a handle, so its view of them (which decides to sit out) cannot change by itself; every probe interval its
    /// cycle takes the Direct path instead, enters one handle and so can find work. With the first-ranked worker
    /// held inside a frame, this is how long the lattice's handles go unserved at most. Zero makes every cycle enter
    /// a handle (the Idle path is never taken); [`Duration::MAX`] sits out for good.
    pub fn probe_interval(&self) -> Duration {
        self.probe_interval
    }

    /// How workers park after sustained empty cycles. Defaults to [`DeepIdlePolicy::Disabled`].
    pub fn deep_idle(&self) -> DeepIdlePolicy {
        self.deep_idle
    }
}

impl Default for IdlePolicy {
    /// The default parks and half-life, picked by
    /// [`IdleTimingFunction::cache_local_bounded`].
    fn default() -> Self {
        Self::new(
            Self::DEFAULT_IDLE_PARK,
            Self::DEFAULT_CONTENTION_HALF_LIFE,
            Arc::new(IdleTimingFunction::cache_local_bounded()),
        )
        .expect("the default half-life is positive")
    }
}

#[cfg(test)]
#[path = "../../tests/unit/config/idle_policy.rs"]
mod tests;
