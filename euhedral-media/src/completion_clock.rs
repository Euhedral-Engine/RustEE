//! Adaptive completion pacing for asynchronous codec work without wall-clock dependencies.
//!
//! [`CompletionClock`] predicts when a submitted hardware encode or decode job will finish so the
//! caller delays its completion check until just past expected finish time, rising immediately on
//! lock-wait overshoots and decaying via [`euhedral_core::utils::math::ewma`] toward a floor when
//! completions arrive promptly.
//!
//! Thread safety: plain single-owner state (`Send + Sync`, driven via `&mut self`).

use std::time::{Duration, Instant};

use euhedral_core::utils::math::ewma;

use crate::error::MediaError;

/// Configuration for [`CompletionClock`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CompletionClockConfig {
    /// Initial predicted work duration before any observation.
    pub seed: Duration,
    /// Extra safety margin added after predicted device finish time when computing `due_at`.
    pub margin: Duration,
    /// Lower bound that the EWMA estimate decays toward and never drops below.
    pub floor: Duration,
    /// Observed wait duration at or above which the estimate rises immediately.
    pub slow_threshold: Duration,
    /// EWMA smoothing factor in `(0.0, 1.0]` used when observed wait is below `slow_threshold`.
    pub fall_alpha: f64,
    /// Optional upper ceiling on the predicted duration (typically the stream frame interval).
    pub interval: Option<Duration>,
}

impl Default for CompletionClockConfig {
    fn default() -> Self {
        Self {
            seed: Duration::from_millis(4),
            margin: Duration::from_micros(500),
            floor: Duration::from_micros(250),
            slow_threshold: Duration::from_micros(200),
            fall_alpha: 0.125,
            interval: None,
        }
    }
}

/// Pure, deterministic predictor for hardware job completion deadlines.
///
/// Accepts caller-supplied [`Instant`] values (from `euhedral_graph::Clock`) and never reads the
/// system wall clock directly.
#[derive(Clone, Debug)]
pub struct CompletionClock {
    config: CompletionClockConfig,
    estimate: Duration,
    busy_until: Option<Instant>,
}

impl CompletionClock {
    /// Validates `config` and constructs a [`CompletionClock`].
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `fall_alpha` is `NaN`, non-finite, or outside
    /// `(0.0, 1.0]`, if `interval` is zero, or if `floor` exceeds `interval`.
    pub fn new(config: CompletionClockConfig) -> Result<Self, MediaError> {
        if !config.fall_alpha.is_finite() || config.fall_alpha <= 0.0 || config.fall_alpha > 1.0 {
            return Err(MediaError::InvalidConfig(format!(
                "completion clock fall_alpha must be in (0.0, 1.0], got {}",
                config.fall_alpha
            )));
        }
        if let Some(interval) = config.interval {
            if interval.is_zero() {
                return Err(MediaError::InvalidConfig(
                    "completion clock interval must be non-zero, got 0".into(),
                ));
            }
            if config.floor > interval {
                return Err(MediaError::InvalidConfig(format!(
                    "completion clock floor {:?} exceeds interval {:?}",
                    config.floor, interval
                )));
            }
        }
        let mut clock = Self {
            config,
            estimate: config.seed,
            busy_until: None,
        };
        clock.estimate = clock.clamp_estimate(config.seed);
        Ok(clock)
    }

    /// Records a submission on this clock's own queue at `now` and returns the due instant
    /// (`predicted_finish + margin`).
    pub fn submitted(&mut self, now: Instant) -> Instant {
        let (due_at, _) = self.submitted_after(now, None);
        due_at
    }

    /// Records a submission at `now` sharing a device that is busy until `device_free`.
    ///
    /// Returns `(due_at, new_device_free)` where `new_device_free` is the predicted completion
    /// instant to pass into the next submission on the shared device (for example chaining IDR and
    /// P-frame clocks on one hardware encoder). Saturates safely if adding the duration would
    /// overflow `Instant`.
    pub fn submitted_after(
        &mut self,
        now: Instant,
        device_free: Option<Instant>,
    ) -> (Instant, Instant) {
        let mut start = now;
        if let Some(local) = self.busy_until
            && local > start
        {
            start = local;
        }
        if let Some(shared) = device_free
            && shared > start
        {
            start = shared;
        }
        let (due_at, finished) = self.deadline_from(start);
        self.busy_until = Some(finished);
        (due_at, finished)
    }

    /// Computes `(due_at, finished_at)` for work starting at `start` without mutating clock queue
    /// state. Saturates safely if adding the duration would overflow `Instant`.
    #[inline]
    pub fn deadline_from(&self, start: Instant) -> (Instant, Instant) {
        let finished = saturating_add_instant(start, self.estimate);
        let due_at = saturating_add_instant(finished, self.config.margin);
        (due_at, finished)
    }

    /// Updates the duration estimate from an observed completion wait `took`.
    ///
    /// If `took >= slow_threshold`, the estimate rises immediately by `took` (clamped to
    /// `interval` when configured). Otherwise, it decays toward `floor` via EWMA with
    /// `fall_alpha`.
    pub fn observed(&mut self, took: Duration) {
        let next = if took >= self.config.slow_threshold {
            self.estimate.saturating_add(took)
        } else {
            let current_secs = self.estimate.as_secs_f64();
            let floor_secs = self.config.floor.as_secs_f64();
            let decayed = ewma(current_secs, floor_secs, self.config.fall_alpha);
            if decayed.is_finite() {
                Duration::try_from_secs_f64(decayed.max(0.0)).unwrap_or(Duration::MAX)
            } else {
                Duration::MAX
            }
        };
        self.estimate = self.clamp_estimate(next);
    }

    /// Sets or updates the upper interval ceiling, immediately clamping the current estimate.
    ///
    /// A zero duration clears the ceiling.
    pub fn set_interval(&mut self, interval: Duration) {
        if interval.is_zero() {
            self.config.interval = None;
            return;
        }
        let cap = interval.max(self.config.floor);
        self.config.interval = Some(cap);
        self.estimate = self.clamp_estimate(self.estimate);
    }

    /// Returns the current work duration estimate.
    #[inline]
    pub const fn estimate(&self) -> Duration {
        self.estimate
    }

    /// Returns the configured safety margin added past predicted finish time.
    #[inline]
    pub const fn margin(&self) -> Duration {
        self.config.margin
    }

    /// Resets the estimate to the configured seed (clamped) and clears queued busy state.
    pub fn restart(&mut self) {
        self.estimate = self.clamp_estimate(self.config.seed);
        self.busy_until = None;
    }

    #[inline]
    fn clamp_estimate(&self, value: Duration) -> Duration {
        let raised = value.max(self.config.floor);
        match self.config.interval {
            Some(cap) => raised.min(cap),
            None => raised,
        }
    }
}

#[cold]
fn saturating_add_instant_overflow(base: Instant, mut delta: Duration) -> Instant {
    while !delta.is_zero() {
        if let Some(next) = base.checked_add(delta) {
            return next;
        }
        delta /= 2;
    }
    base
}

#[inline]
fn saturating_add_instant(base: Instant, delta: Duration) -> Instant {
    match base.checked_add(delta) {
        Some(next) => next,
        None => saturating_add_instant_overflow(base, delta / 2),
    }
}
