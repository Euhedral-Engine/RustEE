// verus: proven

mod arithmetic;
#[cfg(verus_keep_ghost)]
#[path = "verus/state.rs"]
mod state;
mod weight_error;

#[cfg(verus_keep_ghost)]
use super::clock::{elapsed, nanos, tick};
use super::math::ewma;
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

/// Running statistics of a flow of measurements: how many units each recording carried, how long
/// apart the recordings were, and the rate between them.
///
/// Each statistic is an EWMA with weight `alpha` on the newest sample, with an exponentially
/// weighted variance and trend, and min and max values that decay to within three standard
/// deviations of the average. Recordings are also counted per measurement window, so the
/// [rolling average](Self::rolling_average_at) can blend the previous window into the current one.
///
/// The first recording only starts the clock; the second initializes the statistics; later
/// recordings update them. An interval that differs from the average interval by more than a whole
/// window restarts the recorder. A clone is a snapshot.
///
/// A window must fit in a `u64` count of accepted recordings, including the one that
/// closes it. For an unbounded window this limit applies between resets.
#[derive(Clone, Debug)]
pub struct FlowRecorder {
    alpha: f64,
    window: Option<Duration>,
    window_start: Instant,
    prev_window_count: u64,
    curr_window_count: u64,

    last_recording: Option<Instant>,
    last_interval: Duration,
    last_recorded_units: i64,
    rolling_sum: i64,

    /// The statistics below have been initialized from a first interval.
    measured: bool,
    /// The rate average has taken its first sample.
    rate_seeded: bool,

    average_units: f64,
    average_interval: f64,
    average_rate: f64,
    min_units: i64,
    max_units: i64,
    min_interval: i64,
    max_interval: i64,
    min_rate: f64,
    max_rate: f64,
    unit_variance: f64,
    interval_variance: f64,
    rate_variance: f64,
    unit_trend: f64,
    interval_trend: f64,
    rate_trend: f64,
}

impl FlowRecorder {
    /// The default measurement window.
    pub exec const DEFAULT_WINDOW: Duration
        ensures nanos(Self::DEFAULT_WINDOW) == 10_000_000,
    { Duration::from_millis(10) }

    /// The default EWMA weight of the newest sample.
    pub const DEFAULT_ALPHA: f64 = 0.05;

    /// A recorder with a [`DEFAULT_WINDOW`](Self::DEFAULT_WINDOW) window and weight
    /// [`DEFAULT_ALPHA`](Self::DEFAULT_ALPHA).
    pub fn new() -> (out: Self)
        ensures out.initialized(out.window_spec(), Self::DEFAULT_ALPHA),
            out.window_spec() matches Some(width) && nanos(width) == 10_000_000,
    {
        Self::with_window(Some(Self::DEFAULT_WINDOW), Self::DEFAULT_ALPHA)
    }

    /// A recorder counting recordings per `window` (`None` for one unbounded window), weighting
    /// each new sample by `alpha`.
    ///
    /// # Panics
    ///
    /// Panics unless `0 < alpha <= 1`.
    pub fn with_window(window: Option<Duration>, alpha: f64) -> (out: Self)
        ensures out.initialized(window, alpha),
    {
        if !arithmetic::valid_weight(alpha) {
            weight_error::invalid_weight(alpha);
        }
        let window = match window {
            Some(width) if width.is_zero() => None,
            value => value,
        };
        let mut recorder = Self {
            alpha,
            window,
            window_start: Instant::now(),
            prev_window_count: 0,
            curr_window_count: 0,
            last_recording: None,
            last_interval: Duration::from_nanos(0),
            last_recorded_units: 0,
            rolling_sum: 0,
            measured: false,
            rate_seeded: false,
            average_units: 0.0,
            average_interval: 0.0,
            average_rate: 0.0,
            min_units: 0,
            max_units: 0,
            min_interval: 0,
            max_interval: 0,
            min_rate: 0.0,
            max_rate: 0.0,
            unit_variance: 0.0,
            interval_variance: 0.0,
            rate_variance: 0.0,
            unit_trend: 0.0,
            interval_trend: 0.0,
            rate_trend: 0.0,
        };
        recorder.reset();
        recorder
    }

    /// Records `units` now.
    pub fn record_units(&mut self, units: i64)
        requires old(self).has_capacity(),
        ensures exists|now: Instant| #[trigger] old(self).recorded(final(self), now, units),
    {
        self.record_units_at(Instant::now(), units);
    }

    /// Records `units` at `now`. A recording no later than the previous one is ignored.
    pub fn record_units_at(&mut self, now: Instant, units: i64)
        requires old(self).has_capacity() || old(self).ignored(now),
        ensures old(self).recorded(final(self), now, units),
    {
        let Some(last) = self.last_recording else {
            self.last_recording = Some(now);
            self.last_recorded_units = units;
            self.rolling_sum = units;
            self.prev_window_count = 0;
            self.curr_window_count = 1;
            return;
        };
        if now <= last {
            return;
        }
        let interval = now.saturating_duration_since(last);
        self.last_recording = Some(now);
        self.last_recorded_units = units;
        self.curr_window_count += 1;
        self.last_interval = interval;

        self.update(now, units, interval_ns(interval));

        let Some(window) = self.window else { return; };
        if now.saturating_duration_since(self.window_start) > window {
            self.prev_window_count = self.curr_window_count;
            self.curr_window_count = 0;
            self.window_start = now;
        }
    }

    fn update(&mut self, now: Instant, units: i64, interval: i64)
        ensures old(self).updated(final(self), now, units, interval),
    {
        let alpha = self.alpha;
        let rate = arithmetic::rate(units, interval);
        self.rolling_sum = arithmetic::sum(self.rolling_sum, units, alpha);

        if !self.measured {
            self.measured = true;
            self.average_units = arithmetic::sample(units);
            self.average_interval = arithmetic::sample(interval);
            self.min_units = units;
            self.max_units = units;
            self.min_interval = interval;
            self.max_interval = interval;
            self.min_rate = rate;
            self.max_rate = rate;
            return;
        }
        if !self.rate_seeded {
            self.rate_seeded = true;
            self.average_rate = rate;
        }
        let restart = match self.window {
            Some(window) => arithmetic::exceeds(interval, self.average_interval, window.as_nanos()),
            None => false,
        };
        if restart {
            self.reset_at(now);
            return;
        }

        let unit_sample = arithmetic::sample(units);
        let interval_sample = arithmetic::sample(interval);
        self.average_units = ewma(self.average_units, unit_sample, alpha);
        self.average_interval = ewma(self.average_interval, interval_sample, alpha);
        self.average_rate = ewma(self.average_rate, rate, alpha);

        let (low, high) = arithmetic::bounds(
            self.min_units, self.max_units, self.average_units, self.unit_variance,
        );
        self.min_units = low.min(units);
        self.max_units = high.max(units);
        let (low, high) = arithmetic::bounds(
            self.min_interval, self.max_interval, self.average_interval, self.interval_variance,
        );
        self.min_interval = low.min(interval);
        self.max_interval = high.max(interval);
        let (low_rate, high_rate) = arithmetic::rate_bounds(
            self.min_rate, self.max_rate, self.average_rate, self.rate_variance, rate,
        );
        self.min_rate = low_rate;
        self.max_rate = high_rate;

        let (variance, trend) = arithmetic::moments(
            unit_sample, self.average_units, self.unit_variance, self.unit_trend, alpha,
        );
        self.unit_variance = variance;
        self.unit_trend = trend;
        let (variance, trend) = arithmetic::moments(
            interval_sample, self.average_interval, self.interval_variance, self.interval_trend, alpha,
        );
        self.interval_variance = variance;
        self.interval_trend = trend;
        let (variance, trend) = arithmetic::moments(
            rate, self.average_rate, self.rate_variance, self.rate_trend, alpha,
        );
        self.rate_variance = variance;
        self.rate_trend = trend;
    }

    /// Forgets every recording and starts a new window now.
    pub fn reset(&mut self)
        ensures old(self).reset_state(final(self), final(self).start()),
    {
        self.reset_at(Instant::now());
    }

    /// Forgets every recording and starts a new window at `now`.
    pub fn reset_at(&mut self, now: Instant)
        ensures old(self).reset_state(final(self), now),
    {
        self.prev_window_count = 0;
        self.curr_window_count = 0;
        self.last_recording = None;
        self.last_interval = Duration::from_nanos(0);
        self.last_recorded_units = 0;
        self.window_start = now;
        self.rolling_sum = 0;
        self.measured = false;
        self.rate_seeded = false;
        self.average_units = 0.0;
        self.average_interval = 0.0;
        self.average_rate = 0.0;
        self.unit_variance = 0.0;
        self.interval_variance = 0.0;
        self.rate_variance = 0.0;
        self.unit_trend = 0.0;
        self.interval_trend = 0.0;
        self.rate_trend = 0.0;
    }

    /// The decayed sum of recorded units over the [effective window
    /// count](Self::effective_window_count_at), or zero with no recent recordings.
    pub fn rolling_average_at(&self, now: Instant) -> (out: f64)
        ensures out == self.rolling_at(now),
    {
        let count = self.effective_window_count_at(now);
        if arithmetic::zero(count) {
            0.0
        } else {
            arithmetic::ratio(arithmetic::sample(self.rolling_sum), count)
        }
    }

    pub fn rolling_average(&self) -> (out: f64)
        ensures exists|now: Instant| out == self.rolling_at(now),
    {
        self.rolling_average_at(Instant::now())
    }

    /// Recordings in the current window, plus the previous window's count weighted by how much of
    /// the current window is still to come: `prev * (1 - progress) + current`, at least one.
    ///
    /// Zero once a whole window has passed with no roll-over. Without a window, the count of every
    /// recording since the last reset.
    pub fn effective_window_count_at(&self, now: Instant) -> (out: f64)
        ensures out == self.count_at(now),
    {
        let Some(window) = self.window else {
            return arithmetic::count(self.curr_window_count);
        };
        let elapsed = now.saturating_duration_since(self.window_start);
        if elapsed > window {
            return 0.0;
        }
        if elapsed.is_zero() {
            return arithmetic::count(self.prev_window_count);
        }
        if self.prev_window_count == 0 {
            let current = match self.last_recording {
                None => true,
                Some(last) => now >= last,
            };
            if current {
                return arithmetic::count(self.curr_window_count);
            }
        }
        arithmetic::blend(
            self.prev_window_count, self.curr_window_count, elapsed.as_secs_f64(), window.as_secs_f64(),
        )
    }

    pub fn effective_window_count(&self) -> (out: f64)
        ensures exists|now: Instant| out == self.count_at(now),
    {
        self.effective_window_count_at(Instant::now())
    }

    pub fn alpha(&self) -> (out: f64)
        ensures out == self.alpha_spec(),
    {
        self.alpha
    }

    /// The measurement window; `None` for one unbounded window.
    pub fn window(&self) -> (out: Option<Duration>)
        ensures out == self.window_spec(),
    {
        self.window
    }

    pub fn current_window_count(&self) -> (out: u64)
        ensures out == self.current_window_count_spec(),
    {
        self.curr_window_count
    }

    pub fn last_recording(&self) -> (out: Option<Instant>)
        ensures out == self.last_recording_spec(),
    {
        self.last_recording
    }

    /// The last accepted interval, or zero until two recordings since a reset.
    pub fn last_interval(&self) -> (out: Duration)
        ensures out == self.last_interval_spec(),
    {
        self.last_interval
    }

    /// Units in the last accepted recording, or zero until a recording since a reset.
    pub fn last_recorded_units(&self) -> (out: i64)
        ensures out == self.last_recorded_units_spec(),
    {
        self.last_recorded_units
    }

    pub fn rolling_sum(&self) -> (out: i64)
        ensures out == self.rolling_sum_spec(),
    {
        self.rolling_sum
    }

    /// False until two recordings have produced a first interval, and again after a reset.
    pub fn is_measured(&self) -> (out: bool)
        ensures out == self.is_measured_spec(),
    {
        self.measured
    }

    pub fn average_units(&self) -> (out: f64)
        ensures out == self.average_units_spec(),
    {
        self.average_units
    }

    pub fn unit_variance(&self) -> (out: f64)
        ensures out == self.unit_variance_spec(),
    {
        self.unit_variance
    }

    pub fn unit_trend(&self) -> (out: f64)
        ensures out == self.unit_trend_spec(),
    {
        self.unit_trend
    }

    pub fn unit_standard_deviation(&self) -> (out: f64)
        ensures out == self.unit_standard_deviation_spec(),
    {
        arithmetic::deviation(self.unit_variance)
    }

    /// The coefficient of variation of the units, zero while the average is zero.
    pub fn unit_cv(&self) -> (out: f64)
        ensures out == self.unit_cv_spec(),
    {
        cv(self.unit_standard_deviation(), self.average_units)
    }

    /// The average interval, in nanoseconds.
    pub fn average_interval(&self) -> (out: f64)
        ensures out == self.average_interval_spec(),
    {
        self.average_interval
    }

    pub fn interval_variance(&self) -> (out: f64)
        ensures out == self.interval_variance_spec(),
    {
        self.interval_variance
    }

    pub fn interval_trend(&self) -> (out: f64)
        ensures out == self.interval_trend_spec(),
    {
        self.interval_trend
    }

    pub fn interval_standard_deviation(&self) -> (out: f64)
        ensures out == self.interval_standard_deviation_spec(),
    {
        arithmetic::deviation(self.interval_variance)
    }

    pub fn interval_cv(&self) -> (out: f64)
        ensures out == self.interval_cv_spec(),
    {
        cv(self.interval_standard_deviation(), self.average_interval)
    }

    /// The average rate, in units per nanosecond.
    pub fn average_units_over_time(&self) -> (out: f64)
        ensures out == self.average_units_over_time_spec(),
    {
        self.average_rate
    }

    pub fn units_over_time_variance(&self) -> (out: f64)
        ensures out == self.units_over_time_variance_spec(),
    {
        self.rate_variance
    }

    pub fn units_over_time_trend(&self) -> (out: f64)
        ensures out == self.units_over_time_trend_spec(),
    {
        self.rate_trend
    }

    pub fn units_over_time_standard_deviation(&self) -> (out: f64)
        ensures out == self.units_over_time_standard_deviation_spec(),
    {
        arithmetic::deviation(self.rate_variance)
    }

    pub fn units_over_time_cv(&self) -> (out: f64)
        ensures out == self.units_over_time_cv_spec(),
    {
        cv(self.units_over_time_standard_deviation(), self.average_rate)
    }

    pub fn min_units(&self) -> (out: Option<i64>)
        ensures out == self.min_units_spec(),
    {
        if self.measured { Some(self.min_units) } else { None }
    }

    pub fn max_units(&self) -> (out: Option<i64>)
        ensures out == self.max_units_spec(),
    {
        if self.measured { Some(self.max_units) } else { None }
    }

    /// The smallest recent interval, in nanoseconds.
    pub fn min_interval(&self) -> (out: Option<i64>)
        ensures out == self.min_interval_spec(),
    {
        if self.measured { Some(self.min_interval) } else { None }
    }

    /// The largest recent interval, in nanoseconds.
    pub fn max_interval(&self) -> (out: Option<i64>)
        ensures out == self.max_interval_spec(),
    {
        if self.measured { Some(self.max_interval) } else { None }
    }

    pub fn min_units_over_time(&self) -> (out: Option<f64>)
        ensures out == self.min_units_over_time_spec(),
    {
        if self.measured { Some(self.min_rate) } else { None }
    }

    pub fn max_units_over_time(&self) -> (out: Option<f64>)
        ensures out == self.max_units_over_time_spec(),
    {
        if self.measured { Some(self.max_rate) } else { None }
    }
}

fn interval_ns(duration: Duration) -> (out: i64)
    ensures out as int == if nanos(duration) <= i64::MAX { nanos(duration) as int } else { i64::MAX as int },
{
    duration.as_nanos().min(i64::MAX as u128) as i64
}

fn cv(standard_deviation: f64, average: f64) -> (out: f64)
    ensures out == state::cv_spec(standard_deviation, average),
{
    if arithmetic::zero(average) {
        0.0
    } else {
        arithmetic::ratio(standard_deviation, average)
    }
}

impl Default for FlowRecorder {
    fn default() -> (out: Self)
        ensures out.initialized(out.window_spec(), Self::DEFAULT_ALPHA),
            out.window_spec() matches Some(width) && nanos(width) == 10_000_000,
    {
        Self::new()
    }
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/utils/flow_recorder/mod.rs"]
mod tests;
