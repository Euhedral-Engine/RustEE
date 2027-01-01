// verus: proven
//! State of one recorder before and after an observation.

use super::super::clock::{elapsed, nanos, seconds, tick};
use super::super::math::ewma_spec;
use super::FlowRecorder;
use super::arithmetic::{abs, bounds_spec, maximum, minimum, moments_spec, round, sqrt};
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

pub open(super) spec fn cv_spec(deviation: f64, average: f64) -> f64 {
    if average == 0.0f64 || average == -0.0f64 { 0.0 } else { deviation / average }
}

impl FlowRecorder {
    pub open(super) spec fn start(&self) -> Instant {
        self.window_start
    }

    pub open(super) spec fn initialized(&self, window: Option<Duration>, alpha: f64) -> bool {
        &&& self.alpha == alpha
        &&& alpha > 0.0 && alpha <= 1.0
        &&& self.window == match window {
            Some(width) if nanos(width) == 0 => None,
            value => value,
        }
        &&& self.reset_state(self, self.window_start)
    }

    pub open(super) spec fn reset_state(&self, after: &Self, now: Instant) -> bool {
        &&& after.alpha == self.alpha
        &&& after.window == self.window
        &&& after.window_start == now
        &&& after.last_recording == None
        &&& nanos(after.last_interval) == 0
        &&& after.last_recorded_units == 0
        &&& after.prev_window_count == 0 && after.curr_window_count == 0
        &&& after.rolling_sum == 0
        &&& !after.measured && !after.rate_seeded
        &&& after.average_units == 0.0f64 && after.average_interval == 0.0f64 && after.average_rate == 0.0f64
        &&& after.unit_variance == 0.0f64 && after.interval_variance == 0.0f64 && after.rate_variance == 0.0f64
        &&& after.unit_trend == 0.0f64 && after.interval_trend == 0.0f64 && after.rate_trend == 0.0f64
        &&& after.min_units == self.min_units && after.max_units == self.max_units
        &&& after.min_interval == self.min_interval && after.max_interval == self.max_interval
        &&& after.min_rate == self.min_rate && after.max_rate == self.max_rate
    }

    pub open(super) spec fn has_capacity(&self) -> bool {
        self.last_recording.is_none() || self.curr_window_count < u64::MAX
    }

    pub open(super) spec fn ignored(&self, now: Instant) -> bool {
        self.last_recording matches Some(last) && tick(now) <= tick(last)
    }

    pub open(super) spec fn recorded(&self, after: &Self, now: Instant, units: i64) -> bool {
        match self.last_recording {
            None => *after == (Self {
                last_recording: Some(now), last_recorded_units: units, rolling_sum: units,
                prev_window_count: 0, curr_window_count: 1, ..*self
            }),
            Some(last) => {
                if tick(now) <= tick(last) {
                    *after == *self
                } else {
                    let duration = elapsed(now, last);
                    let interval = if nanos(duration) <= i64::MAX { nanos(duration) as i64 } else { i64::MAX };
                    let accepted = Self {
                        last_recording: Some(now), last_recorded_units: units,
                        curr_window_count: (self.curr_window_count + 1) as u64,
                        last_interval: duration, ..*self
                    };
                    if accepted.restarts(interval) {
                        self.reset_state(after, now)
                    } else {
                        let stats = accepted.statistics(units, interval);
                        if self.window matches Some(width) && nanos(elapsed(now, self.window_start)) > nanos(width) {
                            *after == (Self {
                                prev_window_count: (self.curr_window_count + 1) as u64,
                                curr_window_count: 0, window_start: now, ..stats
                            })
                        } else {
                            *after == stats
                        }
                    }
                }
            },
        }
    }

    pub open(super) spec fn restarts(&self, interval: i64) -> bool {
        self.measured && match self.window {
            Some(width) => abs(interval as f64 - self.average_interval) > nanos(width) as u128 as f64,
            None => false,
        }
    }

    pub open(super) spec fn updated(&self, after: &Self, now: Instant, units: i64, interval: i64) -> bool {
        if self.restarts(interval) {
            self.reset_state(after, now)
        } else {
            *after == self.statistics(units, interval)
        }
    }

    pub open(super) spec fn statistics(&self, units: i64, interval: i64) -> Self {
        let alpha = self.alpha;
        let rate = units as f64 / maximum(interval as f64, 1e-9);
        let sum = round((1.0f64 - alpha) * self.rolling_sum as f64 + units as f64);
        if !self.measured {
            Self {
                measured: true, rolling_sum: sum,
                average_units: units as f64, average_interval: interval as f64,
                min_units: units, max_units: units, min_interval: interval, max_interval: interval,
                min_rate: rate, max_rate: rate, ..*self
            }
        } else {
            let u = ewma_spec(self.average_units, units as f64, alpha);
            let i = ewma_spec(self.average_interval, interval as f64, alpha);
            let r = ewma_spec(if self.rate_seeded { self.average_rate } else { rate }, rate, alpha);
            let ub = bounds_spec(self.min_units, self.max_units, u, self.unit_variance);
            let ib = bounds_spec(self.min_interval, self.max_interval, i, self.interval_variance);
            let spread = 3.0f64 * sqrt(self.rate_variance);
            let um = moments_spec(units as f64, u, self.unit_variance, self.unit_trend, alpha);
            let im = moments_spec(interval as f64, i, self.interval_variance, self.interval_trend, alpha);
            let rm = moments_spec(rate, r, self.rate_variance, self.rate_trend, alpha);
            Self {
                rate_seeded: true, rolling_sum: sum,
                average_units: u, average_interval: i, average_rate: r,
                min_units: if units < ub.0 { units } else { ub.0 },
                max_units: if units > ub.1 { units } else { ub.1 },
                min_interval: if interval < ib.0 { interval } else { ib.0 },
                max_interval: if interval > ib.1 { interval } else { ib.1 },
                min_rate: minimum(maximum(self.min_rate, r - spread), rate),
                max_rate: maximum(minimum(self.max_rate, r + spread), rate),
                unit_variance: um.0, unit_trend: um.1, interval_variance: im.0, interval_trend: im.1,
                rate_variance: rm.0, rate_trend: rm.1, ..*self
            }
        }
    }

    pub open(super) spec fn count_at(&self, now: Instant) -> f64 {
        let current = self.curr_window_count as f64;
        let previous = self.prev_window_count as f64;
        match self.window {
            None => current,
            Some(width) => {
                let age = elapsed(now, self.window_start);
                if nanos(age) > nanos(width) {
                    0.0
                } else if nanos(age) == 0 {
                    previous
                } else if self.prev_window_count == 0 &&
                    (self.last_recording matches Some(last) ==> tick(now) >= tick(last)) {
                    current
                } else {
                    maximum(previous * (1.0f64 - seconds(age) / seconds(width)) + current, 1.0)
                }
            },
        }
    }

    pub open(super) spec fn rolling_at(&self, now: Instant) -> f64 {
        let count = self.count_at(now);
        if count == 0.0f64 || count == -0.0f64 { 0.0 } else { self.rolling_sum as f64 / count }
    }

    pub open(super) spec fn alpha_spec(&self) -> f64 {
        self.alpha
    }

    pub open(super) spec fn window_spec(&self) -> Option<Duration> {
        self.window
    }

    pub open(super) spec fn current_window_count_spec(&self) -> u64 {
        self.curr_window_count
    }

    pub open(super) spec fn last_recording_spec(&self) -> Option<Instant> {
        self.last_recording
    }

    pub open(super) spec fn last_interval_spec(&self) -> Duration {
        self.last_interval
    }

    pub open(super) spec fn last_recorded_units_spec(&self) -> i64 {
        self.last_recorded_units
    }

    pub open(super) spec fn rolling_sum_spec(&self) -> i64 {
        self.rolling_sum
    }

    pub open(super) spec fn is_measured_spec(&self) -> bool {
        self.measured
    }

    pub open(super) spec fn average_units_spec(&self) -> f64 {
        self.average_units
    }

    pub open(super) spec fn unit_variance_spec(&self) -> f64 {
        self.unit_variance
    }

    pub open(super) spec fn unit_trend_spec(&self) -> f64 {
        self.unit_trend
    }

    pub open(super) spec fn unit_standard_deviation_spec(&self) -> f64 {
        sqrt(self.unit_variance)
    }

    pub open(super) spec fn unit_cv_spec(&self) -> f64 {
        cv_spec(self.unit_standard_deviation_spec(), self.average_units)
    }

    pub open(super) spec fn average_interval_spec(&self) -> f64 {
        self.average_interval
    }

    pub open(super) spec fn interval_variance_spec(&self) -> f64 {
        self.interval_variance
    }

    pub open(super) spec fn interval_trend_spec(&self) -> f64 {
        self.interval_trend
    }

    pub open(super) spec fn interval_standard_deviation_spec(&self) -> f64 {
        sqrt(self.interval_variance)
    }

    pub open(super) spec fn interval_cv_spec(&self) -> f64 {
        cv_spec(self.interval_standard_deviation_spec(), self.average_interval)
    }

    pub open(super) spec fn average_units_over_time_spec(&self) -> f64 {
        self.average_rate
    }

    pub open(super) spec fn units_over_time_variance_spec(&self) -> f64 {
        self.rate_variance
    }

    pub open(super) spec fn units_over_time_trend_spec(&self) -> f64 {
        self.rate_trend
    }

    pub open(super) spec fn units_over_time_standard_deviation_spec(&self) -> f64 {
        sqrt(self.rate_variance)
    }

    pub open(super) spec fn units_over_time_cv_spec(&self) -> f64 {
        cv_spec(self.units_over_time_standard_deviation_spec(), self.average_rate)
    }

    pub open(super) spec fn min_units_spec(&self) -> Option<i64> {
        if self.measured { Some(self.min_units) } else { None }
    }

    pub open(super) spec fn max_units_spec(&self) -> Option<i64> {
        if self.measured { Some(self.max_units) } else { None }
    }

    pub open(super) spec fn min_interval_spec(&self) -> Option<i64> {
        if self.measured { Some(self.min_interval) } else { None }
    }

    pub open(super) spec fn max_interval_spec(&self) -> Option<i64> {
        if self.measured { Some(self.max_interval) } else { None }
    }

    pub open(super) spec fn min_units_over_time_spec(&self) -> Option<f64> {
        if self.measured { Some(self.min_rate) } else { None }
    }

    pub open(super) spec fn max_units_over_time_spec(&self) -> Option<f64> {
        if self.measured { Some(self.max_rate) } else { None }
    }
}

} // verus!
