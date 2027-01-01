// verus: trusted
//! Stateless floating-point calculations for one sample or observation.

use super::super::math::ewma;
#[cfg(verus_keep_ghost)]
use super::super::math::ewma_spec;
use vstd::prelude::*;

verus! {

pub(super) uninterp spec fn sqrt(v: f64) -> f64;
pub(super) uninterp spec fn floor(v: f64) -> i64;
pub(super) uninterp spec fn ceil(v: f64) -> i64;
pub(super) uninterp spec fn round(v: f64) -> i64;
pub(super) uninterp spec fn minimum(a: f64, b: f64) -> f64;
pub(super) uninterp spec fn maximum(a: f64, b: f64) -> f64;
pub(super) uninterp spec fn abs(a: f64) -> f64;

#[inline]
#[verifier::external_body]
pub(super) fn validate(alpha: f64)
    ensures alpha > 0.0 && alpha <= 1.0,
{
    assert!(
        alpha > 0.0 && alpha <= 1.0,
        "alpha must be in (0, 1], got {alpha}"
    );
}

#[inline]
#[verifier::external_body]
pub(super) fn sample(n: i64) -> (out: f64)
    ensures out == n as f64,
{
    n as f64
}

#[inline]
#[verifier::external_body]
pub(super) fn count(n: u64) -> (out: f64)
    ensures out == n as f64,
{
    n as f64
}

#[inline]
#[verifier::external_body]
pub(super) fn deviation(variance: f64) -> (out: f64)
    ensures out == sqrt(variance),
{
    variance.sqrt()
}

#[inline]
#[verifier::external_body]
pub(super) fn zero(value: f64) -> (out: bool)
    ensures out == (value == 0.0f64 || value == -0.0f64),
{
    value == 0.0
}

#[inline]
#[verifier::external_body]
pub(super) fn ratio(value: f64, denominator: f64) -> (out: f64)
    ensures out == value / denominator,
{
    value / denominator
}

#[inline]
#[verifier::external_body]
pub(super) fn rate(units: i64, interval: i64) -> (out: f64)
    ensures out == units as f64 / maximum(interval as f64, 1e-9),
{
    units as f64 / (interval as f64).max(1e-9)
}

#[inline]
#[verifier::external_body]
pub(super) fn sum(previous: i64, units: i64, alpha: f64) -> (out: i64)
    ensures out == round((1.0f64 - alpha) * previous as f64 + units as f64),
{
    ((1.0f64 - alpha) * previous as f64 + units as f64).round() as i64
}

#[inline]
#[verifier::external_body]
pub(super) fn exceeds(interval: i64, average: f64, window_ns: u128) -> (out: bool)
    ensures out == (abs(interval as f64 - average) > window_ns as f64),
{
    (interval as f64 - average).abs() > window_ns as f64
}

pub(super) open spec fn moments_spec(
    sample: f64, average: f64, variance: f64, trend: f64, alpha: f64,
) -> (f64, f64) {
    let delta = sample - average;
    let next = (1.0f64 - alpha) * (variance + alpha * delta * delta);
    (next, if next == 0.0f64 || next == -0.0f64 { 0.0 } else { ewma_spec(trend, delta, alpha) })
}

#[inline]
#[verifier::external_body]
pub(super) fn moments(
    sample: f64, average: f64, variance: f64, trend: f64, alpha: f64,
) -> (out: (f64, f64))
    ensures out == moments_spec(sample, average, variance, trend, alpha),
{
    let delta = sample - average;
    let next = (1.0f64 - alpha) * (variance + alpha * delta * delta);
    (next, if next == 0.0f64 { 0.0 } else { ewma(trend, delta, alpha) })
}

pub(super) open spec fn bounds_spec(
    min: i64, max: i64, average: f64, variance: f64,
) -> (i64, i64) {
    let spread = 3.0f64 * sqrt(variance);
    let low = average - spread;
    let high = average + spread;
    (if (min as f64) < low { floor(low) } else { min },
        if (max as f64) > high { ceil(high) } else { max })
}

#[inline]
#[verifier::external_body]
pub(super) fn bounds(
    min: i64, max: i64, average: f64, variance: f64,
) -> (out: (i64, i64))
    ensures out == bounds_spec(min, max, average, variance),
{
    let spread = 3.0f64 * variance.sqrt();
    let (low, high) = (average - spread, average + spread);
    (if (min as f64) < low { low.floor() as i64 } else { min },
        if (max as f64) > high { high.ceil() as i64 } else { max })
}

#[inline]
#[verifier::external_body]
pub(super) fn rate_bounds(
    min: f64, max: f64, average: f64, variance: f64, sample: f64,
) -> (out: (f64, f64))
    ensures
        out.0 == minimum(maximum(min, average - 3.0f64 * sqrt(variance)), sample),
        out.1 == maximum(minimum(max, average + 3.0f64 * sqrt(variance)), sample),
{
    let spread = 3.0f64 * variance.sqrt();
    (min.max(average - spread).min(sample), max.min(average + spread).max(sample))
}

#[inline]
#[verifier::external_body]
pub(super) fn blend(previous: u64, current: u64, elapsed_secs: f64, window_secs: f64) -> (out: f64)
    ensures out == maximum(previous as f64 * (1.0f64 - elapsed_secs / window_secs) + current as f64, 1.0f64),
{
    let progress = elapsed_secs / window_secs;
    let total = previous as f64 * (1.0f64 - progress) + current as f64;
    total.max(1.0f64)
}

} // verus!
