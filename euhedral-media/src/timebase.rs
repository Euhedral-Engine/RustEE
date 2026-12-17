//! Time-base conversion. A time base is a [`Rational`] of seconds per tick (`1/90000` for a 90 kHz clock).
//!
//! Thread safety: free functions over value types.

use crate::error::MediaError;
use crate::types::{Rational, Timestamp};

/// Checks that `base` has a non-zero numerator and denominator.
///
/// # Errors
///
/// Returns [`MediaError::InvalidConfig`] naming `what` and the rejected value.
pub fn validate_time_base(base: Rational, what: &str) -> Result<(), MediaError> {
    if base.num == 0 || base.den == 0 {
        return Err(MediaError::InvalidConfig(format!(
            "{what} time base must have a non-zero numerator and denominator, got {}/{}",
            base.num, base.den
        )));
    }
    Ok(())
}

/// Converts `ts` from the time base `from` to the time base `to`, rounding to the nearest tick (halves away from
/// zero).
///
/// # Errors
///
/// Returns [`MediaError::InvalidConfig`] if either base is invalid or the result does not fit in a tick count.
pub fn rescale(ts: Timestamp, from: Rational, to: Rational) -> Result<Timestamp, MediaError> {
    validate_time_base(from, "input")?;
    validate_time_base(to, "output")?;
    let mul = i128::from(from.num) * i128::from(to.den);
    let div = i128::from(from.den) * i128::from(to.num);
    round_div(i128::from(ts.ticks()) * mul, div).map(Timestamp::new)
}

/// The duration of `frames` audio frames at `sample_rate` in ticks of `base`, rounded to the nearest tick.
///
/// # Errors
///
/// Returns [`MediaError::InvalidConfig`] if `sample_rate` is zero, `base` is invalid, or the result overflows.
pub fn frames_to_ticks(frames: u64, sample_rate: u32, base: Rational) -> Result<i64, MediaError> {
    validate_time_base(base, "output")?;
    if sample_rate == 0 {
        return Err(MediaError::InvalidConfig(
            "sample rate must be non-zero, got 0".into(),
        ));
    }
    let div = i128::from(sample_rate) * i128::from(base.num);
    round_div(i128::from(frames) * i128::from(base.den), div)
}

/// `num / div` rounded to the nearest integer, halves away from zero. `div` is positive.
fn round_div(num: i128, div: i128) -> Result<i64, MediaError> {
    let half = div / 2;
    let rounded = if num >= 0 {
        (num + half) / div
    } else {
        (num - half) / div
    };
    i64::try_from(rounded)
        .map_err(|_| MediaError::InvalidConfig("converted timestamp overflows 64 bits".into()))
}

#[cfg(test)]
#[path = "../tests/unit/timebase.rs"]
mod tests;
