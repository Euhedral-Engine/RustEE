// verus: trusted

use vstd::prelude::*;

/// The high 64 bits of the 128-bit product of `a` and `b`.
///
/// Maps a hash onto `0..n` without division or bias: `unsigned_multiply_high(hash, n)`.
#[inline]
pub fn unsigned_multiply_high(a: u64, b: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) >> 64) as u64
}

verus! {

pub open spec fn ewma_spec(current: f64, next: f64, alpha: f64) -> f64 {
    current * (1.0f64 - alpha) + next * alpha
}

/// An exponentially weighted moving average step: moves `current` toward `next` by `alpha`.
#[inline]
#[verifier::external_body]
pub fn ewma(current: f64, next: f64, alpha: f64) -> (out: f64)
    ensures out == ewma_spec(current, next, alpha),
{
    current * (1.0f64 - alpha) + next * alpha
}

} // verus!

/// [`ewma`] on integers, truncating the result toward zero (saturating at the `i64` range).
#[inline]
pub fn ewma_i64(current: i64, next: i64, alpha: f64) -> i64 {
    ewma(current as f64, next as f64, alpha) as i64
}

#[cfg(test)]
#[path = "../../tests/unit/utils/math.rs"]
mod tests;
