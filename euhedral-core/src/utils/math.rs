// verus: trusted

use vstd::prelude::*;

verus! {

/// The high 64 bits of the 128-bit product of `a` and `b`.
///
/// Maps a hash onto `0..n` without division: `unsigned_multiply_high(hash, n)`.
#[inline]
pub fn unsigned_multiply_high(a: u64, b: u64) -> (high: u64)
    ensures
        high as int == a as int * b as int / 0x1_0000_0000_0000_0000,
        b > 0 ==> high < b,
{
    assert(a as int * b as int <= u128::MAX as int) by (nonlinear_arith)
        requires 0 <= a <= u64::MAX, 0 <= b <= u64::MAX;
    let product = a as u128 * b as u128;
    let shifted = product >> 64;
    assert(shifted == product / 0x1_0000_0000_0000_0000u128) by (bit_vector)
        requires shifted == product >> 64;
    assert(shifted <= u64::MAX as u128) by (bit_vector)
        requires shifted == product >> 64;
    assert(b > 0 ==> (shifted as int) < b as int) by (nonlinear_arith)
        requires
            0 <= a <= u64::MAX,
            0 <= b <= u64::MAX,
            shifted as int == a as int * b as int / 0x1_0000_0000_0000_0000,
    ;
    shifted as u64
}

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
