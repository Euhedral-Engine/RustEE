// verus: proven
//! Exact integer coefficients for IEEE 754 binary64 rounding.

use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn sign_mask() -> u64 { 0x8000_0000_0000_0000 }
pub open spec fn infinity() -> u64 { 0x7ff0_0000_0000_0000 }
pub open spec fn max_finite() -> u64 { 0x7fef_ffff_ffff_ffff }

pub open spec fn abs_word(word: u64) -> u64 {
    word & 0x7fff_ffff_ffff_ffff
}

pub open spec fn is_negative(word: u64) -> bool {
    (word & sign_mask()) != 0
}

pub open spec fn is_zero(word: u64) -> bool {
    abs_word(word) == 0
}

pub open spec fn is_nan(word: u64) -> bool {
    abs_word(word) > infinity()
}

pub open spec fn is_infinite(word: u64) -> bool {
    abs_word(word) == infinity()
}

pub open spec fn is_finite(word: u64) -> bool {
    abs_word(word) < infinity()
}

/// The magnitude of a finite number, in units of the smallest subnormal, 2^-1074.
pub open spec fn coefficient(word: u64) -> nat {
    let exponent = ((word >> 52) & 0x7ff) as nat;
    let fraction = (word & 0x000f_ffff_ffff_ffff) as nat;
    if exponent == 0 {
        fraction
    } else {
        ((0x0010_0000_0000_0000 + fraction) * pow2((exponent - 1) as nat)) as nat
    }
}

pub open spec fn signed_coefficient(word: u64) -> int {
    if is_negative(word) { -(coefficient(word) as int) } else { coefficient(word) as int }
}

pub open spec fn absolute(value: int) -> nat {
    if value < 0 { (-value) as nat } else { value as nat }
}

/// Rounds a nonnegative rational coefficient. The midpoint belongs to the even word.
pub open spec fn rounds_to(numerator: nat, denominator: nat, magnitude: u64) -> bool {
    &&& denominator > 0
    &&& if magnitude == infinity() {
        2 * numerator >= (coefficient(max_finite()) + pow2(2098)) * denominator
    } else {
        let here = coefficient(magnitude);
        let before = coefficient((magnitude - 1) as u64);
        let after = if magnitude == max_finite() {
            pow2(2098)
        } else {
            coefficient((magnitude + 1) as u64)
        };
        let twice = 2 * numerator;
        let even = (magnitude & 1) == 0;
        let lower = (before + here) * denominator;
        let upper = (here + after) * denominator;
        &&& magnitude <= max_finite()
        &&& (magnitude == 0 || lower < twice || (even && lower == twice))
        &&& (twice < upper || (even && twice == upper))
    }
}

pub open spec fn add_result(left: u64, right: u64, result: u64) -> bool {
    if is_nan(left) || is_nan(right)
        || (is_infinite(left) && is_infinite(right) && is_negative(left) != is_negative(right))
    {
        is_nan(result)
    } else if is_infinite(left) {
        result == left
    } else if is_infinite(right) {
        result == right
    } else {
        let sum = signed_coefficient(left) + signed_coefficient(right);
        if sum == 0 {
            is_zero(result) && (is_negative(result) == (left == sign_mask() && right == sign_mask()))
        } else {
            is_negative(result) == (sum < 0) && rounds_to(absolute(sum), 1, abs_word(result))
        }
    }
}

pub open spec fn div_result(left: u64, right: u64, result: u64) -> bool {
    if is_nan(left) || is_nan(right)
        || (is_zero(left) && is_zero(right))
        || (is_infinite(left) && is_infinite(right))
    {
        is_nan(result)
    } else {
        &&& is_negative(result) == (is_negative(left) != is_negative(right))
        &&& if is_infinite(left) || is_zero(right) {
            is_infinite(result)
        } else if is_zero(left) || is_infinite(right) {
            is_zero(result)
        } else {
            rounds_to((coefficient(left) * pow2(1074)) as nat, coefficient(right), abs_word(result))
        }
    }
}

pub open spec fn integer_result(value: int, result: u64) -> bool {
    &&& is_negative(result) == (value < 0)
    &&& rounds_to((absolute(value) * pow2(1074)) as nat, 1, abs_word(result))
}

pub open spec fn min_result(left: u64, right: u64, result: u64) -> bool {
    &&& (result == left || result == right)
    &&& signed_coefficient(result) <= signed_coefficient(left)
    &&& signed_coefficient(result) <= signed_coefficient(right)
}

pub open spec fn max_result(left: u64, right: u64, result: u64) -> bool {
    &&& (result == left || result == right)
    &&& signed_coefficient(result) >= signed_coefficient(left)
    &&& signed_coefficient(result) >= signed_coefficient(right)
}

} // verus!
