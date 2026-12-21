// verus: proven
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::float::{add_result, div_result, integer_result, is_finite};
#[cfg(verus_keep_ghost)]
use super::verus::float_primitives::{
    native_add_result, native_div_result, native_i128_conversion,
};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

verus! {

#[inline]
pub(crate) fn add(left: f64, right: f64) -> (result: f64)
    ensures add_result(left.to_bits_spec(), right.to_bits_spec(), result.to_bits_spec()),
    opens_invariants none
    no_unwind
{
    let result = left + right;
    proof { native_add_result(left, right, result); }
    result
}

#[inline]
pub(crate) fn divide(left: f64, right: f64) -> (result: f64)
    ensures div_result(left.to_bits_spec(), right.to_bits_spec(), result.to_bits_spec()),
    opens_invariants none
    no_unwind
{
    let result = left / right;
    proof { native_div_result(left, right, result); }
    result
}

#[inline]
pub(crate) fn from_i128(source: i128) -> (result: f64)
    ensures integer_result(source as int, result.to_bits_spec()),
    opens_invariants none
    no_unwind
{
    let result = source as f64;
    proof { native_i128_conversion(source, result); }
    result
}

#[inline]
pub(crate) fn finite(value: f64) -> (finite: bool)
    ensures finite == is_finite(value.to_bits_spec()),
    opens_invariants none
    no_unwind
{
    let bits = value.to_bits();
    let magnitude = bits & 0x7fff_ffff_ffff_ffff;
    magnitude < 0x7ff0_0000_0000_0000
}

} // verus!
