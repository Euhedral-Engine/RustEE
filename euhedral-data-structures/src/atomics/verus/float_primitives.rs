// verus: trusted
//! Narrow binary64 contracts for the Rust standard library and the native arithmetic relations.

use super::float::{add_result, div_result, integer_result, is_finite, max_result, min_result};
use vstd::float::FloatBitsProperties;
use vstd::float::float_cast_spec;
use vstd::prelude::*;
use vstd::std_specs::ops::add_ensures;
use vstd::std_specs::ops::div_ensures;

verus! {

pub assume_specification [f64::to_bits](value: f64) -> (encoded: u64)
    ensures encoded == value.to_bits_spec()
    opens_invariants none
    no_unwind;

pub assume_specification [f64::from_bits](encoded: u64) -> (value: f64)
    ensures value.to_bits_spec() == encoded
    opens_invariants none
    no_unwind;

pub assume_specification [f64::min](left: f64, right: f64) -> (out: f64)
    requires is_finite(left.to_bits_spec()), is_finite(right.to_bits_spec()),
    ensures min_result(left.to_bits_spec(), right.to_bits_spec(), out.to_bits_spec())
    opens_invariants none
    no_unwind;

pub assume_specification [f64::max](left: f64, right: f64) -> (out: f64)
    requires is_finite(left.to_bits_spec()), is_finite(right.to_bits_spec()),
    ensures max_result(left.to_bits_spec(), right.to_bits_spec(), out.to_bits_spec())
    opens_invariants none
    no_unwind;

pub axiom fn native_add_result(left: f64, right: f64, out: f64)
    requires add_ensures(left, right, out),
    ensures add_result(left.to_bits_spec(), right.to_bits_spec(), out.to_bits_spec()),
;

pub axiom fn native_div_result(left: f64, right: f64, out: f64)
    requires div_ensures(left, right, out),
    ensures div_result(left.to_bits_spec(), right.to_bits_spec(), out.to_bits_spec()),
;

pub axiom fn native_i128_conversion(source: i128, out: f64)
    requires float_cast_spec(source, out),
    ensures integer_result(source as int, out.to_bits_spec()),
;

} // verus!
