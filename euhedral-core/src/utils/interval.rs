// verus: trusted
//! A nonzero interval contains the same positive value on every read.

use std::num::NonZeroU64;
use vstd::prelude::*;

verus! {

pub uninterp spec fn count(interval: NonZeroU64) -> u64;

#[verifier::external_body]
#[inline]
pub(super) fn get(interval: NonZeroU64) -> (out: u64)
    ensures out > 0, out == count(interval),
{ interval.get() }

#[verifier::external_body]
#[inline]
pub const fn new(value: u64) -> (out: Option<NonZeroU64>)
    ensures
        out.is_some() == (value > 0),
        out.is_some() ==> count(out.unwrap()) == value,
{ NonZeroU64::new(value) }

} // verus!
