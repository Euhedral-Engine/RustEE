// verus: trusted
//! Native reset and unwind state.

use crate::cleanup::PanicPayload;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::thread::panicking;

use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(in crate::pool) struct Reset<T>(pub(in crate::pool) fn(&mut T));

#[verifier::external_body]
pub(in crate::pool) fn catch_reset<T>(value: &mut T, reset: &Reset<T>) -> Result<(), PanicPayload>
    no_unwind
{
    catch_unwind(AssertUnwindSafe(|| (reset.0)(value))).map_err(PanicPayload)
}

#[verifier::external_body]
pub(in crate::pool) fn unwinding() -> bool
    opens_invariants none
    no_unwind
{
    panicking()
}

} // verus!
