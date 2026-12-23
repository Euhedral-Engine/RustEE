// verus: trusted
//! Native reset and unwind state.

use crate::cleanup::PanicPayload;
#[cfg(verus_keep_ghost)]
use crate::cleanup::caught_panic;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::thread::panicking;

use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Reset<T>(pub(in crate::pool) fn(&mut T));

#[allow(dead_code, reason = "reset receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub ghost struct ResetCall<T> {
    pub callback: Reset<T>,
    pub input: T,
    pub output: T,
    pub failure: Option<PanicPayload>,
}

#[verifier::external_body]
pub(in crate::pool) fn catch_reset<T>(value: &mut T, reset: &Reset<T>)
    -> ((result, observed): (Result<(), PanicPayload>, Ghost<ResetCall<T>>))
    ensures
        observed@.callback == *reset,
        observed@.input == *old(value),
        observed@.output == *final(value),
        result matches Err(payload) ==> observed@.failure == Some(payload),
        result.is_ok() ==> observed@.failure.is_none(),
        result matches Err(payload) ==> caught_panic(payload),
    no_unwind
{
    let ghost input = *value;
    let result = catch_unwind(AssertUnwindSafe(|| (reset.0)(value))).map_err(PanicPayload);
    let ghost failure = match result { Err(payload) => Some(payload), Ok(()) => None };
    let ghost observed = ResetCall { callback: *reset, input, output: *value, failure };
    (result, Ghost(observed))
}

#[verifier::external_body]
pub(in crate::pool) fn unwinding() -> bool
    opens_invariants none
    no_unwind
{
    panicking()
}

} // verus!
