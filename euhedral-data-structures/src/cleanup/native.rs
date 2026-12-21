// verus: trusted
//! Native panic capture and disposal.

use std::any::Any;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub(crate) struct PanicPayload(pub(crate) Box<dyn Any + Send>);

#[verifier::external_body]
pub(super) fn catch_drop<T>(value: T) -> Result<(), PanicPayload>
    no_unwind
{
    catch_unwind(AssertUnwindSafe(move || drop(value))).map_err(PanicPayload)
}

#[verifier::external_body]
pub(crate) fn drop_value<T>(value: T)
{
    drop(value);
}

#[verifier::external_body]
pub(crate) fn resume(payload: PanicPayload) -> !
{
    resume_unwind(payload.0)
}

#[verifier::external_body]
pub(super) fn forget_secondary(payload: PanicPayload)
    opens_invariants none
    no_unwind
{
    forget(payload);
}

} // verus!

pub(crate) fn run_quietly(cleanup: impl FnOnce()) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(cleanup)) {
        super::discard_panic(PanicPayload(payload));
    }
}
