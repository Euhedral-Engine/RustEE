// verus: trusted
//! Single native reset, destructor, and panic operations.

use std::any::Any;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::thread::panicking;

use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub(in crate::pool) struct PanicPayload(Box<dyn Any + Send>);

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
pub(super) fn catch_drop<T>(value: T) -> Result<(), PanicPayload>
    no_unwind
{
    catch_unwind(AssertUnwindSafe(move || drop(value))).map_err(PanicPayload)
}

#[verifier::external_body]
pub(super) fn drop_value<T>(value: T)
{
    drop(value);
}

#[verifier::external_body]
pub(in crate::pool) fn unwinding() -> bool
    opens_invariants none
    no_unwind
{
    panicking()
}

#[verifier::external_body]
pub(super) fn forget_secondary(payload: PanicPayload)
    opens_invariants none
    no_unwind
{
    forget(payload);
}

#[verifier::external_body]
pub(in crate::pool) fn resume(payload: PanicPayload) -> !
{
    resume_unwind(payload.0)
}

} // verus!
