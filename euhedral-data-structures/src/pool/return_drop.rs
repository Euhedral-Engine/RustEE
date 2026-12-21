// verus: proven
use vstd::prelude::*;

use crate::cleanup::{drop_quietly, drop_value};

pub(super) use native::{Reset, catch_reset, unwinding};

mod native;

verus! {

#[inline]
pub(super) fn recycle_outcome<T>(result: Result<(), T>) -> (returned: bool)
    ensures returned == result.is_ok(),
{
    finish_return(result, false)
}

#[inline]
pub(super) fn finish_return<T>(result: Result<(), T>, automatic: bool) -> (returned: bool)
    ensures returned == result.is_ok(),
{
    match result {
        Ok(()) => true,
        Err(rejected) => {
            if automatic || unwinding() {
                drop_quietly(rejected);
            } else {
                drop_value(rejected);
            }
            false
        }
    }
}

} // verus!
