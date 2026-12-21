// verus: proven
use vstd::prelude::*;

use native::{catch_drop, drop_value, forget_secondary};

pub(super) use native::{Reset, catch_reset, resume, unwinding};

mod native;

verus! {

#[cold]
pub(super) fn drop_quietly<T>(value: T)
    no_unwind
{
    match catch_drop(value) {
        Ok(()) => {}
        Err(payload) => {
            if let Err(secondary) = catch_drop(payload) {
                forget_secondary(secondary);
            }
        }
    }
}

#[inline]
pub(super) fn recycle_outcome<T>(result: Result<(), T>) -> (returned: bool)
    ensures returned == result.is_ok(),
{
    match result {
        Ok(()) => true,
        Err(rejected) => {
            if unwinding() {
                drop_quietly(rejected);
            } else {
                drop_value(rejected);
            }
            false
        }
    }
}

} // verus!
