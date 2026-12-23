// verus: proven
use vstd::prelude::*;

use crate::cleanup::{Dropped, QuietDrop, drop_and_record, drop_value};

pub(super) use native::{Reset, ResetCall, catch_reset, unwinding};

mod native;

verus! {

#[allow(dead_code, reason = "return dispositions are used only by proofs")]
pub ghost enum ReturnDisposition<T> {
    Accepted,
    Discarded(T, Dropped<T>),
    DiscardedQuietly(QuietDrop<T>),
}

impl<T> ReturnDisposition<T> {
    pub open spec fn matches(self, result: Result<(), T>, automatic: bool) -> bool {
        match (self, result) {
            (Self::Accepted, Ok(())) => true,
            (Self::Discarded(item, dropped), Err(rejected)) => {
                &&& !automatic
                &&& item == rejected
                &&& dropped.value() == rejected
            }
            (Self::DiscardedQuietly(dropped), Err(rejected)) => dropped.value == rejected && dropped.valid(),
            _ => false,
        }
    }
}

#[inline]
pub(super) fn recycle_outcome<T>(result: Result<(), T>) -> (returned: bool)
    ensures returned == result.is_ok(),
{
    finish_return(result, false).0
}

#[inline]
pub(super) fn finish_return<T>(result: Result<(), T>, automatic: bool)
    -> ((returned, disposal): (bool, Ghost<ReturnDisposition<T>>))
    ensures
        returned == result.is_ok(),
        disposal@.matches(result, automatic),
{
    match result {
        Ok(()) => (true, Ghost(ReturnDisposition::Accepted)),
        Err(rejected) => {
            if automatic || unwinding() {
                let Ghost(dropped) = drop_and_record(rejected);
                (false, Ghost(ReturnDisposition::DiscardedQuietly(dropped)))
            } else {
                let ghost item = rejected;
                let Tracked(dropped) = drop_value(rejected);
                (false, Ghost(ReturnDisposition::Discarded(item, dropped)))
            }
        }
    }
}

} // verus!
