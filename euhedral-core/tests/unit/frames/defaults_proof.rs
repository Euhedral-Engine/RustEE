// verus: proven

use super::box_owner::BoxOwner;
use super::frame_ownership::{discard, dispatch_owner, dispatch_with_discarded_error, success};
use vstd::prelude::*;

verus! {

fn default_execution_preserves_frame_and_header<F, H>(
    frame: &mut F,
    header: &mut H,
) -> (result: Result<(), ()>)
    ensures result == Ok(()), *final(frame) == *old(frame), *final(header) == *old(header),
{
    success()
}

fn default_finalization_forwards_the_same_frame<F, R>(
    pointer: *mut F,
    custody: Tracked<BoxOwner<F>>,
    recycle: impl FnOnce((*mut F, Tracked<BoxOwner<F>>)) -> R,
) -> (out: R)
    requires custody@.ptr() == pointer, custody@.is_init(),
        recycle.requires(((pointer, custody),)),
    ensures recycle.ensures(((pointer, custody),), out),
{
    dispatch_owner((pointer, custody), recycle)
}

fn default_error_finalization_forwards_the_same_frame<F, E, R>(
    pointer: *mut F,
    custody: Tracked<BoxOwner<F>>,
    error: E,
    recycle: impl FnOnce((*mut F, Tracked<BoxOwner<F>>)) -> R,
) -> (out: R)
    requires custody@.ptr() == pointer, custody@.is_init(),
        recycle.requires(((pointer, custody),)),
    ensures recycle.ensures(((pointer, custody),), out),
{
    dispatch_with_discarded_error((pointer, custody), error, recycle)
}

fn default_recycle_consumes_the_frame<F>(frame: Box<F>) {
    discard(frame);
}

} // verus!
