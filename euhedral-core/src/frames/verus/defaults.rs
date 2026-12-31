// verus: proven

use super::box_owner::BoxOwner;
use super::frame_ownership::{discard, dispatch_owner, dispatch_with_discarded_error, success};
use vstd::prelude::*;

verus! {

/// The success operation needs no access to either part of the frame.
proof fn default_execution_preserves_frame_and_header<F, H>(
    tracked frame: F, tracked header: H,
) -> (tracked preserved: (F, H))
    ensures preserved == (frame, header),
{
    assert(call_requires(success::<()>, ()));
    assert forall|result: Result<(), ()>|
        #[trigger] call_ensures(success::<()>, (), result) implies result == Ok(()) by {}
    (frame, header)
}

proof fn default_finalization_forwards_the_same_frame<F, R, C: FnOnce((*mut F, Tracked<BoxOwner<F>>)) -> R>(
    pointer: *mut F, tracked custody: BoxOwner<F>, recycle: C,
)
    requires
        custody.ptr() == pointer, custody.is_init(),
        call_requires(recycle, ((pointer, Tracked(custody)),)),
{
    let args = ((pointer, Tracked(custody)), recycle);
    assert(call_requires(dispatch_owner, args));
    assert forall|result: R| #[trigger] call_ensures(dispatch_owner, args, result)
        implies call_ensures(recycle, ((pointer, Tracked(custody)),), result) by {}
}

proof fn default_error_finalization_forwards_the_same_frame<
    F, E, R, C: FnOnce((*mut F, Tracked<BoxOwner<F>>)) -> R,
>(
    pointer: *mut F, tracked custody: BoxOwner<F>, error: E, recycle: C,
)
    requires
        custody.ptr() == pointer, custody.is_init(),
        call_requires(recycle, ((pointer, Tracked(custody)),)),
{
    let args = ((pointer, Tracked(custody)), error, recycle);
    assert(call_requires(dispatch_with_discarded_error, args));
    assert forall|result: R| #[trigger] call_ensures(dispatch_with_discarded_error, args, result)
        implies call_ensures(recycle, ((pointer, Tracked(custody)),), result) by {}
}

/// The consuming operation accepts any boxed frame. Rust runs its destructor.
proof fn default_recycle_consumes_the_frame<F>(tracked frame: Box<F>) {
    assert(call_requires(discard::<Box<F>>, (frame,)));
}

} // verus!
