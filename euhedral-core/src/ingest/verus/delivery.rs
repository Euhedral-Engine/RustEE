// verus: proven
//! Handoff to an executor using the default run and frame finalizers.

use super::frame_ownership::{dispatch_owner, dispatch_with_discarded_error};
use super::generic_execution::{dispatch, finish_caught};
use vstd::prelude::*;

verus! {

pub(super) type Outcome<E, P> = Result<Result<(), E>, P>;

// Each edge binds the callback to its checked operation on the arguments from dispatch.
pub(super) proof fn run<T, E, P>(
    frame: T, active: &&mut Option<T>,
    alive: impl Fn(&T) -> bool, work: impl Fn(&mut T) -> Outcome<E, P>,
    normal: impl Fn(T), finish: impl Fn(T, Outcome<E, P>),
    cancelled: impl Fn(&E) -> bool, failed: impl Fn(T, E), panicked: impl Fn(T, P),
    recycle: impl Fn(T), seen: Ghost<Option<(T, Outcome<E, P>)>>,
)
    requires
        mut_ref_current(*active).is_none(), alive.requires((&frame,)),
        forall|arg: &mut T| *arg == frame ==> #[trigger] work.requires((arg,)),
        forall|f: T| #[trigger] normal.requires((f,)) && recycle.requires((f,)),
        forall|f: T, r: Outcome<E, P>| #[trigger] finish.requires((f, r)),
        forall|e: &E| #[trigger] cancelled.requires((e,)),
        forall|f: T, e: E| #[trigger] failed.requires((f, e)),
        forall|f: T, p: P| #[trigger] panicked.requires((f, p)),
        call_ensures(dispatch, (*active, frame, alive, work, normal, finish), seen),
        forall|f: T, r: Outcome<E, P>| #[trigger] finish.ensures((f, r), ()) ==>
            exists|mode: Ghost<bool>| #[trigger] call_ensures(finish_caught,
                (f, r, cancelled, normal, failed, panicked), mode),
        forall|f: T| #[trigger] normal.ensures((f,), ()) ==> call_ensures(dispatch_owner, (f, recycle), ()),
        forall|f: T, e: E| #[trigger] failed.ensures((f, e), ()) ==>
            call_ensures(dispatch_with_discarded_error, (f, e, recycle), ()),
    ensures
        mut_ref_future(*active).is_none(),
        alive.ensures((&frame,), seen@.is_some()),
        seen@.is_none() ==> normal.ensures((frame,), ()) && recycle.ensures((frame,), ()),
        seen@ matches Some((after, r)) ==> {
            &&& exists|arg: &mut T| *arg == frame && *final(arg) == after && #[trigger] work.ensures((arg,), r)
            &&& r.is_ok() ==> recycle.ensures((after,), ())
            &&& r == Ok(Ok(())) ==> normal.ensures((after,), ())
            &&& r matches Ok(Err(e)) ==> (cancelled.ensures((&e,), true) && normal.ensures((after,), ()))
                || (cancelled.ensures((&e,), false) && failed.ensures((after, e), ()))
            &&& r matches Err(panic) ==> panicked.ensures((after, panic), ())
        },
{
    assert(call_requires(dispatch, (*active, frame, alive, work, normal, finish)));
    if let Some((after, result)) = seen@ {
        let args = (after, result, cancelled, normal, failed, panicked);
        assert(call_requires(finish_caught, args));
        assert(finish.ensures((after, result), ()));
        let mode = choose|mode: Ghost<bool>| #[trigger] call_ensures(finish_caught, args, mode);
        assert(call_requires(dispatch_owner, (after, recycle)));
        if let Ok(Err(error)) = result {
            assert(call_requires(dispatch_with_discarded_error, (after, error, recycle)));
        }
    } else {
        assert(call_requires(dispatch_owner, (frame, recycle)));
    }
}

} // verus!
