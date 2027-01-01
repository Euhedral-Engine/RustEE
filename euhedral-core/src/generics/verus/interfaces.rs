// verus: proven

use super::frame_ownership::on_error as settle_offer;
use super::generic_defaults::{
    absent, direct, forward, ignore, invoke, ready, refuse, request_all, reset,
};
use vstd::prelude::*;

verus! {

proof fn completion_refusal_returns_ownership<C>(callback: C)
    ensures
        call_requires(refuse::<C>, (callback,)),
        forall|reply: Result<(), C>| #[trigger] call_ensures(refuse::<C>, (callback,), reply)
            ==> reply == Err(callback),
{
}

// The sink supplies the identity guarantee. Settlement preserves it.
proof fn a_refused_offer_reaches_the_handler_intact<F, H: FnOnce(F)>(
    frame: F, reply: Result<(), F>, handle: H,
)
    requires reply == Err(frame), handle.requires((frame,)),
    ensures
        call_requires(settle_offer, (reply, handle)),
        call_ensures(settle_offer, (reply, handle), ()) ==> handle.ensures((frame,), ()),
{
}

proof fn serialization_runs_the_supplied_action<A: FnOnce()>(action: A)
    requires action.requires(()),
    ensures
        call_requires(invoke, (action,)),
        call_ensures(invoke, (action,), ()) ==> action.ensures((), ()),
{
}

proof fn pusher_hands_over_the_original_frame<F, H: Fn(F)>(frame: F, push: H)
    requires push.requires((frame,)),
    ensures
        call_requires(forward, (frame, push)),
        call_ensures(forward, (frame, push), ()) ==> push.ensures((frame,), ()),
{
}

proof fn cloning_preserves_placement_and_result<C, T, H: FnOnce(C) -> T>(config: C, place: H)
    requires place.requires((config,)),
    ensures
        call_requires(forward, (config, place)),
        forall|out: T| #[trigger] call_ensures(forward, (config, place), out)
            ==> place.ensures((config,), out),
{
}

proof fn lifecycle_defaults_need_no_attachment_or_work<T>(input: T)
    ensures
        call_requires(ignore::<T>, (input,)),
        call_requires(absent::<T>, ()),
        call_requires(ready, ()),
        call_requires(reset::<T>, (input,)),
        forall|out: Option<T>| #[trigger] call_ensures(absent::<T>, (), out) ==> out.is_none(),
        forall|answer: bool| #[trigger] call_ensures(ready, (), answer) ==> answer,
        forall|count: u64| #[trigger] call_ensures(reset::<T>, (input,), count) ==> count == 0,
{
}

proof fn terminal_requests_unbounded_demand<H: FnOnce(u64)>(request: H)
    requires request.requires((u64::MAX,)),
    ensures
        call_requires(request_all, (request,)),
        call_ensures(request_all, (request,), ()) ==> request.ensures((u64::MAX,), ()),
{
}

proof fn direct_dispatch_needs_a_matching_receiver<T, H: FnOnce() -> T>(matches: bool, handle: H)
    requires matches ==> handle.requires(()),
    ensures
        call_requires(direct, (matches, handle)),
        forall|out: Option<T>| #[trigger] call_ensures(direct, (matches, handle), out)
            ==> out.is_some() == matches && (out.is_some() ==> handle.ensures((), out.unwrap())),
{
}

} // verus!
