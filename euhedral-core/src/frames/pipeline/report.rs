// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn report<T, S, C>(
    outcome: T,
    slot: Option<S>,
    completion: Option<C>,
    publish: impl FnOnce(S, T),
    complete: impl FnOnce(C),
)
    requires
        slot matches Some(handle) ==> publish.requires((handle, outcome)),
        completion matches Some(callback) ==> complete.requires((callback,)),
    ensures
        slot matches Some(handle) ==> publish.ensures((handle, outcome), ()),
        completion matches Some(callback) ==> complete.ensures((callback,), ()),
{
    if let Some(slot) = slot {
        publish(slot, outcome);
    }
    if let Some(completion) = completion {
        complete(completion);
    }
}

} // verus!
