// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn report<T, S, C>(
    outcome: T,
    slot: Option<S>,
    completion: Option<C>,
    publish: impl FnOnce(S, T, Option<C>) -> Option<C>,
    complete: impl FnOnce(C),
)
    requires
        slot matches Some(handle) ==> publish.requires((handle, outcome, completion)),
        slot.is_none() ==> (completion matches Some(callback) ==> complete.requires((callback,))),
        forall|handle: S, receipt: Option<C>|
            #[trigger] publish.ensures((handle, outcome, completion), receipt) ==>
                receipt == completion &&
                (receipt matches Some(callback) ==> complete.requires((callback,))),
    ensures
        slot matches Some(handle) ==> publish.ensures((handle, outcome, completion), completion),
        completion matches Some(callback) ==> complete.ensures((callback,), ()),
{
    let receipt = match slot {
        Some(slot) => publish(slot, outcome, completion),
        None => completion,
    };
    if let Some(completion) = receipt {
        complete(completion);
    }
}

} // verus!
