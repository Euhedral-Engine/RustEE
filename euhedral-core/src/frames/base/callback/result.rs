// verus: proven
use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn apply<T, R>(
    payload: &T,
    result: &mut Option<R>,
    call: impl FnOnce(&T) -> R,
)
    requires call.requires((payload,)),
    ensures
        *final(result) matches Some(value) && call.ensures((payload,), value),
{
    *result = Some(call(payload));
}

#[inline]
pub(super) fn finalize<F>(
    frame: F,
    ready: impl FnOnce(&F) -> bool,
    deliver: impl FnOnce(F),
    recycle: impl FnOnce(F),
) -> (receipt: Ghost<bool>)
    requires ready.requires((&frame,)), deliver.requires((frame,)), recycle.requires((frame,)),
    ensures
        ready.ensures((&frame,), receipt@),
        receipt@ ==> deliver.ensures((frame,), ()),
        !receipt@ ==> recycle.ensures((frame,), ()),
{
    let has_result = ready(&frame);
    if has_result {
        deliver(frame);
    } else {
        recycle(frame);
    }
    Ghost(has_result)
}

#[inline]
pub(super) fn clear<R>(result: &mut Option<R>)
    ensures final(result).is_none(),
{
    *result = None;
}

#[inline]
pub(super) fn take<R>(result: &mut Option<R>) -> (value: Option<R>)
    ensures value == *old(result), final(result).is_none(),
{
    result.take()
}

} // verus!
