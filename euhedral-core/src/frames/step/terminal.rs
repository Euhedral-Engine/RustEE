// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn retire<F, T, A, P>(
    frame: F,
    terminal: T,
    take: impl FnOnce(F, T) -> (F, A),
    recycle: impl FnOnce(F) -> Result<(), P>,
    report: impl FnOnce(A),
) -> (result: Result<(), P>)
    requires
        take.requires((frame, terminal)),
        forall|ready: F, after: A| #[trigger] take.ensures((frame, terminal), (ready, after)) ==>
            recycle.requires((ready,)) && report.requires((after,)),
    ensures
        exists|ready: F, after: A| #[trigger] take.ensures((frame, terminal), (ready, after))
            && recycle.ensures((ready,), result) && report.ensures((after,), ()),
{
    let (ready, after) = take(frame, terminal);
    let recycled = recycle(ready);
    report(after);
    recycled
}

#[inline]
pub(super) fn reset_and_recycle<F>(
    frame: F,
    reset: impl FnOnce(F) -> F,
    recycle: impl FnOnce(F),
)
    requires
        reset.requires((frame,)),
        forall|ready: F| #[trigger] reset.ensures((frame,), ready) ==>
            recycle.requires((ready,)),
    ensures exists|ready: F| #[trigger] reset.ensures((frame,), ready) &&
        recycle.ensures((ready,), ()),
{
    recycle(reset(frame));
}

} // verus!
