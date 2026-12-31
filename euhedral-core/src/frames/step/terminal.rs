// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn retire<F, T, A, P>(
    frame: F,
    terminal: T,
    take: impl FnOnce(F, T) -> (F, A),
    recycle: impl FnOnce(F, A) -> (Result<(), P>, A),
    report: impl FnOnce(A),
) -> (result: Result<(), P>)
    requires
        take.requires((frame, terminal)),
        forall|ready: F, after: A| #[trigger] take.ensures((frame, terminal), (ready, after)) ==>
            recycle.requires((ready, after)),
        forall|ready: F, after: A, outcome: Result<(), P>, receipt: A|
            take.ensures((frame, terminal), (ready, after)) &&
                #[trigger] recycle.ensures((ready, after), (outcome, receipt)) ==>
                receipt == after && report.requires((receipt,)),
    ensures
        exists|ready: F, after: A| #[trigger] take.ensures((frame, terminal), (ready, after))
            && recycle.ensures((ready, after), (result, after)) && report.ensures((after,), ()),
{
    let (ready, after) = take(frame, terminal);
    let (recycled, receipt) = recycle(ready, after);
    report(receipt);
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
