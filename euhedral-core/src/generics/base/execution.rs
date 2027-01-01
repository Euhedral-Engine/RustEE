// verus: proven

use vstd::prelude::*;

verus! {

#[verifier::prophetic]
pub(super) open spec fn dispatched<F, R>(
    frame: F,
    alive: impl Fn(&F) -> bool,
    work: impl Fn(&mut F) -> R,
    dead: impl Fn(F),
    finish: impl Fn(F, R),
    seen: Option<(F, R)>,
) -> bool {
    &&& alive.ensures((&frame,), seen.is_some())
    &&& match seen {
        None => dead.ensures((frame,), ()),
        Some((after, result)) => {
            &&& exists|arg: &mut F| *arg == frame && *final(arg) == after
                && #[trigger] work.ensures((arg,), result)
            &&& finish.ensures((after, result), ())
        },
    }
}

// The slot owns the live frame only while the body can unwind.
#[inline]
pub(super) fn dispatch<F, R>(
    active: &mut Option<F>,
    frame: F,
    alive: impl Fn(&F) -> bool,
    work: impl Fn(&mut F) -> R,
    dead: impl Fn(F),
    finish: impl Fn(F, R),
) -> (seen: Ghost<Option<(F, R)>>)
    requires
        old(active).is_none(),
        alive.requires((&frame,)),
        forall|arg: &mut F| *arg == frame ==> #[trigger] work.requires((arg,)),
        dead.requires((frame,)),
        forall|after: F, result: R| #[trigger] finish.requires((after, result)),
    ensures
        final(active).is_none(),
        dispatched(frame, alive, work, dead, finish, seen@),
{
    if !alive(&frame) {
        dead(frame);
        return Ghost(None);
    }
    let slot = active.insert(frame);
    let result = work(slot);
    let after = active.take().expect("active holds the frame just inserted");
    finish(after, result);
    Ghost(Some((after, result)))
}

#[inline]
pub(super) fn finish<F, E>(
    frame: F,
    result: Result<(), E>,
    cancelled: impl FnOnce(&E) -> bool,
    normal: impl FnOnce(F),
    failed: impl FnOnce(F, E),
) -> (ordinary: Ghost<bool>)
    requires
        normal.requires((frame,)),
        result matches Err(error) ==> cancelled.requires((&error,)) && failed.requires((frame, error)),
    ensures
        result.is_ok() ==> ordinary@,
        result matches Err(error) ==> cancelled.ensures((&error,), ordinary@),
        ordinary@ ==> normal.ensures((frame,), ()),
        !ordinary@ ==> result.is_err() && failed.ensures((frame, result.unwrap_err()), ()),
{
    let Err(error) = result else {
        normal(frame);
        return Ghost(true);
    };
    if cancelled(&error) {
        normal(frame);
        Ghost(true)
    } else {
        failed(frame, error);
        Ghost(false)
    }
}

#[inline]
pub(super) fn finish_caught<F, E, P>(
    frame: F,
    outcome: Result<Result<(), E>, P>,
    cancelled: impl FnOnce(&E) -> bool,
    normal: impl FnOnce(F),
    failed: impl FnOnce(F, E),
    panicked: impl FnOnce(F, P),
) -> (ordinary: Ghost<bool>)
    requires
        normal.requires((frame,)),
        outcome matches Ok(Err(error)) ==> cancelled.requires((&error,)) && failed.requires((frame, error)),
        outcome matches Err(panic) ==> panicked.requires((frame, panic)),
    ensures
        outcome matches Ok(Ok(_)) ==> ordinary@,
        outcome matches Ok(Err(error)) ==> cancelled.ensures((&error,), ordinary@)
            && (!ordinary@ ==> failed.ensures((frame, error), ())),
        outcome matches Err(panic) ==> !ordinary@ && panicked.ensures((frame, panic), ()),
        ordinary@ ==> normal.ensures((frame,), ()),
{
    match outcome {
        Ok(result) => finish(frame, result, cancelled, normal, failed),
        Err(panic) => {
            panicked(frame, panic);
            Ghost(false)
        },
    }
}

#[inline]
pub(super) fn recover<F, P>(
    active: &mut Option<F>,
    outcome: Result<(), P>,
    failed: impl FnOnce(F, P),
    report: impl FnOnce(P),
) -> (resume: bool)
    requires
        outcome.is_ok() ==> old(active).is_none(),
        outcome matches Err(panic) ==> match *old(active) {
            Some(frame) => failed.requires((frame, panic)),
            None => report.requires((panic,)),
        },
    ensures
        resume == outcome.is_err(),
        final(active).is_none(),
        outcome matches Err(panic) ==> match *old(active) {
            Some(frame) => failed.ensures((frame, panic), ()),
            None => report.ensures((panic,), ()),
        },
{
    let Err(panic) = outcome else {
        return false;
    };
    match active.take() {
        Some(frame) => failed(frame, panic),
        None => report(panic),
    }
    true
}

#[inline]
pub(super) fn report_unwind<P>(result: Result<(), P>, log: impl FnOnce(P))
    requires result matches Err(panic) ==> log.requires((panic,)),
    ensures result matches Err(panic) ==> log.ensures((panic,), ()),
{
    if let Err(panic) = result {
        log(panic);
    }
}

} // verus!
