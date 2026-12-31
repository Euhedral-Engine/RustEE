// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn settle_offer<F>(
    offered: Result<(), F>,
    on_refusal: impl FnOnce(F),
)
    requires offered matches Err(rejected) ==> on_refusal.requires((rejected,)),
    ensures offered matches Err(rejected) ==> on_refusal.ensures((rejected,), ()),
{
    if let Err(rejected) = offered {
        on_refusal(rejected);
    }
}

pub(super) enum Action<M, P, T> {
    Advance(M),
    Park(P),
    Finish(T),
}

#[inline]
pub(super) fn dispatch<F, M, P, T>(
    frame: F,
    alive: bool,
    decide: impl FnOnce(F) -> (F, Action<M, P, T>),
    abandon: impl FnOnce(F),
    advance: impl FnOnce(F, M),
    park: impl FnOnce(F, P),
    finish: impl FnOnce(F, T),
)
    requires
        alive ==> decide.requires((frame,)),
        !alive ==> abandon.requires((frame,)),
        forall|ready: F, movement: M|
            #[trigger] decide.ensures((frame,), (ready, Action::Advance(movement))) ==>
                advance.requires((ready, movement)),
        forall|ready: F, parker: P|
            #[trigger] decide.ensures((frame,), (ready, Action::Park(parker))) ==>
                park.requires((ready, parker)),
        forall|ready: F, terminal: T|
            #[trigger] decide.ensures((frame,), (ready, Action::Finish(terminal))) ==>
                finish.requires((ready, terminal)),
    ensures
        !alive ==> abandon.ensures((frame,), ()),
        alive ==> exists|ready: F, action: Action<M, P, T>|
            #[trigger] decide.ensures((frame,), (ready, action)) &&
                match action {
                    Action::Advance(movement) => advance.ensures((ready, movement), ()),
                    Action::Park(parker) => park.ensures((ready, parker), ()),
                    Action::Finish(terminal) => finish.ensures((ready, terminal), ()),
                },
{
    if !alive {
        abandon(frame);
        return;
    }
    let (ready, action) = decide(frame);
    match action {
        Action::Advance(movement) => advance(ready, movement),
        Action::Park(parker) => park(ready, parker),
        Action::Finish(terminal) => finish(ready, terminal),
    }
}

} // verus!
