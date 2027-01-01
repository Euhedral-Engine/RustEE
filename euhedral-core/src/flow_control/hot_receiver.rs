// verus: proven
#[cfg(not(verus_keep_ghost))]
use crate::frames::FrameBox;
#[cfg(not(verus_keep_ghost))]
use crate::generics::FramePusher;
#[cfg(not(verus_keep_ghost))]
use crate::utils::spin_wait;
#[cfg(verus_keep_ghost)]
use crate::verus::spin_wait;
use vstd::prelude::*;

verus! {

/// What a [`PushHook`] did with a frame.
pub enum Response<T> {
    /// The frame was taken.
    Ok,
    /// The frame could not be taken yet; it is handed back to be offered again.
    Retry(T),
    /// The frame is refused; it is dropped plainly.
    Cancel(T),
    /// The frame is refused and its work stopped: it is killed, then dropped plainly.
    Terminate(T),
}

#[inline]
fn split_response<T>(response: Response<T>) -> (split: Result<Response<T>, T>)
    ensures match response {
        Response::Retry(frame) => split == Err(frame),
        _ => split == Ok(response),
    },
{
    match response {
        Response::Retry(frame) => Err(frame),
        terminal => Ok(terminal),
    }
}

#[inline]
fn offer<T>(frame: T, hook: impl Fn(T) -> Response<T>)
    -> ((terminal, trace): (Response<T>, Ghost<Seq<T>>))
    requires forall|pending: T| #[trigger] hook.requires((pending,)),
    ensures
        !(terminal is Retry),
        trace@.len() > 0,
        trace@[0] == frame,
        forall|i: int| 0 <= i < trace@.len() - 1 ==>
            #[trigger] hook.ensures((trace@[i],), Response::Retry(trace@[i + 1])),
        hook.ensures((trace@.last(),), terminal),
{
    let attempt = |pending: T| -> (split: Result<Response<T>, T>)
        requires hook.requires((pending,)),
        ensures match split {
            Ok(terminal) => !(terminal is Retry) && hook.ensures((pending,), terminal),
            Err(returned) => hook.ensures((pending,), Response::Retry(returned)),
        },
    {
        split_response(hook(pending))
    };
    let (terminal, Ghost(trace)) = spin_wait::retry(frame, attempt);
    proof {
        assert forall|i: int| 0 <= i < trace.len() - 1 implies
            #[trigger] hook.ensures((trace[i],), Response::Retry(trace[i + 1])) by {
            assert(attempt.ensures((trace[i],), Err(trace[i + 1])));
        }
    }
    (terminal, Ghost(trace))
}

#[inline]
fn push_with<T>(
    frame: T,
    hook: impl Fn(T) -> Response<T>,
    terminate: impl FnOnce(T),
)
    requires
        forall|pending: T| #[trigger] hook.requires((pending,)),
        forall|refused: T| #[trigger] terminate.requires((refused,)),
    ensures exists|trace: Seq<T>, response: Response<T>|
        trace.len() > 0
        && trace[0] == frame
        && (forall|i: int| 0 <= i < trace.len() - 1 ==>
            #[trigger] hook.ensures((trace[i],), Response::Retry(trace[i + 1])))
        && #[trigger] hook.ensures((trace.last(),), response)
        && !(response is Retry)
        && (response matches Response::Terminate(refused) ==> terminate.ensures((refused,), ())),
{
    let (terminal, Ghost(_trace)) = offer(frame, hook);
    if let Response::Terminate(refused) = terminal {
        terminate(refused);
    }
    proof { assert(hook.ensures((_trace.last(),), terminal)); }
}

} // verus!

/// The decision behind a [`LatticeHotReceiver`]: takes, defers or refuses each frame.
#[cfg(not(verus_keep_ghost))]
pub trait PushHook<T>: Send + Sync {
    fn hook_on_push(&self, frame: T) -> Response<T>;
}

/// A [`FramePusher`] that offers each frame to its [`PushHook`] until the hook stops asking for a
/// retry, backing off between attempts the way [`spin_wait::await_while`] does.
#[cfg(not(verus_keep_ghost))]
pub struct LatticeHotReceiver<H> {
    hook: H,
}

#[cfg(not(verus_keep_ghost))]
impl<H> LatticeHotReceiver<H> {
    pub fn new(hook: H) -> Self {
        Self { hook }
    }

    pub fn hook(&self) -> &H {
        &self.hook
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T, H> FramePusher<T> for LatticeHotReceiver<H>
where
    T: Into<FrameBox>,
    H: PushHook<T>,
{
    fn push(&self, frame: T) {
        push_with(
            frame,
            |pending| self.hook.hook_on_push(pending),
            |refused| {
                let mut frame: FrameBox = refused.into();
                frame.kill();
            },
        );
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/hot_receiver.rs"]
mod tests;
