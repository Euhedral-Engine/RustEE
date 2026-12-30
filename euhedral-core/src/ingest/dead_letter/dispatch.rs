// verus: proven
//! Only a live frame enters a wrapper. A refusal returns its original payload.

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn try_send<T, R, W>(
    frame: T,
    reason: R,
    alive: impl FnOnce(&T) -> bool,
    wrap: impl FnOnce(T, R) -> W,
    offer: impl FnOnce(W) -> Result<(), W>,
    recover: impl FnOnce(W) -> T,
) -> (result: Result<(), T>)
    requires
        alive.requires((&frame,)),
        wrap.requires((frame, reason)),
        forall|w: W| #[trigger] wrap.ensures((frame, reason), w) ==> offer.requires((w,)),
        forall|w: W, rejected: W| wrap.ensures((frame, reason), w)
            && #[trigger] offer.ensures((w,), Err(rejected)) ==> rejected == w,
        forall|w: W| #[trigger] wrap.ensures((frame, reason), w) ==> recover.requires((w,)),
        forall|w: W, f: T| wrap.ensures((frame, reason), w)
            && #[trigger] recover.ensures((w,), f) ==> f == frame,
    ensures
        result matches Err(f) ==> f == frame,
        result.is_ok() ==> alive.ensures((&frame,), true),
        result.is_ok() ==> exists|w: W| #[trigger] wrap.ensures((frame, reason), w)
            && (exists|accepted: Result<(), W>| accepted.is_ok() && #[trigger] offer.ensures((w,), accepted)),
        result.is_err() ==> alive.ensures((&frame,), false)
            || exists|w: W| #[trigger] wrap.ensures((frame, reason), w)
                && offer.ensures((w,), Err(w)) && recover.ensures((w,), frame),
{
    if !alive(&frame) {
        return Err(frame);
    }
    let wrapper = wrap(frame, reason);
    let result = offer(wrapper);
    if result.is_ok() {
        return Ok(());
    }
    Err(recover(result.unwrap_err()))
}

#[inline]
pub(super) fn execute<T, R>(
    letter: &mut Option<(T, R)>,
    alive: impl FnOnce(&T) -> bool,
    handle: impl FnOnce(T, R),
) -> (delivered: bool)
    requires
        *old(letter) matches Some((f, r)) ==> alive.requires((&f,)) && handle.requires((f, r)),
    ensures
        final(letter).is_none(),
        delivered ==> old(letter).is_some(),
        *old(letter) matches Some((f, r)) ==> alive.ensures((&f,), delivered),
        *old(letter) matches Some((f, r)) ==> (delivered ==> handle.ensures((f, r), ())),
{
    let pending = letter.take();
    if pending.is_none() {
        return false;
    }
    let (frame, reason) = pending.unwrap();
    if !alive(&frame) {
        return false;
    }
    handle(frame, reason);
    true
}

#[inline]
pub(super) fn give_up<T, R, H>(
    frame: T,
    reason: R,
    destination: Option<H>,
    alive: impl FnOnce(&T) -> bool,
    send: impl FnOnce(H, T, R) -> Result<(), T>,
    dispose: impl FnOnce(T),
) -> (sent: bool)
    requires
        alive.requires((&frame,)),
        destination matches Some(h) ==> send.requires((h, frame, reason)),
        forall|h: H, f: T| destination == Some(h) && #[trigger] send.ensures((h, frame, reason), Err(f))
            ==> f == frame,
        dispose.requires((frame,)),
    ensures
        sent ==> destination.is_some() && alive.ensures((&frame,), true),
        sent ==> exists|accepted: Result<(), T>| accepted.is_ok() && #[trigger] send.ensures((destination.unwrap(), frame, reason), accepted),
        !sent ==> dispose.ensures((frame,), ()),
        !sent && destination.is_some() ==> alive.ensures((&frame,), false)
            || send.ensures((destination.unwrap(), frame, reason), Err(frame)),
{
    if destination.is_none() || !alive(&frame) {
        dispose(frame);
        return false;
    }
    let result = send(destination.unwrap(), frame, reason);
    if result.is_ok() {
        return true;
    }
    dispose(result.unwrap_err());
    false
}

} // verus!
