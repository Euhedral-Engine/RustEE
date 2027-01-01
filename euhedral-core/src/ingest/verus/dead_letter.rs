// verus: proven
//! Cleanup after a rejected send and worker dispatch of a delivered wrapper.

use super::contracts::Published;
use super::dispatch::{execute, give_up, try_send};
use super::frame_ownership::{dispatch_owner, dispatch_with_discarded_error};
use super::generic_execution::{dispatch, finish_caught};
use super::ingest_delivery::{Outcome, run};
use super::ingest_queue::{offered, settlement};
use super::transfer::{Destination, Writer};
use crate::frame_ordering::{SwitchRead, ViewSeen, sample_liveness};
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_data_structures::queues::CompactPointer;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::std_bool::AtomicBool;
use vstd::prelude::*;

verus! {

proof fn a_rejected_letter_releases_the_original<T, R, W: CompactPointer, H>(
    frame: T, reason: R, destination: Option<H>, sent: bool,
    count: &ClosableCount, writer: &Writer<W>, before_offer: impl FnOnce(),
    alive: impl Fn(&T) -> bool, send: impl FnOnce(H, T, R) -> Result<(), T>,
    wrap: impl FnOnce(T, R) -> W, offer: impl FnOnce(W) -> Result<(), W>,
    recover: impl FnOnce(W) -> T, dispose: impl FnOnce(T),
)
    requires
        alive.requires((&frame,)), dispose.requires((frame,)),
        wrap.requires((frame, reason)),
        forall|w: W| #[trigger] wrap.ensures((frame, reason), w) ==> offer.requires((w,)) && recover.requires((w,)),
        forall|w: W, reply: Result<(), W>| #[trigger] offer.ensures((w,), reply)
            ==> offered(before_offer, count, writer, Destination::Random, w, reply),
        forall|w: W, f: T| wrap.ensures((frame, reason), w)
            && #[trigger] recover.ensures((w,), f) ==> f == frame,
        destination matches Some(h) ==> send.requires((h, frame, reason)),
        forall|h: H, reply: Result<(), T>| destination == Some(h)
            && #[trigger] send.ensures((h, frame, reason), reply) ==>
            call_ensures(try_send, (frame, reason, alive, wrap, offer, recover), reply),
        call_ensures(give_up, (frame, reason, destination, alive, send, dispose), sent),
    ensures
        !sent ==> dispose.ensures((frame,), ()),
        sent ==> destination.is_some() && alive.ensures((&frame,), true)
            && exists|w: W, r: Published<W>| #[trigger] wrap.ensures((frame, reason), w)
                && #[trigger] r.item() == Some(w) && r.slot_position() >= 0,
        forall|f: T| #[trigger] call_ensures(try_send,
            (frame, reason, alive, wrap, offer, recover), Err(f)) ==> f == frame,
{
    assert forall|w: W, rejected: W| #[trigger] offer.ensures((w,), Err(rejected))
        implies rejected == w by {
        settlement(before_offer, count, writer, Destination::Random, w, Err(rejected));
    }
    let args = (frame, reason, alive, wrap, offer, recover);
    assert(call_requires(try_send, args));
    assert(call_requires(give_up, (frame, reason, destination, alive, send, dispose)));
    if sent {
        let sent_result = choose|r: Result<(), T>| r.is_ok() &&
            #[trigger] send.ensures((destination.unwrap(), frame, reason), r);
        assert(call_ensures(try_send, args, sent_result));
        let (w, reply) = choose|w: W, r: Result<(), W>| wrap.ensures((frame, reason), w)
            && r.is_ok() && #[trigger] offer.ensures((w,), r);
        settlement(before_offer, count, writer, Destination::Random, w, reply);
    }
}

type Letter<T, R> = Option<(T, R)>;

proof fn a_live_wrapper_takes_the_letter_before_recycling<T, R, E, P>(
    switch: &AtomicBool, points: &AtomicPointsTo<bool>, view: &&mut ViewSeen, sample: Ghost<Option<SwitchRead>>,
    frame: T, reason: R, active: &&mut Option<Letter<T, R>>,
    wrapper_alive: impl Fn(&Letter<T, R>) -> bool,
    work: impl Fn(&mut Letter<T, R>) -> Outcome<E, P>,
    alive: impl Fn(&T) -> bool, handle: impl Fn(T, R),
    normal: impl Fn(Letter<T, R>), finish: impl Fn(Letter<T, R>, Outcome<E, P>),
    cancelled: impl Fn(&E) -> bool, failed: impl Fn(Letter<T, R>, E), panicked: impl Fn(Letter<T, R>, P),
    recycle: impl Fn(Letter<T, R>),
    seen: Ghost<Option<(Letter<T, R>, Outcome<E, P>)>>,
)
    requires
        switch.loc() == points.loc(),
        forall|live: bool| #[trigger] wrapper_alive.ensures((&Some((frame, reason)),), live) ==>
            call_ensures(sample_liveness, (Some(switch), Tracked(*view), Tracked(Some(points))), (live, sample)),
        mut_ref_current(*active).is_none(),
        wrapper_alive.requires((&Some((frame, reason)),)),
        forall|letter: &mut Letter<T, R>| #[trigger] work.requires((letter,)),
        forall|letter: Letter<T, R>| #[trigger] normal.requires((letter,)) && recycle.requires((letter,)),
        forall|letter: Letter<T, R>, r: Outcome<E, P>| #[trigger] finish.requires((letter, r)),
        forall|e: &E| #[trigger] cancelled.requires((e,)),
        forall|letter: Letter<T, R>, e: E| #[trigger] failed.requires((letter, e)),
        forall|letter: Letter<T, R>, p: P| #[trigger] panicked.requires((letter, p)),
        alive.requires((&frame,)), handle.requires((frame, reason)),
        forall|letter: &mut Letter<T, R>, r: Outcome<E, P>| *letter == Some((frame, reason))
            && (r matches Ok(Ok(_))) && #[trigger] work.ensures((letter,), r) ==>
            exists|sent: bool| #[trigger] call_ensures(execute, (letter, alive, handle), sent),
        forall|f: Letter<T, R>, r: Outcome<E, P>| #[trigger] finish.ensures((f, r), ()) ==>
            exists|mode: Ghost<bool>| #[trigger] call_ensures(finish_caught,
                (f, r, cancelled, normal, failed, panicked), mode),
        forall|f: Letter<T, R>| #[trigger] normal.ensures((f,), ()) ==> call_ensures(dispatch_owner, (f, recycle), ()),
        forall|f: Letter<T, R>, e: E| #[trigger] failed.ensures((f, e), ()) ==>
            call_ensures(dispatch_with_discarded_error, (f, e, recycle), ()),
        call_ensures(dispatch, (*active, Some((frame, reason)), wrapper_alive, work, normal, finish), seen),
    ensures
        mut_ref_future(*active).is_none(),
        sample@ matches Some(read) && read.recorded_in(*points)
            && read.stopped == seen@.is_none() && read.after == mut_ref_future(*view)@,
        wrapper_alive.ensures((&Some((frame, reason)),), seen@.is_some()),
        seen@.is_none() ==> recycle.ensures((Some((frame, reason)),), ()),
        seen@ matches Some((after, Ok(Ok(_)))) ==> after.is_none() && recycle.ensures((None,), ())
            && (alive.ensures((&frame,), false)
                || (alive.ensures((&frame,), true) && handle.ensures((frame, reason), ()))),
        seen@ matches Some((after, Err(panic))) ==> panicked.ensures((after, panic), ()),
{
    run(Some((frame, reason)), active, wrapper_alive, work, normal, finish, cancelled, failed, panicked, recycle, seen);
    assert(call_requires(sample_liveness, (Some(switch), Tracked(*view), Tracked(Some(points)))));
    if let Some((after, Ok(Ok(_)))) = seen@ {
        let outcome = seen@.unwrap().1;
        let letter = choose|letter: &mut Letter<T, R>| *letter == Some((frame, reason))
            && *final(letter) == after && #[trigger] work.ensures((letter,), outcome);
        assert(call_requires(execute, (letter, alive, handle)));
        assert(after.is_none());
    }
}

} // verus!
