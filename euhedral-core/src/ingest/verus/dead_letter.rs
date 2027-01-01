// verus: proven
//! Queue custody after sending a wrapper and the payload liveness check.

use super::dispatch::{execute, give_up, try_send};
use super::ingest_queue::{Attempt, offered, settlement};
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
    selected: Option<(W, Result<(), W>, Attempt<W>, &ClosableCount, &Writer<W>)>,
    before_offer: impl FnOnce(),
    alive: impl FnOnce(&T) -> bool, check: impl FnOnce(&T) -> bool,
    send: impl FnOnce(H, T, R) -> Result<(), T>,
    wrap: impl FnOnce(T, R) -> W, offer: impl FnOnce(W) -> Result<(), W>,
    recover: impl FnOnce(W) -> T, dispose: impl FnOnce(T),
)
    requires
        alive.requires((&frame,)), check.requires((&frame,)), dispose.requires((frame,)),
        selected.is_some() ==> destination.is_some()
            && !alive.ensures((&frame,), false) && !check.ensures((&frame,), false),
        selected.is_none() ==> destination.is_none()
            || !alive.ensures((&frame,), true) || !check.ensures((&frame,), true),
        wrap.requires((frame, reason)),
        forall|w: W| #[trigger] wrap.ensures((frame, reason), w) ==> offer.requires((w,)) && recover.requires((w,)),
        forall|w: W, reply: Result<(), W>| wrap.ensures((frame, reason), w)
            && #[trigger] offer.ensures((w,), reply) ==> match selected {
                Some((wrapper, result, a, count, writer)) => wrapper == w && result == reply
                    && offered(before_offer, count, writer, Destination::Random, w, reply, a),
                None => reply.is_err() ==> reply == Err(w),
            },
        forall|w: W, f: T| wrap.ensures((frame, reason), w)
            && #[trigger] recover.ensures((w,), f) ==> f == frame,
        destination matches Some(h) ==> send.requires((h, frame, reason)),
        forall|h: H, reply: Result<(), T>| destination == Some(h)
            && #[trigger] send.ensures((h, frame, reason), reply) ==>
            call_ensures(try_send, (frame, reason, check, wrap, offer, recover), reply),
        call_ensures(give_up, (frame, reason, destination, alive, send, dispose), sent),
    ensures
        !sent ==> dispose.ensures((frame,), ()),
        sent ==> selected.is_some() && destination.is_some()
            && alive.ensures((&frame,), true) && check.ensures((&frame,), true),
        selected.is_none() && destination.is_some() ==> alive.ensures((&frame,), false)
            || send.ensures((destination.unwrap(), frame, reason), Err(frame)),
        selected matches Some((w, reply, a, count, writer)) ==> {
            &&& sent ==> exists|r: Result<(), T>| r.is_ok()
                && #[trigger] send.ensures((destination.unwrap(), frame, reason), r)
            &&& !sent ==> send.ensures((destination.unwrap(), frame, reason), Err(frame))
            &&& wrap.ensures((frame, reason), w) && offer.ensures((w,), reply)
            &&& offered(before_offer, count, writer, Destination::Random, w, reply, a)
            &&& sent == reply.is_ok()
            &&& sent ==> a.5.2@.1.instance_id() == count.id()
            &&& sent ==> a.5.1@.is_some() && a.5.1@.unwrap().item() == Some(w)
                && mut_ref_current(a.1).sessions[a.5.0@ as int].published_offer(&a.5.1@.unwrap(), w)
                && a.5.1@.unwrap().completed_at() == mut_ref_future(a.3)@
            &&& !sent ==> reply == Err(w) && a.5.1@.is_none() && recover.ensures((w,), frame)
                && mut_ref_future(a.0).events() == mut_ref_current(a.0).events()
        },
        forall|f: T| #[trigger] call_ensures(try_send,
            (frame, reason, check, wrap, offer, recover), Err(f)) ==> f == frame,
{
    assert forall|w: W, rejected: W| wrap.ensures((frame, reason), w)
        && #[trigger] offer.ensures((w,), Err(rejected)) implies rejected == w by {
        if let Some((_, _, a, count, writer)) = selected {
            settlement(before_offer, count, writer, Destination::Random, w, Err(rejected), a);
        }
    }
    let args = (frame, reason, check, wrap, offer, recover);
    assert(call_requires(try_send, args));
    assert(call_requires(give_up, (frame, reason, destination, alive, send, dispose)));
    if sent {
        let sent_result = choose|r: Result<(), T>| r.is_ok() &&
            #[trigger] send.ensures((destination.unwrap(), frame, reason), r);
        assert(call_ensures(try_send, args, sent_result));
        let (w, reply) = choose|w: W, r: Result<(), W>| wrap.ensures((frame, reason), w)
            && r.is_ok() && #[trigger] offer.ensures((w,), r);
        assert(selected.is_some());
        let (_, _, a, count, writer) = selected.unwrap();
        settlement(before_offer, count, writer, Destination::Random, w, reply, a);
    } else if destination.is_some() && !alive.ensures((&frame,), false) {
        assert(call_ensures(try_send, args, Err(frame)));
        if let Some((_, _, a, count, writer)) = selected {
            let w = choose|w: W| #[trigger] wrap.ensures((frame, reason), w)
                && offer.ensures((w,), Err(w)) && recover.ensures((w,), frame);
            settlement(before_offer, count, writer, Destination::Random, w, Err(w), a);
        }
    }
}

proof fn handling_a_letter_observes_the_payload_switch<T, R>(
    switch: Option<&AtomicBool>, points: Option<&AtomicPointsTo<bool>>,
    view: &&mut ViewSeen, sample: Ghost<Option<SwitchRead>>,
    frame: T, reason: R, letter: &&mut Option<(T, R)>, sent: bool,
    alive: impl FnOnce(&T) -> bool, handle: impl FnOnce(T, R),
)
    requires
        switch matches Some(s) ==> points.is_some() && s.loc() == points.unwrap().loc(),
        mut_ref_current(*letter) == Some((frame, reason)),
        alive.requires((&frame,)), handle.requires((frame, reason)),
        forall|live: bool| #[trigger] alive.ensures((&frame,), live) ==>
            call_ensures(sample_liveness, (switch, Tracked(*view), Tracked(points)), (live, sample)),
        call_ensures(execute, (*letter, alive, handle), sent),
    ensures
        mut_ref_future(*letter).is_none(),
        switch.is_none() ==> sent && sample@.is_none(),
        switch.is_some() ==> (sample@ matches Some(read) && read.recorded_in(*points.unwrap())
            && read.stopped == !sent && read.after == mut_ref_future(*view)@),
        sent ==> handle.ensures((frame, reason), ()),
{
    assert(call_requires(execute, (*letter, alive, handle)));
    assert(call_requires(sample_liveness, (switch, Tracked(*view), Tracked(points))));
}

} // verus!
