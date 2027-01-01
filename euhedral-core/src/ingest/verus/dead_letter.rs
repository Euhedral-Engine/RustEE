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
            ==> exists|a: Attempt<W>| #[trigger] offered(before_offer, count, writer, Destination::Random, w, reply, a),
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
            && (exists|w: W, a: Attempt<W>, reply: Result<(), W>| reply.is_ok() && wrap.ensures((frame, reason), w)
                && #[trigger] offered(before_offer, count, writer, Destination::Random, w, reply, a)
                && a.5.1@.is_some() && a.5.1@.unwrap().item() == Some(w)
                && mut_ref_current(a.1).sessions[a.5.0@ as int].published_offer(&a.5.1@.unwrap(), w)
                && a.5.1@.unwrap().completed_at() == mut_ref_future(a.3)@),
        forall|f: T| #[trigger] call_ensures(try_send,
            (frame, reason, alive, wrap, offer, recover), Err(f)) ==> f == frame,
{
    assert forall|w: W, rejected: W| #[trigger] offer.ensures((w,), Err(rejected))
        implies rejected == w by {
        let attempt = choose|a: Attempt<W>| #[trigger] offered(before_offer, count, writer, Destination::Random, w, Err(rejected), a);
        settlement(before_offer, count, writer, Destination::Random, w, Err(rejected), attempt);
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
        let attempt = choose|a: Attempt<W>| #[trigger] offered(before_offer, count, writer, Destination::Random, w, reply, a);
        settlement(before_offer, count, writer, Destination::Random, w, reply, attempt);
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
