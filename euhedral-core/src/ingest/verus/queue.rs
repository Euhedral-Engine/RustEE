// verus: proven
//! Counted publication, partition stop and receiver handoff.

use super::contracts::{
    Batches, Drains, Offers, Prefixes, Published, Settlement, Visits, Writers, scan,
};
use super::transfer::{
    _VERUS_VERIFIED_deliver, _VERUS_VERIFIED_publish_counted, Destination, Reader, Writer,
    stop_before_handoff,
};
use euhedral_data_structures::atomics::{ClosableCount, Leaving, LeavingHandle};
use euhedral_data_structures::queues::partitioned::{DrainCredits, OfferBudget};
use euhedral_data_structures::queues::{CompactPointer, Single};
use euhedral_data_structures::sync::ClaimGuard;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

type Receipt<T> = (Ghost<usize>, Tracked<Option<Published<T>>>, Tracked<Settlement>);

pub(super) type Attempt<'a, T> = (
    &'a mut Offers<T>, &'a mut Writers<T>, &'a mut Map<int, OfferBudget>, &'a mut ViewSeen,
    int, Receipt<T>,
);

// Native callers supply the arguments and returned receipt of each counted publication.
#[verifier::prophetic]
pub(super) open spec fn offered<T: CompactPointer>(
    before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>,
    destination: Destination, frame: T, result: Result<(), T>, attempt: Attempt<T>,
) -> bool {
    let args = (count, frame, writer, destination, before_offer, Tracked(attempt.0), Tracked(attempt.1),
        Tracked(attempt.2), Tracked(attempt.3), Ghost(attempt.4), Tracked(None));
    &&& call_requires(_VERUS_VERIFIED_publish_counted, args)
    &&& call_ensures(_VERUS_VERIFIED_publish_counted, args, (result, attempt.5))
}

pub(super) proof fn settlement<T: CompactPointer>(
    before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>,
    destination: Destination, frame: T, result: Result<(), T>, attempt: Attempt<T>,
)
    requires offered(before_offer, count, writer, destination, frame, result, attempt),
    ensures
        result.is_err() ==> result == Err(frame) && attempt.5.1@.is_none()
            && mut_ref_future(attempt.0).events() == mut_ref_current(attempt.0).events()
            && mut_ref_future(attempt.2) == mut_ref_current(attempt.2),
        result.is_ok() ==> {
            let p = attempt.5.0@;
            let r = attempt.5.1@.unwrap();
            &&& attempt.5.1@.is_some() && r.item() == Some(frame) && r.slot_position() >= 0
            &&& attempt.5.2@.1.instance_id() == count.id() && attempt.5.2@.0.is_ok()
            &&& p < writer.producer_partitions().len()
            &&& destination.recorded(&mut_ref_current(attempt.0), &mut_ref_future(attempt.0),
                writer.producer_partitions(), p, frame)
            &&& mut_ref_current(attempt.1).sessions.contains_key(p as int)
            &&& mut_ref_current(attempt.1).sessions[p as int].published_offer(&r, frame)
            &&& r.started_at().contains(mut_ref_current(attempt.3)@)
            &&& r.completed_at() == mut_ref_future(attempt.3)@
            &&& destination matches Destination::Partition(i) ==> p == i
            &&& mut_ref_future(attempt.2).contains_key(p as int)
            &&& mut_ref_current(attempt.2).contains_key(p as int)
            &&& mut_ref_future(attempt.2)[p as int].remaining() + 2 == mut_ref_current(attempt.2)[p as int].remaining()
        },
{
}

pub(super) proof fn delivery_receipts<T: CompactPointer>(
    p: int, j: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    prefixes: Option<&Prefixes<T>>,
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(prefixes), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
    ensures
        out.0 <= demand, out.3@@.0 == handle@.0 + out.0,
        scan(mut_ref_current(*queue).payload_value().consumer_partitions(), out.1@, out.2@, demand, out.0),
        mut_ref_current(*queue).payload_value().drained_scan(
            mut_ref_future(*queue).payload_value(), out.1@, out.2@,
            mut_ref_current(*view)@, mut_ref_future(*view)@, Reader::<T>::submitted_prefixes(prefixes)),
        out.2@.contains_key(p) ==> out.2@[p].tested(Some(test)) && out.2@[p].delivered(consume),
        out.2@.contains_key(p) && 0 <= j < out.2@[p].items.len() ==> {
            let f = out.2@[p].items[j];
            &&& call_ensures(test, (&f,), false)
            &&& call_ensures(consume, (f,), ())
        },
{
    assert(call_requires(_VERUS_VERIFIED_deliver,
        (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
         Tracked(prefixes), Tracked(handle), Tracked(*credits))));
}

proof fn visited_position<T: CompactPointer>(
    p: int, j: int, prior: &Reader<T>, next: &Reader<T>, demand: u64, delivered: u64,
    visits: Visits<T>, batches: Batches<T>, before: ViewSeen, after: ViewSeen, prefixes: Option<&Prefixes<T>>,
)
    requires
        scan(prior.consumer_partitions(), visits, batches, demand, delivered),
        prior.drained_scan(next, visits, batches, before@, after@, Reader::<T>::submitted_prefixes(prefixes)),
        0 <= p < visits.len(), 0 <= j < batches[p].items.len(),
        prior.live_consumers()[p].mp_attached_at(batches[p].before),
    ensures
        batches.contains_key(p), batches[p].mp.contains_key(j),
        batches[p].mp[j].matches_consumer(&next.live_consumers()[p]),
        batches[p].mp[j].position() == prior.live_consumers()[p].mp_consumed() + j,
        batches[p].mp[j].item() == batches[p].items[j],
        batches[p].after.contains(batches[p].mp[j].published_view()),
{
    Single::requires_exclusive_ownership();
    assert(visits[p].0 as int == p);
    assert(batches.contains_key(p));
    assert(batches[p].items.len() == visits[p].1.2);
    assert(batches[p].mp.contains_key(j));
    assert(batches[p].mp[j].item() == batches[p].items[j]);
    assert(batches[p].mp[j].matches_consumer(&next.live_consumers()[p]));
}

// A published position belongs to a particular partition and session.
pub(super) proof fn published_frame_reaches_the_consumer<T: CompactPointer>(
    frame: T,
    tracked sessions: &Writers<T>, tracked publication: &Published<T>,
    tracked batches: &Batches<T>, tracked credit: OpenInvariantCredit,
    p: int, j: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    prefixes: Option<&Prefixes<T>>,
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(prefixes), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
        sessions.sessions.contains_key(p), sessions.sessions[p].published_offer(publication, frame),
        *batches == out.2@,
        0 <= p < out.1@.len(), 0 <= j < batches[p].items.len(),
        mut_ref_current(*queue).payload_value().live_consumers()[p].mp_attached_at(batches[p].before),
        sessions.sessions[p].matches_consumer(&mut_ref_future(*queue).payload_value().live_consumers()[p]),
        mut_ref_current(*queue).payload_value().live_consumers()[p].mp_consumed() + j
            == publication.slot_position(),
    ensures
        out.3@@.0 == handle@.0 + out.0,
        batches[p].items[j] == frame,
        batches[p].mp[j].position() == publication.slot_position(),
        batches[p].mp[j].published_view() == publication.completed_at(),
        batches[p].after.contains(publication.completed_at()),
        call_ensures(test, (&frame,), false), call_ensures(consume, (frame,), ()),
    opens_invariants [sessions.sessions[p].namespace()]
{
    delivery_receipts(p, j, queue, removed, demand, view, history, handle, credits, consume, test, prefixes, out);
    visited_position(p, j, mut_ref_current(*queue).payload_value(), mut_ref_future(*queue).payload_value(),
        demand, out.0, out.1@, *batches, mut_ref_current(*view), mut_ref_future(*view), prefixes);
    assert(batches[p].mp.contains_key(j));
    let tracked session = sessions.sessions.tracked_borrow(p);
    let tracked taken = batches.tracked_borrow(p).mp.tracked_borrow(j);
    session.bind_dequeue(&mut_ref_future(*queue).payload_value().live_consumers()[p], taken);
    assert(taken.position() == publication.slot_position());
    session.dequeued_matches_offer(credit, taken, publication, frame);
    assert(taken.item() == frame);
    assert(batches[p].items[j] == frame);
    assert(call_ensures(consume, (frame,), ()));
}

pub(super) proof fn counted_frame_reaches_the_consumer<T: CompactPointer>(
    before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>,
    destination: Destination, frame: T, result: Result<(), T>, attempt: Attempt<T>,
    tracked sessions: &Writers<T>, tracked publication: &Published<T>,
    tracked batches: &Batches<T>, tracked credit: OpenInvariantCredit,
    p: int, j: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    prefixes: Option<&Prefixes<T>>,
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(prefixes), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
        offered(before_offer, count, writer, destination, frame, result, attempt), result.is_ok(),
        removed.id() == count.id(), p == attempt.5.0@ as int,
        *sessions == mut_ref_current(attempt.1), Some(*publication) == attempt.5.1@,
        *batches == out.2@,
        0 <= p < out.1@.len(), 0 <= j < batches[p].items.len(),
        mut_ref_current(*queue).payload_value().live_consumers()[p].mp_attached_at(batches[p].before),
        sessions.sessions[p].matches_consumer(&mut_ref_future(*queue).payload_value().live_consumers()[p]),
        mut_ref_current(*queue).payload_value().live_consumers()[p].mp_consumed() + j
            == publication.slot_position(),
    ensures
        attempt.5.2@.1.instance_id() == removed.id() && attempt.5.2@.0.is_ok(),
        batches[p].mp[j].published_view() == mut_ref_future(attempt.3)@,
        out.3@@.0 == handle@.0 + out.0,
        batches[p].items[j] == frame,
        batches[p].mp[j].position() == publication.slot_position(),
        batches[p].mp[j].published_view() == publication.completed_at(),
        batches[p].after.contains(publication.completed_at()),
        call_ensures(test, (&frame,), false), call_ensures(consume, (frame,), ()),
    opens_invariants [sessions.sessions[p].namespace()]
{
    settlement(before_offer, count, writer, destination, frame, result, attempt);
    published_frame_reaches_the_consumer(frame, sessions, publication, batches, credit, p, j,
        queue, removed, demand, view, history, handle, credits, consume, test, prefixes, out);
}

proof fn request_handoffs<T: CompactPointer>(
    p: int, j: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    closed: impl Fn() -> bool, prefixes: Option<&Prefixes<T>>,
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        closed.requires(()),
        forall|f: &T, retain: bool| #[trigger] call_ensures(test, (f,), retain) ==> closed.ensures((), retain),
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(prefixes), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
    ensures
        out.0 <= demand, out.3@@.0 == handle@.0 + out.0,
        out.2@.contains_key(p) ==> {
            let batch = out.2@[p];
            &&& 0 <= j < batch.items.len() ==> closed.ensures((), false)
                && call_ensures(consume, (batch.items[j],), ())
            &&& batch.stopped.is_some() ==> closed.ensures((), true)
        },
{
    delivery_receipts(p, j, queue, removed, demand, view, history, handle, credits, consume, test, prefixes, out);
    if out.2@.contains_key(p) {
        let batch = out.2@[p];
        if let Some(front) = batch.stopped {
            let checked = choose|v: &T| *v == front && #[trigger] call_ensures(test, (v,), true);
            assert(closed.ensures((), true));
        }
        if 0 <= j < batch.items.len() {
            assert(call_ensures(test, (&batch.items[j],), false));
        }
    }
}

proof fn pull_handoffs<T: CompactPointer>(
    p: int, j: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    closed: impl Fn() -> bool, stop: impl FnMut(&T) -> bool,
    prefixes: Option<&Prefixes<T>>,
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        closed.requires(()),
        forall|f: &T| #[trigger] call_requires(stop, (f,)),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        forall|f: &T, retain: bool| #[trigger] call_ensures(test, (f,), retain) ==>
            exists|done: bool| closed.ensures((), done) &&
                #[trigger] call_ensures(stop_before_handoff, (f, done, stop), retain),
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(prefixes), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
    ensures
        out.0 <= demand, out.3@@.0 == handle@.0 + out.0,
        scan(mut_ref_current(*queue).payload_value().consumer_partitions(), out.1@, out.2@, demand, out.0),
        out.2@.contains_key(p) ==> {
            let batch = out.2@[p];
            &&& 0 <= j < batch.items.len() ==> {
                let f = out.2@[p].items[j];
                &&& closed.ensures((), false)
                &&& call_ensures(stop, (&f,), false)
                &&& call_ensures(consume, (f,), ())
            }
            &&& batch.stopped matches Some(f) ==> closed.ensures((), true) || call_ensures(stop, (&f,), true)
        },
{
    delivery_receipts(p, j, queue, removed, demand, view, history, handle, credits, consume, test, prefixes, out);
    if !out.2@.contains_key(p) { return; }
    assert(out.2@[p].tested(Some(test)) && out.2@[p].delivered(consume));
    if let Some(front) = out.2@[p].stopped {
        let checked = choose|v: &T| *v == front && #[trigger] call_ensures(test, (v,), true);
        let done = choose|done: bool| closed.ensures((), done)
            && #[trigger] call_ensures(stop_before_handoff, (checked, done, stop), true);
        assert(call_requires(stop_before_handoff, (checked, done, stop)));
        assert(closed.ensures((), true) || call_ensures(stop, (&front,), true));
    }
    if 0 <= j < out.2@[p].items.len() {
        let f = out.2@[p].items[j];
        let checked = choose|v: &T| *v == f && #[trigger] call_ensures(test, (v,), false);
        let done = choose|done: bool| closed.ensures((), done)
            && #[trigger] call_ensures(stop_before_handoff, (checked, done, stop), false);
        assert(call_requires(stop_before_handoff, (checked, done, stop)));
        assert(closed.ensures((), false) && call_ensures(stop, (&f,), false));
        assert(call_ensures(consume, (f,), ()));
    }
}

} // verus!
