// verus: proven
//! Counted publication and delivery to a default executor.

use super::contracts::{Batches, Drains, Offers, Published, Settlement, Visits, Writers, scan};
use super::generic_execution::dispatch;
use super::transfer::{
    _VERUS_VERIFIED_deliver, _VERUS_VERIFIED_publish_counted, Destination, Reader, Writer,
    stop_before_handoff,
};
use euhedral_data_structures::atomics::{ClosableCount, Leaving, LeavingHandle};
use euhedral_data_structures::queues::CompactPointer;
use euhedral_data_structures::queues::partitioned::{DrainCredits, OfferBudget};
use euhedral_data_structures::sync::ClaimGuard;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

type Receipt<T> = (Ghost<usize>, Tracked<Option<Published<T>>>, Tracked<Settlement>);

// A native adapter supplies the call at the selected destination.
#[verifier::prophetic]
pub(super) open spec fn offered<T: CompactPointer>(
    before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>, destination: Destination, frame: T, result: Result<(), T>,
) -> bool {
    exists|h: &mut Offers<T>, w: &mut Writers<T>, b: &mut Map<int, OfferBudget>,
        v: &mut ViewSeen, ns: int, r: Receipt<T>| {
        &&& call_requires(_VERUS_VERIFIED_publish_counted,
            (count, frame, writer, destination, before_offer, Tracked(h), Tracked(w),
             Tracked(b), Tracked(v), Ghost(ns), Tracked(None)))
        &&& #[trigger] call_ensures(_VERUS_VERIFIED_publish_counted,
            (count, frame, writer, destination, before_offer, Tracked(h), Tracked(w),
             Tracked(b), Tracked(v), Ghost(ns), Tracked(None)), (result, r))
    }
}

pub(super) proof fn settlement<T: CompactPointer>(
    before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>, destination: Destination, frame: T, result: Result<(), T>,
)
    requires offered(before_offer, count, writer, destination, frame, result),
    ensures
        result.is_err() ==> result == Err(frame),
        result.is_ok() ==> exists|r: Published<T>| #[trigger] r.item() == Some(frame) && r.slot_position() >= 0,
{
    let (h, w, b, v, ns, r) = choose|h: &mut Offers<T>, w: &mut Writers<T>, b: &mut Map<int, OfferBudget>,
        v: &mut ViewSeen, ns: int, r: Receipt<T>| {
        &&& call_requires(_VERUS_VERIFIED_publish_counted,
            (count, frame, writer, destination, before_offer, Tracked(h), Tracked(w),
             Tracked(b), Tracked(v), Ghost(ns), Tracked(None)))
        &&& #[trigger] call_ensures(_VERUS_VERIFIED_publish_counted,
            (count, frame, writer, destination, before_offer, Tracked(h), Tracked(w),
             Tracked(b), Tracked(v), Ghost(ns), Tracked(None)), (result, r))
    };
    assert(result.is_ok() ==> r.1@.unwrap().item() == Some(frame));
}

proof fn delivery_receipts<T: CompactPointer>(
    p: int,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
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
             Tracked(None), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
    ensures
        out.0 <= demand, out.3@@.0 == handle@.0 + out.0,
        scan(mut_ref_current(*queue).payload_value().consumer_partitions(), out.1@, out.2@, demand, out.0),
        out.2@.contains_key(p) ==> out.2@[p].tested(Some(test)) && out.2@[p].delivered(consume),
{
    assert(call_requires(_VERUS_VERIFIED_deliver,
        (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
         Tracked(None), Tracked(handle), Tracked(*credits))));
}

proof fn partition_handoffs<T: CompactPointer, R>(
    p: int, j: int, active: &&mut Option<T>, seen: Ghost<Option<(T, R)>>,
    queue: &&mut ClaimGuard<'_, Reader<T>>, removed: &Leaving<'_>, demand: u64,
    view: &&mut ViewSeen, history: &&mut Drains<T>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(T), test: impl FnMut(&T) -> bool,
    closed: impl Fn() -> bool, stop: impl Fn(&T) -> bool,
    alive: impl Fn(&T) -> bool, work: impl Fn(&mut T) -> R,
    dead: impl Fn(T), finish: impl Fn(T, R),
    out: (u64, Ghost<Visits<T>>, Tracked<Batches<T>>, Tracked<LeavingHandle>),
)
    requires
        removed.wf(), handle.id() == removed.handle_id(),
        queue.payload_value().funded_drain(*credits, removed.id()),
        queue.active(), queue.payload_value().checked_out(),
        queue.payload_value().consumer_partitions().len() > 0,
        history.matches(queue.payload_value().dispatch_identity(), queue.payload_value().consumer_partitions()),
        closed.requires(()),
        forall|f: &T| #[trigger] stop.requires((f,)),
        forall|f: &T| #[trigger] alive.requires((f,)),
        forall|f: T| #[trigger] call_requires(consume, (f,)),
        forall|f: T| #[trigger] dead.requires((f,)),
        forall|f: &T| #[trigger] call_requires(test, (f,)),
        forall|arg: &mut T| #[trigger] work.requires((arg,)),
        forall|f: T, r: R| #[trigger] finish.requires((f, r)),
        forall|f: &T, retain: bool| #[trigger] call_ensures(test, (f,), retain) ==>
            exists|done: bool| closed.ensures((), done) &&
                #[trigger] call_ensures(stop_before_handoff, (f, done, stop), retain),
        mut_ref_current(*active).is_none(),
        out.2@.contains_key(p) && 0 <= j < out.2@[p].items.len() ==> {
            let f = out.2@[p].items[j];
            call_ensures(consume, (f,), ()) ==> call_ensures(dispatch, (*active, f, alive, work, dead, finish), seen)
        },
        call_ensures(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*view), Tracked(*history),
             Tracked(None), Tracked(handle), Tracked(*credits)), (out.0, (out.1, out.2, out.3))),
    ensures
        out.0 <= demand, out.3@@.0 == handle@.0 + out.0,
        scan(mut_ref_current(*queue).payload_value().consumer_partitions(), out.1@, out.2@, demand, out.0),
        out.2@.contains_key(p) ==> {
            let batch = out.2@[p];
            &&& 0 <= j < batch.items.len() ==> {
                let f = out.2@[p].items[j];
                &&& closed.ensures((), false)
                &&& stop.ensures((&f,), false)
                &&& mut_ref_future(*active).is_none()
                &&& call_ensures(dispatch, (*active, f, alive, work, dead, finish), seen)
                &&& alive.ensures((&f,), seen@.is_some())
                &&& seen@.is_none() ==> dead.ensures((f,), ())
                &&& seen@ matches Some((after, r)) ==> finish.ensures((after, r), ())
            }
            &&& batch.stopped matches Some(f) ==> closed.ensures((), true) || stop.ensures((&f,), true)
        },
{
    delivery_receipts(p, queue, removed, demand, view, history, handle, credits, consume, test, out);
    if !out.2@.contains_key(p) { return; }
    assert(out.2@[p].tested(Some(test)) && out.2@[p].delivered(consume));
    if let Some(front) = out.2@[p].stopped {
        let checked = choose|v: &T| *v == front && #[trigger] call_ensures(test, (v,), true);
        let done = choose|done: bool| closed.ensures((), done)
            && #[trigger] call_ensures(stop_before_handoff, (checked, done, stop), true);
        assert(call_requires(stop_before_handoff, (checked, done, stop)));
        assert(closed.ensures((), true) || stop.ensures((&front,), true));
    }
    if 0 <= j < out.2@[p].items.len() {
        let f = out.2@[p].items[j];
        let checked = choose|v: &T| *v == f && #[trigger] call_ensures(test, (v,), false);
        let done = choose|done: bool| closed.ensures((), done)
            && #[trigger] call_ensures(stop_before_handoff, (checked, done, stop), false);
        assert(call_requires(stop_before_handoff, (checked, done, stop)));
        assert(closed.ensures((), false) && stop.ensures((&f,), false));
        assert(call_ensures(consume, (f,), ()));
        assert(call_requires(dispatch, (*active, f, alive, work, dead, finish)));
    }
}

} // verus!
