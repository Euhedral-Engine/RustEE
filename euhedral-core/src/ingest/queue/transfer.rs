// verus: proven
#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/ingest/queue/admission.rs"]
mod admission;
#[cfg(verus_keep_ghost)]
use super::contracts::{
    Admission, Batches, Closing, Drains, Entry, Offers, Prefixes, Published, Visits, Writers, scan,
};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::atomics::{CountCursor, CountMachine, WordCursors};
use euhedral_weak_memory::atomic_weak::full_fence::{LocalOrder, fence_sc};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! { broadcast use group_thread_view_axioms; }

pub(super) type Writer<T> = PartitionedProducer<T, Multi, PointerSlot<T>>;
pub(super) type Reader<T> = PartitionedConsumer<T, Single, PointerSlot<T>>;

use euhedral_data_structures::atomics::{ClosableCount, Leaving, PaddedAtomicLong};
use euhedral_data_structures::queues::{
    CompactPointer, Multi, PartitionedConsumer, PartitionedProducer, PointerSlot, Single,
};
use euhedral_data_structures::sync::ClaimGuard;

#[verus_spec(result =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
        Tracked(seen): Tracked<Option<&CountMachine::closed_at>>
        -> admission: Tracked<Admission>
    requires count.wf(), count.permits(*old(cursor), old(view)@),
        seen matches Some(w) ==> w.instance_id() == count.id()
            && old(view)@.contains(w.element().1),
    ensures
        count.permits(*final(cursor), final(view)@),
        final(cursor).is_some() == old(cursor).is_some(),
        final(view)@.contains(old(view)@),
        seen.is_some() ==> result == Err(frame),
        admission@.1.instance_id() == count.id(),
        result.is_ok() == !admission@.1.element().1,
        result matches Ok(f) ==> f == frame && (admission@.0 matches Ok(entry)
            && entry.instance_id() == count.id() && entry.multiset().len() == 1),
        result matches Err(f) ==> f == frame && (admission@.0 matches Err(left)
            && left.instance_id() == count.id() && left.count() == 1),
        old(cursor).is_some() ==> {
            let prior = old(cursor).unwrap()@.unwrap();
            &&& final(cursor).unwrap().id() == old(cursor).unwrap().id()
            &&& result.is_ok() == !prior.1
            &&& final(cursor).unwrap()@ == if prior.1 {
                Some((prior.0 + 2, true, prior.2))
            } else {
                Some((prior.0 + 1, false, prior.2 + 1))
            }
        },
)]
#[inline]
fn enter_frame<T>(count: &ClosableCount, frame: T) -> Result<T, T> {
    proof_decl! {
        let ghost prior = if seen.is_some() { Some(seen.unwrap().element()) } else { None };
        let tracked right = count.enter_right(create_open_invariant_credit());
        let tracked entry: Entry;
    }
    let open = {
        proof_with! { Tracked(view), Tracked(cursor), Ghost(prior), Tracked(seen), Tracked(right) => Tracked(entry) }
        count.enter()
    };
    proof_decl! { let tracked receipt: Admission; }
    let result = if !open {
        proof_decl! { let tracked left: CountMachine::left; }
        proof_with! { Tracked(view), Tracked(cursor), Tracked(entry.0) => Tracked(left) }
        count.leave(1);
        proof! { receipt = (Err(left), entry.1); }
        Err(frame)
    } else {
        proof! { receipt = (Ok(entry.0), entry.1); }
        Ok(frame)
    };
    proof_with! { |= Tracked(receipt) }
    result
}

#[derive(Clone, Copy)]
#[verus_verify]
pub(super) enum Destination {
    Random,
    Seed(u64),
    Partition(usize),
}

#[verus_spec(result =>
    with Tracked(history): Tracked<&mut Offers<T>>, Tracked(mp): Tracked<&mut Writers<T>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(held_ns): Ghost<int>,
        Tracked(seen): Tracked<Option<&CountMachine::closed_at>>
        -> publication: (Ghost<usize>, Tracked<Option<Published<T>>>, Tracked<Admission>)
    requires
        count.wf(), count.shared(),
        call_requires(before_offer, ()),
        held_ns != count.count_ns(), held_ns != count.issuer_ns(), held_ns != count.authority_ns(),
        seen matches Some(w) ==> w.instance_id() == count.id() && old(view)@.contains(w.element().1),
        producer.checked_out(),
        producer.producer_partitions().len() > 0,
        old(history).matches(producer.dispatch_identity(), producer.producer_partitions()),
        old(mp).ready_for(producer.producer_partitions(), old(view)@),
        destination is Random ==> old(mp).has_budget_all(producer.producer_partitions().len() as int, 2),
        destination matches Destination::Partition(i) ==> i < producer.producer_partitions().len()
            ==> old(mp).has_budget(i as int, 2),
        destination matches Destination::Seed(s) ==> old(mp).has_budget(
            s as int * producer.producer_partitions().len() / 0x1_0000_0000_0000_0000, 2),
    ensures
        seen.is_some() ==> result == Err(frame),
        publication.2@.1.instance_id() == count.id(),
        result.is_ok() == (!publication.2@.1.element().1 &&
            !(destination matches Destination::Partition(i) && i >= producer.producer_partitions().len())),
        result.is_err() ==> result == Err(frame) && publication.1@.is_none()
            && final(history).events() == old(history).events() && *final(mp) == *old(mp),
        result.is_err() ==> (publication.2@.0 matches Err(left)
            && left.instance_id() == count.id() && left.count() == 1),
        result.is_ok() ==> (publication.2@.0 matches Ok(entry)
            && entry.instance_id() == count.id() && entry.multiset().len() == 1),
        final(history).matches(old(history).identity(), old(history).handles()),
        final(mp).ready_for(producer.producer_partitions(), final(view)@),
        final(mp).sessions == old(mp).sessions,
        final(view)@.contains(old(view)@),
        result.is_ok() ==> publication.0@ < producer.producer_partitions().len(),
        destination matches Destination::Partition(i) ==> result.is_ok() ==> publication.0@ == i,
        destination matches Destination::Seed(s) ==> result.is_ok() ==> publication.0@ as int ==
            s as int * producer.producer_partitions().len() / 0x1_0000_0000_0000_0000,
        result.is_ok() ==> (publication.1@ matches Some(r)
            && final(mp).sessions[publication.0@ as int].published_offer(&r, frame)
            && r.item() == Some(frame) && r.slot_position() >= 0
            && r.started_at().contains(old(view)@) && r.completed_at() == final(view)@),
)]
#[inline]
pub(super) fn publish_counted<T: CompactPointer>(
    count: &ClosableCount,
    frame: T,
    producer: &Writer<T>,
    destination: Destination,
    before_offer: impl FnOnce(),
) -> Result<(), T> {
    proof_decl! {
        let ghost start = view@;
        let tracked receipt: Option<Published<T>>;
        let ghost index: usize;
        count.shared_access(view@);
        let tracked admission: Admission;
        let tracked settled: Admission;
    }
    let entered_frame = {
        proof_with! { Tracked(&mut *view), Tracked(&mut None), Tracked(seen) => Tracked(admission) }
        enter_frame(count, frame)
    };
    proof! { mp.ready_later(producer.producer_partitions(), start, view@); }
    let result = if entered_frame.is_err() {
        let refused = entered_frame.err().unwrap();
        proof! { settled = admission; receipt = None; index = 0usize; }
        Err(refused)
    } else {
        let frame = entered_frame.ok().unwrap();
        proof_decl! { let tracked mut handle; }
        let entered = {
            proof_with! { Ghost(held_ns) => Tracked(handle) }
            Leaving::new(count)
        };
        proof_with! { Tracked(admission.0.tracked_unwrap()), Tracked(&mut handle) }
        entered.add(1);
        before_offer();
        let offered = match destination {
            Destination::Random => {
                proof_decl! { let ghost observation; }
                let result = {
                    proof_with! { Tracked(history), Tracked(mp), Tracked(&mut *view) => (Ghost(observation), Tracked(receipt)) }
                    producer.offer(frame)
                };
                proof! { index = observation.1.unwrap().0; }
                result
            }
            Destination::Seed(seed) => {
                proof_decl! { let ghost observation; }
                let result = {
                    proof_with! { Tracked(history), Tracked(mp), Tracked(&mut *view) => (Ghost(observation), Tracked(receipt)) }
                    producer.offer_seeded(seed, frame)
                };
                proof! { index = observation.unwrap().0; }
                result
            }
            Destination::Partition(partition) => {
                proof! { index = partition; }
                proof_with! { Tracked(history), Tracked(mp), Tracked(&mut *view) => (_, Tracked(receipt)) }
                producer.offer_to(partition, frame)
            }
        };

        if offered.is_ok() {
            proof_decl! { let tracked kept; }
            proof_with! { Tracked(&mut handle) => Tracked(kept) }
            entered.keep();
            proof! { settled = (Ok(kept), admission.1); }
        } else {
            proof_decl! { let tracked left; let ghost before_leave = view@; }
            proof_with! { Tracked(&mut *view), Tracked(&mut handle) => Tracked(left) }
            entered.leave_now();
            proof! {
                mp.ready_later(producer.producer_partitions(), before_leave, view@);
                settled = (Err(left), admission.1);
            }
        }
        offered
    };
    proof_with! { |= (Ghost(index), Tracked(receipt), Tracked(settled)) }
    result
}

#[verus_spec(delivered =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(history): Tracked<&mut Drains<T>>,
        Tracked(prefixes): Tracked<Option<&Prefixes<T>>>
        -> out: (Ghost<Visits<T>>, Tracked<Batches<T>>)
    requires
        old(queue).active(),
        old(queue).payload_value().checked_out(),
        old(queue).payload_value().consumer_partitions().len() > 0,
        old(history).matches(old(queue).payload_value().dispatch_identity(), old(queue).payload_value().consumer_partitions()),
        demand > 0 ==> forall |f: T| #[trigger] call_requires(consume, (f,)),
        demand > 0 ==> forall |f: &T| #[trigger] call_requires(stop, (f,)),
    ensures
        final(queue).active(),
        final(queue).cell() == old(queue).cell(),
        final(queue).claim_timestamp() == old(queue).claim_timestamp(),
        final(queue).claim_view() == old(queue).claim_view(),
        delivered <= demand,
        final(queue).payload_value().checked_out(),
        final(queue).payload_value().consumer_partitions() == old(queue).payload_value().consumer_partitions(),
        final(queue).payload_value().dispatch_identity() == old(queue).payload_value().dispatch_identity(),
        final(history).matches(old(history).identity(), old(history).handles()),
        old(queue).payload_value().drained_scan(final(queue).payload_value(), out.0@, out.1@, old(view)@, final(view)@,
            Reader::<T>::submitted_prefixes(prefixes)),
        scan(old(queue).payload_value().consumer_partitions(), out.0@, out.1@, demand, delivered),
        forall |k: int| #[trigger] out.1@.contains_key(k) ==>
            out.1@[k].delivered(consume) && out.1@[k].tested(Some(stop)),
)]
#[inline]
pub(super) fn deliver<T: CompactPointer>(
    queue: &mut ClaimGuard<'_, Reader<T>>,
    consume: impl FnMut(T),
    stop: impl FnMut(&T) -> bool,
    demand: u64,
) -> u64 {
    proof_decl! {
        let tracked receipt;
        let tracked batches;
    }
    let delivered = {
        proof_with! { Tracked(view), Tracked(history), Tracked(prefixes) => (Tracked(receipt), Tracked(batches)) }
        queue.drain_while(consume, stop, demand)
    };
    proof_decl! { let ghost visits = receipt.visits(); }
    proof! {
        let n = old(queue).payload_value().consumer_partitions().len() as usize;
        assert forall |i: int| 0 <= i < visits.len() implies (#[trigger] visits[i]).0 as int == i by {
            vstd::arithmetic::div_mod::lemma_small_mod(i as nat, n as nat);
        }
    }
    proof_with! { |= (Ghost(visits), Tracked(batches)) }
    delivered
}

#[verus_spec(delivered =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(history): Tracked<&mut Drains<T>>,
        Tracked(prefixes): Tracked<Option<&Prefixes<T>>>
        -> out: (Ghost<Visits<T>>, Tracked<Batches<T>>)
    requires
        old(queue).checked_out(),
        old(queue).consumer_partitions().len() > 0,
        old(history).matches(old(queue).dispatch_identity(), old(queue).consumer_partitions()),
        forall |f: T| #[trigger] call_requires(consume, (f,)),
    ensures
        final(queue).checked_out(),
        final(queue).consumer_partitions() == old(queue).consumer_partitions(),
        final(queue).dispatch_identity() == old(queue).dispatch_identity(),
        final(history).matches(old(history).identity(), old(history).handles()),
        old(queue).drained_scan(final(queue), out.0@, out.1@, old(view)@, final(view)@,
            Reader::<T>::submitted_prefixes(prefixes)),
        scan(old(queue).consumer_partitions(), out.0@, out.1@, u64::MAX, delivered),
        forall |k: int| #[trigger] out.1@.contains_key(k) ==>
            out.1@[k].delivered(consume) && out.1@[k].stopped.is_none(),
)]
#[inline]
pub(super) fn remove_queued<T: CompactPointer>(
    queue: &mut Reader<T>,
    consume: impl FnMut(T),
) -> u64 {
    proof_decl! {
        let tracked receipt;
        let tracked batches;
    }
    let delivered = {
        proof_with! { Tracked(view), Tracked(history), Tracked(prefixes) => (Tracked(receipt), Tracked(batches)) }
        queue.drain_all(consume)
    };
    proof_decl! { let ghost visits = receipt.visits(); }
    proof! {
        let n = old(queue).consumer_partitions().len() as usize;
        assert forall |i: int| 0 <= i < visits.len() implies (#[trigger] visits[i]).0 as int == i by {
            vstd::arithmetic::div_mod::lemma_small_mod(i as nat, n as nat);
        }
    }
    proof_with! { |= (Ghost(visits), Tracked(batches)) }
    delivered
}

#[verus_spec(completed =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
        -> receipt: Tracked<CountMachine::closed_at>
    requires
        count.wf(), count.shared(),
        demand.key().ready(*old(cursors), old(view)@),
        call_requires(complete, ()),
    ensures
        receipt@.instance_id() == count.id(),
        final(view)@.contains(receipt@.element().1),
        final(view)@.contains(old(view)@),
        demand.key().ready(*final(cursors), final(view)@),
        demand.key().wrote(*old(cursors), *final(cursors), 0),
        call_ensures(complete, (), completed),
)]
#[inline]
pub(super) fn close_publication(
    count: &ClosableCount,
    demand: &PaddedAtomicLong,
    complete: impl FnOnce() -> bool,
) -> bool {
    proof_decl! {
        let ghost start = view@;
        let tracked closed;
        count.shared_access(start);
    }
    proof_with! { Tracked(&mut *view), Tracked(&mut None) => Tracked(closed) }
    count.close();
    let mut order = LocalOrder::begin();
    let _ = verus_exec_expr! { fence_sc(&mut order, Tracked(&mut *view)) };
    proof! { demand.key().preserve(*cursors, *cursors, start, view@); }
    proof_with! { Tracked(&mut *view), Tracked(cursors) => _ }
    demand.set_release(0);
    let result = complete();
    proof_with! { |= Tracked(closed) }
    result
}

#[verus_spec(closed =>
    with Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(seen): Tracked<Option<&CountMachine::closed_at>>
        -> receipt: Tracked<Option<CountMachine::closed_at>>
    requires
        count.wf(), count.shared(),
        seen matches Some(w) ==> w.instance_id() == count.id()
            && old(view)@.contains(w.element().1),
        call_requires(notify, ()),
    ensures
        final(view)@.contains(old(view)@),
        seen.is_some() ==> closed,
        closed ==> call_ensures(notify, (), ()),
        closed ==> (receipt@ matches Some(w) && w.instance_id() == count.id()
            && final(view)@ == w.element().1),
)]
#[inline]
pub(super) fn notify_after_close(count: &ClosableCount, notify: impl FnOnce()) -> bool {
    let mut order = LocalOrder::begin();
    let _ = verus_exec_expr! { fence_sc(&mut order, Tracked(&mut *view)) };
    proof_decl! {
        count.shared_access(view@);
        let ghost prior = if seen.is_some() { Some(seen.unwrap().element()) } else { None };
        let tracked witness;
    }
    let closed = {
        proof_with! { Tracked(&mut *view), Tracked(&mut None), Ghost(prior), Tracked(seen) => Tracked(witness) }
        count.is_closed()
    };
    if closed {
        notify();
    }
    proof_with! { |= Tracked(witness) }
    closed
}

/// When a source that was told to finish completes.
#[derive(Clone, Copy)]
#[verus_verify]
pub enum Ending {
    /// When a drain finds nothing to deliver and the queue is empty.
    Gracefully,
    /// As soon as a drain leaves the queue empty.
    Exhausted,
}

#[verus_spec(closed =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
        Tracked(held): Tracked<Option<&CountMachine::entries_multiset>>
        -> sampled: Tracked<Option<Closing>>
    requires
        count.wf(), count.permits(*old(cursor), old(view)@),
        held matches Some(entries) ==> entries.instance_id() == count.id(),
    ensures
        count.permits(*final(cursor), final(view)@),
        final(view)@.contains(old(view)@),
        sampled@.is_some() == (finishing && (delivered == 0 || ending is Exhausted)),
        sampled@.is_none() ==> !closed && *final(cursor) == *old(cursor) && *final(view) == *old(view),
        sampled@ matches Some(state) ==> {
            &&& state.0.instance_id() == count.id()
            &&& closed == (!state.0.element().1 && state.0.element().2 == 0)
            &&& closed ==> (state.2 matches Some(witness) && witness.instance_id() == count.id()
                && final(view)@ == witness.element().1)
            &&& old(cursor).is_some() ==> state.0.element() == old(cursor).unwrap()@.unwrap()
            &&& old(cursor).is_some() ==> final(cursor).is_some() && final(cursor).unwrap()@ ==
                if closed { Some((state.0.element().0 + 1, true, 0nat)) }
                else { Some(state.0.element()) }
        },
        held matches Some(entries) && entries.multiset().len() > 0 ==> !closed,
)]
#[inline]
pub(super) fn finish_if_empty(
    count: &ClosableCount,
    finishing: bool,
    ending: Ending,
    delivered: u64,
) -> bool {
    proof_decl! { let tracked observation: Option<Closing>; }
    let closed = if finishing && (delivered == 0 || matches!(ending, Ending::Exhausted)) {
        proof_decl! {
            let tracked right = count.close_if_empty_right(create_open_invariant_credit());
            let tracked state: Closing;
        }
        let won = {
            proof_with! { Tracked(view), Tracked(cursor), Ghost(None), Tracked(None), Tracked(held), Tracked(right) => Tracked(state) }
            count.close_if_empty()
        };
        proof! { observation = Some(state); }
        won
    } else {
        proof! { observation = None; }
        false
    };
    proof_with! { |= Tracked(observation) }
    closed
}

#[cfg(verus_keep_ghost)]
use euhedral_data_structures::atomics::LeavingHandle;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{ClaimCursor, ReleaseOwner, ReleaseValue, ReleasedMessage};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, execution, sequenced_before,
};

#[verus_spec(_ =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(handle): Tracked<&mut LeavingHandle>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>
        -> outcome: Tracked<(CountMachine::left, ReleasedMessage, ReleaseValue<T>, ViewSeen, Ghost<Event>, Ghost<Event>)>
    requires
        removed.wf(), old(handle).id() == removed.handle_id(),
        queue.active(), queue.cell().wf(),
        queue.cell().returning(*old(cursor), queue.claim_timestamp()),
        queue.cell().valid(*queue.payload_value()),
        queue.cell().valid_release(*queue.payload_value(), Some(ReleaseOwner::standalone())),
    ensures
        outcome@.0.instance_id() == removed.id(),
        outcome@.0.count() == old(handle)@.0,
        outcome@.0.count() == old(handle)@.1.multiset().len(),
        final(handle)@.0 == 0,
        final(handle).id() == old(handle).id(),
        final(view)@.contains(old(view)@),
        queue.cell().witnesses_release(outcome@.1, outcome@.4@),
        queue.cell().follows(Some((&outcome@.1, &outcome@.2)), outcome@.3@),
        outcome@.2@@ == *queue.payload_value(),
        queue.claim_timestamp() < outcome@.1.element().stamp,
        outcome@.4@.occurred(), outcome@.5@.occurred(),
        outcome@.4@.execution() == execution(), outcome@.5@.execution() == execution(),
        outcome@.5@.kind() == EventKind::Fence,
        sequenced_before(outcome@.4@, outcome@.5@),
        final(cursor).is_some() == old(cursor).is_some(),
        old(cursor).is_some() ==> queue.cell().ready(final(cursor).unwrap(), outcome@.3@)
            && final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *queue.payload_value(),
)]
#[inline]
#[allow(
    clippy::unused_unit,
    reason = "Verus attaches release receipts to the return"
)]
pub(super) fn release_drain<T>(removed: &Leaving<'_>, queue: ClaimGuard<'_, T>) {
    proof_decl! { let tracked left; let tracked release; }
    proof_with! { Tracked(view), Tracked(handle) => Tracked(left) }
    removed.leave_now();
    proof_with! { Tracked(cursor) => Tracked(release) }
    queue.release_seq_cst();
    proof_decl! { let tracked outcome = (left, release.4, release.5, release.3, release.0, release.1); }
    proof_with! { |= Tracked(outcome) }
    ()
}

verus! {

/// A pull and a request use the same admission checks.
#[inline]
pub(super) fn ready(
    demand: u64,
    complete: impl FnOnce() -> bool,
    attached: impl FnOnce() -> bool,
) -> (allowed: bool)
    requires complete.requires(()), attached.requires(()),
    ensures
        allowed ==> demand > 0 && complete.ensures((), false) && attached.ensures((), true),
        !allowed ==> demand == 0 || complete.ensures((), true)
            || (complete.ensures((), false) && attached.ensures((), false)),
{
    demand > 0 && !complete() && attached()
}

#[inline]
pub(super) fn stop_before_handoff<T>(
    frame: &T,
    closed: bool,
    stop: impl FnOnce(&T) -> bool,
) -> (retain: bool)
    requires !closed ==> stop.requires((frame,)),
    ensures
        closed ==> retain,
        !closed ==> stop.ensures((frame,), retain),
{
    closed || stop(frame)
}

#[inline]
pub(super) fn complete_owner<O>(
    owner: Option<O>,
    complete: impl FnOnce(O),
    close: impl FnOnce(),
)
    requires owner matches Some(o) ==> complete.requires((o,)), owner.is_none() ==> close.requires(()),
    ensures owner matches Some(o) ==> complete.ensures((o,), ()), owner.is_none() ==> close.ensures((), ()),
{
    if owner.is_none() {
        close();
        return;
    }
    complete(owner.unwrap());
}

}
