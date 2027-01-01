// verus: proven
#[cfg(verus_keep_ghost)]
use super::handoff::_VERUS_VERIFIED_publish;
use super::handoff::publish;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{
    MpCycleBudget, MpCycleObserver, MpLiveSession, MpOfferReceipt, TaggedSlot,
};
use euhedral_data_structures::queues::{Multi, Producer};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(E)]
pub(super) struct Worker<T, E> {
    pub(super) queue_id: u64,
    pub(super) producer: Producer<E, Multi>,
    pub(super) data: T,
}

pub(super) open spec fn worker_absent<T, E>(workers: Seq<Worker<T, E>>, queue_id: u64) -> bool {
    forall|i: int| 0 <= i < workers.len() ==> #[trigger] workers[i].queue_id != queue_id
}

pub(super) fn worker_index<T, E>(workers: &[Worker<T, E>], queue_id: u64) -> (index: Option<usize>)
    ensures
        index.is_none() <==> worker_absent(workers@, queue_id),
        index.is_some() ==> {
            &&& index.unwrap() < workers@.len()
            &&& workers@[index.unwrap() as int].queue_id == queue_id
            &&& forall|i: int| 0 <= i < index.unwrap() ==> #[trigger] workers@[i].queue_id != queue_id
        },
{
    let mut index = 0;
    while index < workers.len()
        invariant
            index <= workers@.len(),
            forall|i: int| 0 <= i < index ==> #[trigger] workers@[i].queue_id != queue_id,
        decreases workers@.len() - index,
    {
        if workers[index].queue_id == queue_id {
            return Some(index);
        }
        index += 1;
    }
    None
}

} // verus!

/// Publishes to the queue of one selected registered worker.
#[inline]
#[verus_spec(
    with Tracked(session): Tracked<&MpLiveSession<E, TaggedSlot<E>>>,
        Tracked(observer): Tracked<&MpCycleObserver>,
        Tracked(budget): Tracked<&mut MpCycleBudget>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> receipt: Tracked<MpOfferReceipt<E, TaggedSlot<E>>>
    requires
        index < workers@.len(),
        session.matches_producer(&workers@[index as int].producer),
        !session.is_bounded(),
        session.owns_budget(old(budget)),
        session.observer_ready(observer, old(view)@),
        old(budget).remaining() >= 2,
    ensures
        session.matches_producer(&workers@[index as int].producer),
        final(view)@.contains(old(view)@),
        session.owns_budget(final(budget)),
        final(budget).remaining() == old(budget).remaining() - 2,
        session.observer_ready(observer, final(view)@),
        receipt@.accepted(),
        session.published_offer(&receipt@, item),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the verified signature returns a tracked receipt"
)]
pub(super) fn publish_registered<T, E>(workers: &[Worker<T, E>], index: usize, item: E) {
    proof_with! { Tracked(session), Tracked(observer), Tracked(budget), Tracked(view) => Tracked(receipt) }
    let () = publish(&workers[index].producer, item);
    proof_with! { |= Tracked(receipt) }
    ()
}

#[cfg(verus_keep_ghost)]
#[path = "verus/registry_broadcast.rs"]
mod broadcast;
#[cfg(verus_keep_ghost)]
use super::handoff::{WorkerOffer, can_publish};
#[cfg(verus_keep_ghost)]
use broadcast::{BroadcastReceipts, WorkerOffers};

#[cfg(verus_keep_ghost)]
use broadcast::{append_offer, remove_offer, roster_matches};

#[verus_spec(
    with Tracked(access): Tracked<&mut WorkerOffers<E>>, Tracked(added): Tracked<WorkerOffer<E>>
    requires
        worker_absent(old(workers)@, worker.queue_id),
        roster_matches(old(workers)@, *old(access)),
        can_publish(&worker.producer, added),
    ensures
        final(workers)@ == old(workers)@.push(worker),
        roster_matches(final(workers)@, *final(access)),
        *final(access) == old(access).insert(old(workers)@.len() as int, added),
)]
pub(super) fn append_worker<T, E>(workers: &mut Vec<Worker<T, E>>, worker: Worker<T, E>) {
    proof! { append_offer(workers@, worker, access, added); }
    workers.push(worker);
}

#[verus_spec(worker =>
    with Tracked(access): Tracked<&mut WorkerOffers<E>>
        -> removed: Tracked<Option<WorkerOffer<E>>>
    requires roster_matches(old(workers)@, *old(access)),
    ensures
        roster_matches(final(workers)@, *final(access)),
        worker.is_none() <==> worker_absent(old(workers)@, queue_id),
        removed@.is_some() == worker.is_some(),
        worker.is_none() ==> final(workers)@ == old(workers)@ && *final(access) == *old(access),
        worker.is_some() ==> {
            &&& worker.unwrap().queue_id == queue_id
            &&& final(workers)@.len() + 1 == old(workers)@.len()
            &&& exists|i: int| 0 <= i < old(workers)@.len()
                && #[trigger] old(workers)@[i] == worker.unwrap()
                && final(workers)@ == old(workers)@.update(i, old(workers)@.last()).drop_last()
                && removed@ == Some(old(access)[i])
                && *final(access) == if i == old(workers)@.len() - 1 {
                    old(access).remove(i)
                } else {
                    old(access).remove(old(workers)@.len() as int - 1)
                        .insert(i, old(access)[old(workers)@.len() as int - 1])
                }
        },
)]
pub(super) fn withdraw_worker<T, E>(
    workers: &mut Vec<Worker<T, E>>,
    queue_id: u64,
) -> Option<Worker<T, E>> {
    proof_decl! { let tracked removed; }
    let worker = if let Some(index) = worker_index(workers, queue_id) {
        proof! { removed = Some(remove_offer(workers@, index as int, access)); }
        let worker = workers.swap_remove(index);
        proof! { assert(old(workers)@[index as int] == worker); }
        Some(worker)
    } else {
        proof! { removed = None; }
        None
    };
    proof_with! { |= Tracked(removed) }
    worker
}

/// Publishes one new entry to each producer in the locked roster.
#[verus_spec(
    with Tracked(access): Tracked<&mut WorkerOffers<E>>
        -> receipts: Tracked<BroadcastReceipts<E>>
    requires
        make_entry.requires(()),
        roster_matches(workers@, *old(access)),
        forall|i: int| 0 <= i < workers@.len() ==> #[trigger] old(access)[i].1.remaining() >= 2,
    ensures
        roster_matches(workers@, *final(access)),
        forall|i: int| receipts@.contains_key(i) <==> 0 <= i < workers@.len(),
        forall|i: int| 0 <= i < workers@.len() ==> {
            &&& #[trigger] can_publish(&workers@[i].producer, final(access)[i])
            &&& final(access)[i].0 == old(access)[i].0
            &&& final(access)[i].2 == old(access)[i].2
            &&& final(access)[i].1.remaining() == old(access)[i].1.remaining() - 2
            &&& final(access)[i].3@.contains(old(access)[i].3@)
            &&& receipts@[i].1.accepted()
            &&& final(access)[i].0.published_offer(&receipts@[i].1, receipts@[i].0@)
            &&& make_entry.ensures((), receipts@[i].0@)
        },
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus attaches the publication receipts to the unit return"
)]
pub(super) fn publish_all_registered<T, E>(workers: &[Worker<T, E>], make_entry: impl Fn() -> E) {
    let mut index = 0;
    proof_decl! {
        let ghost initial = *access;
        let tracked mut receipts: BroadcastReceipts<E> = Map::tracked_empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= workers@.len(),
            make_entry.requires(()),
            forall|i: int| initial.contains_key(i) <==> 0 <= i < workers@.len(),
            forall|i: int| 0 <= i < workers@.len() ==> #[trigger] can_publish(&workers@[i].producer, initial[i])
                && initial[i].1.remaining() >= 2,
            forall|i: int| access.contains_key(i) <==> 0 <= i < workers@.len(),
            forall|i: int| receipts.contains_key(i) <==> 0 <= i < index,
            forall|i: int| index <= i < workers@.len() ==> #[trigger] access[i] == initial[i],
            forall|i: int| 0 <= i < index ==> {
                &&& #[trigger] can_publish(&workers@[i].producer, access[i])
                &&& access[i].0 == initial[i].0
                &&& access[i].2 == initial[i].2
                &&& access[i].1.remaining() == initial[i].1.remaining() - 2
                &&& access[i].3@.contains(initial[i].3@)
                &&& receipts[i].1.accepted()
                &&& access[i].0.published_offer(&receipts[i].1, receipts[i].0@)
                &&& make_entry.ensures((), receipts[i].0@)
            },
        decreases workers@.len() - index,
    ))]
    while index < workers.len() {
        let item = make_entry();
        proof_decl! {
            let ghost published = item;
            let tracked receipt;
            assert(can_publish(&workers@[index as int].producer, access[index as int]));
            let tracked (session, mut budget, observer, mut view) = access.tracked_remove(index as int);
        }
        let () = {
            proof_with! { Tracked(&session), Tracked(&observer), Tracked(&mut budget), Tracked(&mut view) => Tracked(receipt) }
            publish_registered(workers, index, item)
        };
        proof! {
            access.tracked_insert(index as int, (session, budget, observer, view));
            receipts.tracked_insert(index as int, (Ghost(published), receipt));
        }
        index += 1;
    }
    proof_with! { |= Tracked(receipts) }
    ()
}
