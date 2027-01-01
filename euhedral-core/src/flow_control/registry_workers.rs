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
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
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

verus! {

#[verifier::reject_recursive_types(E)]
pub(super) struct WorkerRoster<T, E> {
    workers: Vec<Worker<T, E>>,
    #[cfg(verus_keep_ghost)]
    #[allow(dead_code, reason = "erased publication custody")]
    publication: Tracked<WorkerOffers<E>>,
}

impl<T, E> WorkerRoster<T, E> {
    pub(super) closed spec fn entries(&self) -> Seq<Worker<T, E>> {
        self.workers@
    }

    pub(super) closed spec fn witnesses(&self) -> WorkerOffers<E> {
        self.publication@
    }

    pub(super) closed spec fn linked(&self) -> bool {
        roster_matches(self.entries(), self.witnesses())
    }

    pub(super) fn new() -> (out: Self)
        ensures out.linked(), out.entries().len() == 0,
    {
        let tracked publication = Map::tracked_empty();
        Self {
            workers: Vec::new(),
            #[cfg(verus_keep_ghost)]
            publication: Tracked(publication),
        }
    }

    #[inline]
    pub(super) fn as_slice(&self) -> (workers: &[Worker<T, E>])
        ensures workers@ == self.entries(),
    {
        &self.workers
    }
}

} // verus!

#[verus_verify]
impl<T, E> WorkerRoster<T, E> {
    #[verus_spec(
        with Tracked(added): Tracked<WorkerOffer<E>>
        requires
            old(self).linked(),
            worker_absent(old(self).entries(), worker.queue_id),
            can_publish(&worker.producer, added),
        ensures
            final(self).linked(),
            final(self).entries() == old(self).entries().push(worker),
            final(self).witnesses() == old(self).witnesses().insert(old(self).entries().len() as int, added),
    )]
    pub(super) fn append(&mut self, worker: Worker<T, E>) {
        proof_with! { Tracked(self.publication.borrow_mut()), Tracked(added) }
        append_worker(&mut self.workers, worker);
    }

    /// Publishes each retained handle before exposing the worker to roster fan-out.
    #[verus_spec(
        with Tracked(added): Tracked<WorkerOffer<E>> -> receipts: Tracked<BroadcastReceipts<E>>
        requires
            old(self).linked(),
            worker_absent(old(self).entries(), worker.queue_id),
            can_publish(&worker.producer, added),
            added.1.remaining() >= 2 * seeds@.len(),
            forall|i: int| 0 <= i < seeds@.len() ==> #[trigger] make_entry.requires((&seeds@[i],)),
        ensures
            final(self).linked(),
            final(self).entries() == old(self).entries().push(worker),
            ({
                let i = old(self).entries().len() as int;
                let witness = final(self).witnesses()[i];
                &&& final(self).witnesses() == old(self).witnesses().insert(i, witness)
                &&& witness.0 == added.0
                &&& witness.2 == added.2
                &&& witness.1.remaining() == added.1.remaining() - 2 * seeds@.len()
                &&& witness.3@.contains(added.3@)
            }),
            forall|i: int| receipts@.contains_key(i) <==> 0 <= i < seeds@.len(),
            forall|i: int| 0 <= i < seeds@.len() ==> {
                &&& #[trigger] receipts@[i].1.accepted()
                &&& added.0.published_offer(&receipts@[i].1, receipts@[i].0@)
                &&& make_entry.ensures((&seeds@[i],), receipts@[i].0@)
            },
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the seed receipts to the unit return"
    )]
    pub(super) fn register_seeded<H>(
        &mut self,
        worker: Worker<T, E>,
        seeds: &[H],
        make_entry: impl Fn(&H) -> E,
    ) {
        let mut index = 0;
        proof_decl! {
            let ghost initial = added;
            let tracked (session, mut budget, observer, mut view) = added;
            ThreadView::contains_refl(view@);
            let tracked mut receipts: BroadcastReceipts<E> = Map::tracked_empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= seeds@.len(),
                session == initial.0,
                observer == initial.2,
                session.matches_producer(&worker.producer),
                !session.is_bounded(),
                session.owns_budget(&budget),
                session.observer_ready(&observer, view@),
                view@.contains(initial.3@),
                initial.1.remaining() >= 2 * seeds@.len(),
                budget.remaining() == initial.1.remaining() - 2 * index,
                forall|i: int| 0 <= i < seeds@.len() ==> #[trigger] make_entry.requires((&seeds@[i],)),
                forall|i: int| receipts.contains_key(i) <==> 0 <= i < index,
                forall|i: int| 0 <= i < index ==> {
                    &&& #[trigger] receipts[i].1.accepted()
                    &&& session.published_offer(&receipts[i].1, receipts[i].0@)
                    &&& make_entry.ensures((&seeds@[i],), receipts[i].0@)
                },
            decreases seeds@.len() - index,
        ))]
        while index < seeds.len() {
            let entry = make_entry(&seeds[index]);
            proof_decl! { let ghost seeded = entry; let ghost prior = view@; let tracked receipt; }
            let () = {
                proof_with! { Tracked(&session), Tracked(&observer), Tracked(&mut budget), Tracked(&mut view) => Tracked(receipt) }
                publish(&worker.producer, entry)
            };
            proof! {
                ThreadView::contains_trans(view@, prior, initial.3@);
                receipts.tracked_insert(index as int, (Ghost(seeded), receipt));
            }
            index += 1;
        }
        proof_decl! { let tracked remainder = (session, budget, observer, view); }
        proof_with! { Tracked(remainder) }
        self.append(worker);
        proof_with! { |= Tracked(receipts) }
        ()
    }

    #[verus_spec(worker =>
        with -> removed: Tracked<Option<WorkerOffer<E>>>
        requires old(self).linked(),
        ensures
            final(self).linked(),
            worker.is_none() <==> worker_absent(old(self).entries(), queue_id),
            removed@.is_some() == worker.is_some(),
            worker.is_none() ==> final(self).entries() == old(self).entries()
                && final(self).witnesses() == old(self).witnesses(),
            worker.is_some() ==> {
                &&& worker.unwrap().queue_id == queue_id
                &&& exists|i: int| 0 <= i < old(self).entries().len()
                    && #[trigger] old(self).entries()[i] == worker.unwrap()
                    && removed@ == Some(old(self).witnesses()[i])
                    && final(self).entries() == old(self).entries().update(i, old(self).entries().last()).drop_last()
                    && final(self).witnesses() == if i == old(self).entries().len() - 1 {
                        old(self).witnesses().remove(i)
                    } else {
                        old(self).witnesses().remove(old(self).entries().len() as int - 1)
                            .insert(i, old(self).witnesses()[old(self).entries().len() as int - 1])
                    }
            },
    )]
    pub(super) fn withdraw(&mut self, queue_id: u64) -> Option<Worker<T, E>> {
        proof_decl! { let tracked removed; }
        let worker = {
            proof_with! { Tracked(self.publication.borrow_mut()) => Tracked(removed) }
            withdraw_worker(&mut self.workers, queue_id)
        };
        proof_with! { |= Tracked(removed) }
        worker
    }

    #[verus_spec(
        with -> receipts: Tracked<BroadcastReceipts<E>>
        requires
            old(self).linked(),
            make_entry.requires(()),
            forall|i: int| 0 <= i < old(self).entries().len()
                ==> #[trigger] old(self).witnesses()[i].1.remaining() >= 2,
        ensures
            final(self).linked(),
            final(self).entries() == old(self).entries(),
            forall|i: int| receipts@.contains_key(i) <==> 0 <= i < final(self).entries().len(),
            forall|i: int| 0 <= i < final(self).entries().len() ==> {
                &&& #[trigger] can_publish(&final(self).entries()[i].producer, final(self).witnesses()[i])
                &&& final(self).witnesses()[i].0 == old(self).witnesses()[i].0
                &&& final(self).witnesses()[i].2 == old(self).witnesses()[i].2
                &&& final(self).witnesses()[i].1.remaining() == old(self).witnesses()[i].1.remaining() - 2
                &&& final(self).witnesses()[i].3@.contains(old(self).witnesses()[i].3@)
                &&& receipts@[i].1.accepted()
                &&& final(self).witnesses()[i].0.published_offer(&receipts@[i].1, receipts@[i].0@)
                &&& make_entry.ensures((), receipts@[i].0@)
            },
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the publication receipts to the unit return"
    )]
    pub(super) fn publish_all(&mut self, make_entry: impl Fn() -> E) {
        proof_decl! { let tracked receipts; }
        let () = {
            proof_with! { Tracked(self.publication.borrow_mut()) => Tracked(receipts) }
            publish_all_registered(&self.workers, make_entry)
        };
        proof! {
            assert forall|i: int| 0 <= i < self.entries().len() implies
                #[trigger] can_publish(&self.entries()[i].producer, self.witnesses()[i])
                && self.witnesses()[i].0 == old(self).witnesses()[i].0
                && self.witnesses()[i].2 == old(self).witnesses()[i].2
                && self.witnesses()[i].1.remaining() == old(self).witnesses()[i].1.remaining() - 2
                && self.witnesses()[i].3@.contains(old(self).witnesses()[i].3@)
                && receipts[i].1.accepted()
                && self.witnesses()[i].0.published_offer(&receipts[i].1, receipts[i].0@)
                && make_entry.ensures((), receipts[i].0@) by {
                assert(can_publish(&self.workers@[i].producer, self.publication@[i]));
            }
        }
        proof_with! { |= Tracked(receipts) }
        ()
    }
}
