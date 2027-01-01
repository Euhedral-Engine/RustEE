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

pub(super) fn append_worker<T, E>(workers: &mut Vec<Worker<T, E>>, worker: Worker<T, E>)
    requires worker_absent(old(workers)@, worker.queue_id),
    ensures
        final(workers)@ == old(workers)@.push(worker),
        forall|i: int| 0 <= i < old(workers)@.len() ==> #[trigger] final(workers)@[i].queue_id != worker.queue_id,
{
    workers.push(worker);
}

pub(super) fn withdraw_worker<T, E>(workers: &mut Vec<Worker<T, E>>, queue_id: u64) -> (worker: Option<Worker<T, E>>)
    ensures
        worker.is_none() <==> worker_absent(old(workers)@, queue_id),
        worker.is_none() ==> final(workers)@ == old(workers)@,
        worker.is_some() ==> {
            &&& worker.unwrap().queue_id == queue_id
            &&& final(workers)@.len() + 1 == old(workers)@.len()
            &&& exists|i: int| 0 <= i < old(workers)@.len()
                && #[trigger] old(workers)@[i] == worker.unwrap()
                && final(workers)@ == old(workers)@.update(i, old(workers)@.last()).drop_last()
        },
{
    let index = worker_index(workers, queue_id)?;
    let worker = workers.swap_remove(index);
    assert(old(workers)@[index as int] == worker);
    Some(worker)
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
