// verus: proven
use super::Worker;
use crate::flow_control::handoff::{WorkerOffer, can_publish};
use euhedral_data_structures::queues::{MpOfferReceipt, TaggedSlot};
use vstd::prelude::*;

pub(in crate::flow_control) type WorkerOffers<E> = Map<int, WorkerOffer<E>>;

pub(in crate::flow_control) type BroadcastReceipts<E> =
    Map<int, (Ghost<E>, MpOfferReceipt<E, TaggedSlot<E>>)>;

verus! {

pub(in crate::flow_control) open spec fn roster_matches<T, E>(
    workers: Seq<Worker<T, E>>,
    access: WorkerOffers<E>,
) -> bool {
    &&& forall|i: int| access.contains_key(i) <==> 0 <= i < workers.len()
    &&& forall|i: int| 0 <= i < workers.len() ==> #[trigger] can_publish(&workers[i].producer, access[i])
}

pub(in crate::flow_control) open spec fn fanout_effect<T, E>(
    workers: Seq<Worker<T, E>>,
    before: WorkerOffers<E>,
    after: WorkerOffers<E>,
    receipts: BroadcastReceipts<E>,
) -> bool {
    &&& roster_matches(workers, after)
    &&& forall|i: int| receipts.contains_key(i) <==> 0 <= i < workers.len()
    &&& forall|i: int| 0 <= i < workers.len() ==> {
        &&& #[trigger] can_publish(&workers[i].producer, after[i])
        &&& after[i].0 == before[i].0
        &&& after[i].2 == before[i].2
        &&& after[i].1.remaining() == before[i].1.remaining() - 2
        &&& after[i].3@.contains(before[i].3@)
        &&& receipts[i].1.accepted()
        &&& after[i].0.published_offer(&receipts[i].1, receipts[i].0@)
    }
}

pub(in crate::flow_control) proof fn append_offer<T, E>(
    workers: Seq<Worker<T, E>>,
    worker: Worker<T, E>,
    tracked access: &mut WorkerOffers<E>,
    tracked added: WorkerOffer<E>,
)
    requires
        roster_matches(workers, *old(access)),
        can_publish(&worker.producer, added),
    ensures
        roster_matches(workers.push(worker), *final(access)),
        *final(access) == old(access).insert(workers.len() as int, added),
{
    access.tracked_insert(workers.len() as int, added);
    assert forall|i: int| 0 <= i < workers.push(worker).len() implies
        #[trigger] can_publish(&workers.push(worker)[i].producer, access[i]) by {
        if i < workers.len() {
            assert(can_publish(&workers[i].producer, old(access)[i]));
        }
    }
}

pub(in crate::flow_control) proof fn remove_offer<T, E>(
    workers: Seq<Worker<T, E>>,
    index: int,
    tracked access: &mut WorkerOffers<E>,
) -> (tracked removed: WorkerOffer<E>)
    requires
        roster_matches(workers, *old(access)),
        0 <= index < workers.len(),
    ensures
        roster_matches(workers.update(index, workers.last()).drop_last(), *final(access)),
        removed == old(access)[index],
        *final(access) == if index == workers.len() - 1 {
            old(access).remove(index)
        } else {
            old(access).remove(workers.len() as int - 1).insert(index, old(access)[workers.len() as int - 1])
        },
{
    let last = workers.len() as int - 1;
    let tracked removed = access.tracked_remove(index);
    if index != last {
        let tracked moved = access.tracked_remove(last);
        access.tracked_insert(index, moved);
    }
    let after = workers.update(index, workers.last()).drop_last();
    assert forall|i: int| 0 <= i < after.len() implies
        #[trigger] can_publish(&after[i].producer, access[i]) by {
        let source = if i == index { last } else { i };
        assert(can_publish(&workers[source].producer, old(access)[source]));
        assert(after[i] == workers[source]);
        assert(access[i] == old(access)[source]);
    }
    removed
}

} // verus!
