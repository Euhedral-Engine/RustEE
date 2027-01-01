// verus: proven
use euhedral_data_structures::queues::{
    MpCycleBudget, MpCycleObserver, MpLiveSession, MpOfferReceipt, Multi, Producer, TaggedSlot,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

pub(in crate::flow_control) type WorkerOffer<E> = (
    MpLiveSession<E, TaggedSlot<E>>,
    MpCycleBudget,
    MpCycleObserver,
    ViewSeen,
);

pub(in crate::flow_control) type WorkerOffers<E> = Map<int, WorkerOffer<E>>;

pub(in crate::flow_control) type BroadcastReceipts<E> =
    Map<int, (Ghost<E>, MpOfferReceipt<E, TaggedSlot<E>>)>;

verus! {

pub(in crate::flow_control) open spec fn can_publish<E>(producer: &Producer<E, Multi>, access: WorkerOffer<E>) -> bool {
    &&& access.0.matches_producer(producer)
    &&& !access.0.is_bounded()
    &&& access.0.owns_budget(&access.1)
    &&& access.0.observer_ready(&access.2, access.3@)
}

} // verus!
