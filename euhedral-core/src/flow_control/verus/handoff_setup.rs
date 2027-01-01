// verus: proven
use euhedral_data_structures::queues::{
    Consumer, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpLiveSession, Multi, Producer,
    Single, TaggedSlot,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

pub(in crate::flow_control) type QueueStart<T> = (
    MpLiveSession<T, TaggedSlot<T>>,
    MpCycleBudget,
    MpCycleObserver,
    MpConsumerHead<T, TaggedSlot<T>>,
    ViewSeen,
    ViewSeen,
);

pub(in crate::flow_control) type WorkerOffer<E> = (
    MpLiveSession<E, TaggedSlot<E>>,
    MpCycleBudget,
    MpCycleObserver,
    ViewSeen,
);

verus! {

pub(in crate::flow_control) open spec fn can_publish<E>(producer: &Producer<E, Multi>, access: WorkerOffer<E>) -> bool {
    &&& access.0.matches_producer(producer)
    &&& !access.0.is_bounded()
    &&& access.0.owns_budget(&access.1)
    &&& access.0.observer_ready(&access.2, access.3@)
}


pub(in crate::flow_control) open spec fn queue_start_ready<T>(
    handles: (Producer<T, Multi>, Consumer<T, Single>),
    setup: QueueStart<T>,
) -> bool {
    &&& setup.0.matches_producer(&handles.0)
    &&& setup.0.matches_consumer(&handles.1)
    &&& !setup.0.is_bounded()
    &&& setup.0.owns_budget(&setup.1)
    &&& setup.0.observer_ready(&setup.2, setup.4@)
    &&& setup.0.consumer_head_ready(&setup.3, setup.4@)
    &&& handles.1.mp_attached_at(setup.5@)
    &&& handles.1.mp_consumed() == 0
}


pub(in crate::flow_control) proof fn split_queue_start<T>(
    handles: (Producer<T, Multi>, Consumer<T, Single>),
    tracked setup: QueueStart<T>,
    tracked credit: OpenInvariantCredit,
    registry_credits: nat,
) -> (tracked shares: (QueueStart<T>, WorkerOffer<T>))
    requires
        queue_start_ready(handles, setup),
        registry_credits <= setup.1.remaining(),
    ensures
        queue_start_ready(handles, shares.0),
        can_publish(&handles.0, shares.1),
        shares.0.0 == setup.0,
        shares.1.0.same_session(&setup.0),
        shares.0.1.remaining() == setup.1.remaining() - registry_credits,
        shares.1.1.remaining() == registry_credits,
        shares.0.2.id() == setup.2.id(),
        shares.1.2.id() != shares.0.2.id(),
        shares.0.2.share() == setup.2.share() / (2 as real),
        shares.1.2.share() == shares.0.2.share(),
        shares.0.3 == setup.3,
        shares.0.4@ == setup.4@,
        shares.1.3@ == setup.4@,
        shares.0.5@ == setup.5@,
    opens_invariants [setup.0.namespace()]
{
    let tracked (session, mut budget, observer, head, producer_view, consumer_view) = setup;
    let tracked peer = session.clone_session();
    let tracked publication = budget.split_for(&session, registry_credits);
    let tracked (observer, publisher) = session.enter_peer_observer(credit, observer, producer_view@);
    (
        (session, budget, observer, head, producer_view, consumer_view),
        (peer, publication, publisher, producer_view),
    )
}

} // verus!
