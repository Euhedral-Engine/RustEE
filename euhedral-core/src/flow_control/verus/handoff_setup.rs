// verus: proven
use euhedral_data_structures::queues::{
    Consumer, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpLiveSession, Multi, Producer,
    Single, TaggedSlot,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

pub(in crate::flow_control) type QueueStart<T> = (
    MpLiveSession<T, TaggedSlot<T>>,
    MpCycleBudget,
    MpCycleObserver,
    MpConsumerHead<T, TaggedSlot<T>>,
    ViewSeen,
    ViewSeen,
);

verus! {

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

} // verus!
