// verus: proven
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{
    MpConsumerHead, MpCycleBudget, MpCycleObserver, MpLiveSession, MpOfferReceipt, TaggedSlot,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[inline]
#[verus_spec(
    with Tracked(session): Tracked<&MpLiveSession<T, TaggedSlot<T>>>,
        Tracked(observer): Tracked<&MpCycleObserver>,
        Tracked(budget): Tracked<&mut MpCycleBudget>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> receipt: Tracked<MpOfferReceipt<T, TaggedSlot<T>>>
    requires
        session.matches_producer(producer),
        !session.is_bounded(),
        session.owns_budget(old(budget)),
        session.observer_ready(observer, old(view)@),
        old(budget).remaining() >= 2,
    ensures
        final(view)@.contains(old(view)@),
        session.owns_budget(final(budget)),
        final(budget).remaining() == old(budget).remaining() - 2,
        session.observer_ready(observer, final(view)@),
        receipt@.accepted(),
        receipt@.item() == Some(item),
        session.published_offer(&receipt@, item),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the verified signature returns a tracked receipt"
)]
pub(super) fn publish<T>(producer: &Producer<T, Multi>, item: T) {
    proof_with! { Tracked(session), Tracked(observer), Tracked(budget), Tracked(view) => Tracked(receipt) }
    let result = producer.offer(item);
    if result.is_err() {
        unreachable!("upstream handle queues are unbounded");
    }
    proof_with! { |= Tracked(receipt) }
    ()
}

#[cfg(verus_keep_ghost)]
pub(super) type QueueStart<T> = (
    MpLiveSession<T, TaggedSlot<T>>,
    MpCycleBudget,
    MpCycleObserver,
    MpConsumerHead<T, TaggedSlot<T>>,
    ViewSeen,
    ViewSeen,
);

/// Constructs both handles and binds them to the same growing publication session.
#[verus_spec(handles =>
    with -> setup: Tracked<QueueStart<T>>
    requires MpscQueue::<T>::supported_pool_limit(pooled_chunks),
    ensures
        setup@.0.matches_producer(&handles.0),
        setup@.0.matches_consumer(&handles.1),
        !setup@.0.is_bounded(),
        setup@.0.owns_budget(&setup@.1),
        setup@.0.observer_ready(&setup@.2, setup@.4@),
        setup@.0.consumer_head_ready(&setup@.3, setup@.4@),
        handles.1.mp_attached_at(setup@.5@),
        handles.1.mp_consumed() == 0,
)]
pub(super) fn new_queue<T>(
    chunk_size: usize,
    pooled_chunks: usize,
) -> (Producer<T, Multi>, Consumer<T, Single>) {
    proof_decl! {
        let tracked birth;
        let tracked consumer_view;
        let tracked producer_view;
        let tracked idle;
    }
    let (_queue, producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(producer_view), Tracked(consumer_view), Tracked(birth), Tracked(idle)) }
        MpscQueue::<T>::with_pool_and_handles(chunk_size, pooled_chunks)
    };
    proof_decl! {
        Multi::permits_shared_ownership();
        Single::requires_exclusive_ownership();
        let tracked (session, budget, observer, head, view) =
            _queue.start_live_mp_growing(pooled_chunks, birth);
        session.bind_producer(&_queue, &producer);
        session.bind_consumer(&_queue, &consumer);
        let tracked setup = (session, budget, observer, head, view, consumer_view);
    }
    proof_with! { |= Tracked(setup) }
    (producer, consumer)
}
