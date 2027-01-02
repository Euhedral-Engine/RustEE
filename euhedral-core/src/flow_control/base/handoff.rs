// verus: proven
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{
    MpCycleBudget, MpCycleObserver, MpLiveSession, MpOfferReceipt, TaggedSlot,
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
#[path = "../verus/handoff_setup.rs"]
mod handoff_setup;
#[cfg(verus_keep_ghost)]
pub(super) use handoff_setup::{
    QueueStart, WorkerOffer, can_publish, initial_queue_budget, queue_start_ready,
};

/// Constructs both handles and binds them to the same growing publication session.
#[verus_spec(handles =>
    with -> setup: Tracked<QueueStart<T>>
    requires MpscQueue::<T>::supported_pool_limit(pooled_chunks),
    ensures
        queue_start_ready(handles, setup@),
        setup@.1.remaining() == initial_queue_budget(chunk_size),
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

#[cfg(verus_keep_ghost)]
use handoff_setup::split_queue_start;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;

/// Constructs a queue and reserves a separate observer and credit share for registry offers.
#[verus_spec(handles =>
    with Ghost(requested): Ghost<nat> -> shares: (Tracked<QueueStart<T>>, Tracked<WorkerOffer<T>>, Ghost<nat>)
    requires MpscQueue::<T>::supported_pool_limit(pooled_chunks),
    ensures
        queue_start_ready(handles, shares.0@),
        can_publish(&handles.0, shares.1@),
        shares.1@.0.same_session(&shares.0@.0),
        shares.2@ == initial_queue_budget(chunk_size),
        shares.0@.1.remaining() + shares.1@.1.remaining() == shares.2@,
        shares.0@.1.remaining() == shares.2@ - shares.1@.1.remaining(),
        shares.1@.1.remaining() == if requested < shares.2@ { requested } else { shares.2@ },
        shares.0@.2.id() != shares.1@.2.id(),
        shares.0@.2.share() == shares.1@.2.share(),
    opens_invariants any
)]
pub(super) fn new_registered_queue<T>(
    chunk_size: usize,
    pooled_chunks: usize,
) -> (Producer<T, Multi>, Consumer<T, Single>) {
    proof_decl! { let tracked setup; }
    let handles = {
        proof_with! { => Tracked(setup) }
        new_queue(chunk_size, pooled_chunks)
    };
    proof_decl! {
        let ghost total = setup.1.remaining();
        let ghost reserved = if requested < total { requested } else { total };
        let tracked (worker, publisher) =
            split_queue_start(handles, setup, create_open_invariant_credit(), reserved);
    }
    proof_with! { |= (Tracked(worker), Tracked(publisher), Ghost(total)) }
    handles
}
