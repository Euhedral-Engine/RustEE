// verus: proven

use euhedral_data_structures::queues::{Consumer, Multi, Producer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{MpDequeue, MpLiveSession, TaggedSlot};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{MpOfferReceipt, MpscQueue};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[inline]
#[verus_spec(result =>
    with Tracked(session): Tracked<&MpLiveSession<T, TaggedSlot<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> dequeued: Tracked<Option<MpDequeue<T, TaggedSlot<T>>>>
    requires
        session.matches_consumer(old(consumer)),
        old(consumer).mp_attached_at(old(view)@),
    ensures
        session.matches_consumer(final(consumer)),
        final(consumer).mp_attached_at(final(view)@),
        final(view)@.contains(old(view)@),
        dequeued@.is_some() == result.is_some(),
        result matches Some(entry) ==> dequeued@ matches Some(receipt)
            && session.dequeued(&receipt) && receipt.item() == entry,
    opens_invariants any
)]
pub(super) fn poll<T>(consumer: &mut Consumer<T, Single>) -> Option<T> {
    proof_with! { Tracked(&mut *view), Tracked(None) => (_, _, Tracked(dequeued), _, _) }
    let result = consumer.poll();
    proof_decl! {
        session.bind_same_consumer(old(consumer), final(consumer));
        if let Some(receipt) = &dequeued {
            session.bind_dequeue(final(consumer), receipt);
        }
    }
    proof_with! { |= Tracked(dequeued) }
    result
}

verus! {

#[verifier::reject_recursive_types(T)]
pub(super) struct UpstreamHandoff<T> {
    consumer: Consumer<T, Single>,
    producer: Producer<T, Multi>,
    #[allow(dead_code, reason = "erased queue custody")]
    #[cfg(verus_keep_ghost)]
    setup: Tracked<super::handoff::QueueStart<T>>,
}

impl<T> UpstreamHandoff<T> {
    pub(super) closed spec fn linked(&self) -> bool {
        let setup = self.setup@;
        &&& setup.0.matches_consumer(&self.consumer)
        &&& setup.0.matches_producer(&self.producer)
        &&& !setup.0.is_bounded()
        &&& setup.0.owns_budget(&setup.1)
        &&& setup.0.observer_ready(&setup.2, setup.4@)
        &&& self.consumer.mp_attached_at(setup.5@)
    }

    pub(super) closed spec fn session(&self) -> MpLiveSession<T, TaggedSlot<T>> {
        self.setup@.0
    }

    pub(super) closed spec fn budget(&self) -> nat {
        self.setup@.1.remaining()
    }
}

} // verus!

#[verus_verify]
impl<T> UpstreamHandoff<T> {
    #[verus_spec(out =>
        requires MpscQueue::<T>::supported_pool_limit(pooled_chunks),
        ensures out.1.linked(), out.1.session().matches_producer(&out.0),
    )]
    pub(super) fn new(chunk_size: usize, pooled_chunks: usize) -> (Producer<T, Multi>, Self) {
        proof_with! { => Tracked(setup) }
        let (producer, consumer) = super::handoff::new_queue(chunk_size, pooled_chunks);
        let registration = producer.clone();
        proof_decl! { setup.0.bind_cloned_producer(&producer, &registration); }
        (
            registration,
            Self {
                consumer,
                producer,
                #[cfg(verus_keep_ghost)]
                setup: verus_exec_expr! { Tracked(setup) },
            },
        )
    }

    #[inline]
    #[verus_spec(result =>
        with -> dequeued: Tracked<Option<MpDequeue<T, TaggedSlot<T>>>>
        requires old(self).linked(),
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget(),
            dequeued@.is_some() == result.is_some(),
            result matches Some(item) ==> dequeued@ matches Some(receipt)
                && final(self).session().dequeued(&receipt) && receipt.item() == item,
        opens_invariants any
    )]
    pub(super) fn poll(&mut self) -> Option<T> {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! { Tracked(&setup.0), Tracked(&mut setup.5) => Tracked(dequeued) }
        let result = poll(&mut self.consumer);
        proof_with! { |= Tracked(dequeued) }
        result
    }

    #[inline]
    #[verus_spec(
        with -> receipt: Tracked<MpOfferReceipt<T, TaggedSlot<T>>>
        requires old(self).linked(), old(self).budget() >= 2,
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget() - 2,
            final(self).session().published_offer(&receipt@, item),
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the verified signature returns a tracked receipt"
    )]
    pub(super) fn offer(&mut self, item: T) {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! {
            Tracked(&setup.0), Tracked(&setup.2), Tracked(&mut setup.1), Tracked(&mut setup.4)
                => Tracked(receipt)
        }
        let () = super::handoff::publish(&self.producer, item);
        proof_with! { |= Tracked(receipt) }
        ()
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> UpstreamHandoff<T> {
    pub(super) fn size_long(&self) -> u64 {
        self.consumer.size_long()
    }

    #[cfg(test)]
    pub(super) fn from_handles(
        consumer: Consumer<T, Single>,
        producer: Producer<T, Multi>,
    ) -> Self {
        Self { consumer, producer }
    }
}
