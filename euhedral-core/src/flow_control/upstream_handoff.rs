// verus: proven

use super::claim::Claim;
use super::upstream_schedule::{release_serviced, take_shuffled};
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

/// A handle and the productivity last observed by this worker.
pub(crate) struct QueueEntry<H> {
    pub(super) handle: H,
    pub(super) productive: bool,
}

#[verifier::reject_recursive_types(H)]
pub(super) struct Dequeued<H> {
    entry: QueueEntry<H>,
    #[cfg(verus_keep_ghost)]
    receipt: Tracked<MpDequeue<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>,
}

impl<H> Dequeued<H> {
    pub(super) closed spec fn observation(&self) -> MpDequeue<QueueEntry<H>, TaggedSlot<QueueEntry<H>>> {
        self.receipt@
    }

    pub(super) closed spec fn from_session(
        &self,
        session: &MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>,
    ) -> bool {
        &&& session.dequeued(&self.receipt@)
        &&& self.receipt@.item().handle == self.entry.handle
    }

    pub(super) closed spec fn payload(&self) -> QueueEntry<H> {
        self.entry
    }

    #[inline]
    pub(super) fn handle(&self) -> (handle: &H)
        ensures *handle == self.payload().handle,
    {
        &self.entry.handle
    }

    #[inline]
    pub(super) fn productive(&self) -> (productive: bool)
        ensures productive == self.payload().productive,
    {
        self.entry.productive
    }

    #[inline]
    pub(super) fn set_productive(&mut self, productive: bool)
        ensures
            final(self).payload().handle == old(self).payload().handle,
            final(self).payload().productive == productive,
            final(self).observation() == old(self).observation(),
            forall|session: &MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>|
                #[trigger] old(self).from_session(session) ==> final(self).from_session(session),
    {
        self.entry.productive = productive;
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) struct UpstreamHandoff<T> {
    consumer: Consumer<QueueEntry<T>, Single>,
    producer: Producer<QueueEntry<T>, Multi>,
    #[allow(dead_code, reason = "erased queue custody")]
    #[cfg(verus_keep_ghost)]
    setup: Tracked<super::handoff::QueueStart<QueueEntry<T>>>,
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

    pub(super) closed spec fn session(&self) -> MpLiveSession<QueueEntry<T>, TaggedSlot<QueueEntry<T>>> {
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
        requires MpscQueue::<QueueEntry<T>>::supported_pool_limit(pooled_chunks),
        ensures out.1.linked(), out.1.session().matches_producer(&out.0),
    )]
    pub(super) fn new(
        chunk_size: usize,
        pooled_chunks: usize,
    ) -> (Producer<QueueEntry<T>, Multi>, Self) {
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
        requires old(self).linked(),
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget(),
            result matches Some(item) ==> item.from_session(&final(self).session()),
        opens_invariants any
    )]
    #[allow(
        clippy::question_mark,
        reason = "Verus checks the branch that obtains the dequeue receipt"
    )]
    pub(super) fn poll(&mut self) -> Option<Dequeued<T>> {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! { Tracked(&setup.0), Tracked(&mut setup.5) => Tracked(dequeued) }
        let result = poll(&mut self.consumer);
        let Some(entry) = result else {
            return None;
        };
        proof_decl! { let tracked receipt = dequeued.tracked_unwrap(); }
        Some(Dequeued {
            entry,
            #[cfg(verus_keep_ghost)]
            receipt: verus_exec_expr! { Tracked(receipt) },
        })
    }

    #[inline]
    #[verus_spec(
        with -> receipt: Tracked<MpOfferReceipt<QueueEntry<T>, TaggedSlot<QueueEntry<T>>>>
        requires old(self).linked(), old(self).budget() >= 2,
            item.from_session(&old(self).session()),
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget() - 2,
            final(self).session().published_offer(&receipt@, item.payload()),
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the verified signature returns a tracked receipt"
    )]
    pub(super) fn offer(&mut self, item: Dequeued<T>) {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! {
            Tracked(&setup.0), Tracked(&setup.2), Tracked(&mut setup.1), Tracked(&mut setup.4)
                => Tracked(receipt)
        }
        let () = super::handoff::publish(&self.producer, item.entry);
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
        consumer: Consumer<QueueEntry<T>, Single>,
        producer: Producer<QueueEntry<T>, Multi>,
    ) -> Self {
        Self { consumer, producer }
    }
}

#[inline]
#[verus_spec(selected =>
    with Ghost(session): Ghost<MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>
    requires
        0 < old(entries)@.len() <= u64::MAX,
        forall|i: int| 0 <= i < old(entries)@.len() ==> #[trigger] old(entries)@[i].from_session(&session),
    ensures
        selected.from_session(&session),
        final(entries)@.len() + 1 == old(entries)@.len(),
        forall|i: int| 0 <= i < final(entries)@.len() ==> #[trigger] final(entries)@[i].from_session(&session),
)]
pub(super) fn shuffle_dequeued<H>(entries: &mut Vec<Dequeued<H>>, seed: u64) -> Dequeued<H> {
    let selected = take_shuffled(entries, seed);
    proof_decl! {
        let ghost index = (seed as int * old(entries)@.len()) / 0x1_0000_0000_0000_0000;
        assert forall|i: int| 0 <= i < final(entries)@.len()
            implies #[trigger] final(entries)@[i].from_session(&session) by {
            if i == index {
                assert(final(entries)@[i] == old(entries)@[old(entries)@.len() - 1]);
            } else {
                assert(final(entries)@[i] == old(entries)@[i]);
            }
        }
    }
    selected
}

#[inline]
#[verus_spec(requeue =>
    with Ghost(session): Ghost<MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>
    requires
        entry.from_session(&session),
        (*old(pending)) matches Some(held) ==> held.from_session(&session),
        claim.is_some() ==> release.requires((&entry, claim.unwrap())),
    ensures
        claim.is_some() ==> release.ensures((&entry, claim.unwrap()), ()),
        (*final(pending)) matches Some(held) ==> held.from_session(&session),
        requeue matches Some(item) ==> item.from_session(&session),
        if !hold || (!stopped && *old(pending_stopped) && old(pending).is_some()) {
            &&& *final(pending) == *old(pending)
            &&& *final(pending_stopped) == *old(pending_stopped)
            &&& requeue == Some(entry)
        } else {
            &&& *final(pending) == Some(entry)
            &&& *final(pending_stopped) == stopped
            &&& requeue == *old(pending)
        },
)]
pub(super) fn finish_dequeued<H>(
    claim: Option<Claim>,
    release: impl FnOnce(&Dequeued<H>, Claim),
    pending: &mut Option<Dequeued<H>>,
    pending_stopped: &mut bool,
    entry: Dequeued<H>,
    hold: bool,
    stopped: bool,
) -> Option<Dequeued<H>> {
    release_serviced(
        claim,
        release,
        pending,
        pending_stopped,
        entry,
        hold,
        stopped,
    )
}
