// verus: proven
//! Bounded tagged poll using its original slot and consumer cursor.

use super::super::{BoundedConsume, Core, PhysicalReader, RoleRight, ViewSeen};
use super::{BoundedRead, ConsumeOutcome};
use crate::queues::chunk::boxed_storage::bounded_poll_types::{
    TaggedEnqueueEvidence, TaggedPollEvidence,
};
use crate::queues::chunk::boxed_storage::{TaggedReadParts, TaggedVacancy};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::physical::TaggedOffer;
use crate::queues::chunk::{ReceiverFront, TaggedSlot};
use crate::queues::consumer_reader::ReaderLease;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    ObservedItem, bounded_poll_completed, claims_publication, poll_observation,
    types::BoundedPollRead,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::empty_slots::tagged_parking_id;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::PollReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{EnqueuedPublication, Publication};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;


pub(in crate::queues) proof fn tagged_poll_observes_full<T>(
    evidence: TaggedPollEvidence<T>, core: &Core<T, TaggedSlot<T>>, item: Option<T>,
)
    requires item.is_some(), TaggedSlot::<T>::result_matches(core, item, evidence),
    ensures TaggedSlot::<T>::observation(evidence).slot.word == FULL,
{}

closed spec fn describe_publication<T>(
    record: Publication<TaggedReadParts<T>, u8>, registry: InstanceId,
) -> ObservedItem<T, u8> {
    ObservedItem {
        registry, ticket: record.ticket, cell: record.cell, message: record.message,
        item: record.payload.0.value().value(),
    }
}

pub(in crate::queues::chunk) proof fn retain_tagged_enqueue<T>(
    core: &Core<T, TaggedSlot<T>>, tracked witness: EnqueuedPublication<TaggedReadParts<T>, u8>,
) -> (tracked kept: TaggedEnqueueEvidence<T>)
    requires Some(witness.registry()) == core.tagged_bounded_protocol().shared_key().registry,
    ensures
        Some(witness.registry()) == TaggedSlot::<T>::registry(core),
        TaggedSlot::<T>::enqueued(kept) == (ObservedItem {
            registry: witness.registry(), ticket: witness.record().ticket, cell: witness.record().cell,
            message: witness.record().message, item: witness.record().payload.0.value().value(),
        }),
{
    TaggedEnqueueEvidence { witness }
}

/// The accepted offer a producer's evidence stands for: the item it pushed is the one the queue's
/// destructor drops at the evidence's ticket while the queue still holds it.
pub(in crate::queues::chunk) proof fn tagged_offer<T>(
    tracked evidence: TaggedEnqueueEvidence<T>,
) -> (tracked offer: TaggedOffer<T>)
    ensures
        offer.registry() == TaggedSlot::<T>::enqueued(evidence).registry,
        offer.ticket() == TaggedSlot::<T>::enqueued(evidence).ticket,
        offer.item() == TaggedSlot::<T>::enqueued(evidence).item,
{
    TaggedOffer::new(evidence.witness)
}

impl<T> BoundedRead<T> for TaggedSlot<T> {
    type Word = u8;
    type Evidence = TaggedPollEvidence<T>;
    type EnqueueEvidence = TaggedEnqueueEvidence<T>;

    open spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& core.tagged_bounded_protocol().matches_core(core)
        &&& reader.id() == core.tagged_bounded_protocol().reader_id()
    }

    open spec fn reader_key(core: &Core<T, Self>) -> BoundedKey {
        core.tagged_bounded_protocol().window_key()
    }

    closed spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<u8> {
        poll_observation(evidence.events, evidence.sample)
    }

    closed spec fn registry(core: &Core<T, Self>) -> Option<InstanceId> {
        core.tagged_bounded_protocol().shared_key().registry
    }

    closed spec fn enqueued(evidence: Self::EnqueueEvidence) -> ObservedItem<T, u8> {
        let witness = evidence.witness;
        describe_publication(witness.record(), witness.registry())
    }

    closed spec fn claimed(evidence: Self::Evidence) -> Option<ObservedItem<T, u8>> {
        if let Some(witness) = evidence.claim {
            Some(describe_publication(witness.record(), witness.registry()))
        } else {
            None
        }
    }

    proof fn agree_with_enqueue(tracked poll: &Self::Evidence, tracked enqueue: &Self::EnqueueEvidence) {
        let tracked claimed = poll.claim.tracked_borrow();
        claimed.agrees_with(&enqueue.witness);
    }

    open spec fn vacancy() -> u8 { EMPTY }

    /// The tagged storage lends no front, so no held front is ready.
    open spec fn held_ready(core: &Core<T, Self>, front: (), reader: PhysicalReader, view: ThreadView) -> bool {
        false
    }

    open spec fn held_item(front: ()) -> Option<T> { None }

    closed spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool {
        let protocol = core.tagged_bounded_protocol();
        let events = evidence.events;
        let front = events.front;
        &&& item.is_none() == events.consumed.is_none()
        &&& claims_publication(protocol.shared_key().registry, events, evidence.claim)
        &&& item.is_some() ==> {
            let hit = events.consumed.unwrap();
            &&& front.word == FULL
            &&& item.unwrap() == hit.publication.0.value().value()
            &&& crate::queues::chunk::tagged_payload::physical::records(protocol.slot_values(),
                front.index, hit.publication, front.point, front.publication.unwrap())
        }
    }
}

} // verus!

#[verus_verify]
impl<T> BoundedConsume<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn poll_bounded(
        core: &Core<T, Self>,
        _role: Tracked<&RoleRight>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _held: Tracked<Option<ReceiverFront<Self>>>,
        _credit: Tracked<Option<OpenInvariantCredit>>,
    ) -> ConsumeOutcome<T, Self> {
        let _protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(core);
            let tracked role = _role.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let ghost before = view@;
            let ghost prior = reader@.unclaimed();
            let ghost binding = core.binding_for_slots(protocol.slot_values());
            let tracked cursor;
            let ghost sample;
        }
        // SAFETY: The consumer owns the published head of the stationary allocation.
        let (slot, head) = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(&*reader), Tracked(&mut *view)
                    => (Tracked(cursor), Ghost(sample))
            }
            core.bounded_front_slot::<TaggedReadParts<T>, TaggedVacancy<T>, u8>()
        };
        proof_decl! { let ghost events; let tracked receipt; }
        // SAFETY: This is the exact bounded front selected by the same exclusive consumer.
        let item = unsafe {
            proof_with! {
                Tracked(protocol), Tracked(role), Tracked(reader), Tracked(view), Tracked(cursor), Ghost(sample)
                    => (Ghost(events), Tracked(receipt))
            }
            slot.poll_bounded_payload(core, head)
        };
        proof_decl! {
            ThreadView::contains_trans(view@, sample.after, before);
            let ghost key = Self::reader_key(core);
            let ghost front = events.front;
            let ghost slot_count = key.cells.len();
            slot.bounded_word_is_tag();
            assert(front.index < slot_count);
            assert(front.index as int == prior.ticket % slot_count as int);
            assert(slot.bounded_word() == key.cells[front.index as int]);
            assert(sample.at(core.head_counter().loc(), prior.ticket, before, front.before));
            assert(front.at(key.cells[front.index as int], prior.ticket, front.index,
                Self::vacancy(), sample.after, front.after));
            let tracked evidence = TaggedPollEvidence { sample, events, claim: receipt };
            assert(Self::result_matches(core, item, evidence));
            assert(bounded_poll_completed(core, prior, reader@, item, evidence, before, view@));
        }
        verus_exec_expr! { (item, Tracked(evidence)) }
    }
    #[inline(always)]
    unsafe fn resume_bounded(
        core: &Core<T, Self>,
        _role: Tracked<&RoleRight>,
        _lease: Tracked<ReaderLease>,
        _view: Tracked<&ViewSeen>,
        _credit: Tracked<OpenInvariantCredit>,
        _reissue_credit: Tracked<OpenInvariantCredit>,
    ) -> Tracked<(ReaderLease, Option<ReceiverFront<Self>>)> {
        let _ = core;
        proof_decl! {
            let tracked lease = _lease.get();
            tagged_parking_id::<T>(core.tagged_bounded_protocol());
            let tracked out = (lease, None);
        }
        verus_exec_expr! { Tracked(out) }
    }
}
