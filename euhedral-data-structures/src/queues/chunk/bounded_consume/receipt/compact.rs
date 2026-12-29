// verus: proven
//! Bounded compact poll using its original slot and consumer cursor.

use super::super::{BoundedConsume, Core, PhysicalReader, RoleRight, ViewSeen};
use super::{BoundedRead, ConsumeOutcome};
use crate::queues::chunk::boxed_storage::CompactReadParts;
use crate::queues::chunk::boxed_storage::bounded_poll_types::{
    CompactEnqueueEvidence, CompactPollEvidence,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::physical::CompactOffer;
use crate::queues::chunk::{CompactPointer, PointerSlot, ReceiverFront};
use crate::queues::consumer_reader::ReaderLease;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    ObservedItem, bounded_poll_completed, claims_publication, poll_observation,
    types::BoundedPollRead,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::HeldCompactFront;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::parked_front::ParkedCompactFront;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::empty_slots::{compact_held_ready, compact_parking_id};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontRead;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::{CompactReload, PollReceipt};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{EnqueuedPublication, Publication};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;


pub(in crate::queues) closed spec fn compact_poll_reload<T>(evidence: CompactPollEvidence<T>) -> Option<CompactReload> {
    if evidence.events.consumed.is_some() { Some(evidence.events.consumed.unwrap().reload) } else { None }
}

pub(in crate::queues) proof fn compact_reload_matches<T: CompactPointer>(
    evidence: CompactPollEvidence<T>, core: &Core<T, PointerSlot<T>>, item: Option<T>,
)
    requires item.is_some(), PointerSlot::<T>::result_matches(core, item, evidence),
    ensures compact_poll_reload(evidence) matches Some(reload)
        && reload.rereads(PointerSlot::<T>::observation(evidence).slot)
            && PointerSlot::<T>::observation(evidence).consumed.unwrap().0.before == reload.after
            && reload.word.addr() != 0 && reload.word.addr() != crate::queues::queue_utils::LINK_ADDRESS,
{}

closed spec fn describe_publication<T: CompactPointer>(
    record: Publication<CompactReadParts<T>, *mut u8>, registry: InstanceId,
) -> ObservedItem<T, *mut u8> {
    ObservedItem {
        registry, ticket: record.ticket, cell: record.cell, message: record.message,
        item: crate::queues::chunk::compact_payload::physical::packed_item(record.payload),
    }
}

pub(in crate::queues) proof fn compact_registry_matches_core<T: CompactPointer>(
    core: &Core<T, PointerSlot<T>>,
)
    requires !core.without_bounded_protocol(), core.compact_bounded_protocol().matches_core(core),
    ensures PointerSlot::<T>::registry(core) == Some(core.compact_bounded_protocol().registry_id()),
{
    core.compact_bounded_protocol().registry_matches_key();
}

pub(in crate::queues) proof fn compact_peek_agrees_with_enqueue<T: CompactPointer>(
    tracked held: &HeldCompactFront<T>, tracked enqueue: &CompactEnqueueEvidence<T>, read: FrontRead<*mut u8>,
)
    requires
        held.observed(read),
        held.registry() == PointerSlot::<T>::enqueued(*enqueue).registry,
        read.ticket == PointerSlot::<T>::enqueued(*enqueue).ticket,
    ensures
        held.item() == PointerSlot::<T>::enqueued(*enqueue).item,
        read.point.loc() == PointerSlot::<T>::enqueued(*enqueue).cell,
        read.publication == Some(PointerSlot::<T>::enqueued(*enqueue).message),
{
    held.agree_with_publication(&enqueue.witness, read);
}

pub(in crate::queues::chunk) proof fn retain_compact_enqueue<T: CompactPointer>(
    core: &Core<T, PointerSlot<T>>, tracked witness: EnqueuedPublication<CompactReadParts<T>, *mut u8>,
) -> (tracked kept: CompactEnqueueEvidence<T>)
    requires Some(witness.registry()) == core.compact_bounded_protocol().shared_key().registry,
    ensures
        Some(witness.registry()) == PointerSlot::<T>::registry(core),
        PointerSlot::<T>::enqueued(kept) == (ObservedItem {
            registry: witness.registry(), ticket: witness.record().ticket, cell: witness.record().cell,
            message: witness.record().message, item: crate::queues::chunk::compact_payload::physical::packed_item(witness.record().payload),
        }),
{
    CompactEnqueueEvidence { witness }
}

/// The accepted offer a producer's evidence stands for: the item it pushed is the one the queue's
/// destructor drops at the evidence's ticket while the queue still holds it.
pub(in crate::queues::chunk) proof fn compact_offer<T: CompactPointer>(
    tracked evidence: CompactEnqueueEvidence<T>,
) -> (tracked offer: CompactOffer<T>)
    ensures
        offer.registry() == PointerSlot::<T>::enqueued(evidence).registry,
        offer.ticket() == PointerSlot::<T>::enqueued(evidence).ticket,
        offer.item() == PointerSlot::<T>::enqueued(evidence).item,
{
    CompactOffer::new(evidence.witness)
}

impl<T: CompactPointer> BoundedRead<T> for PointerSlot<T> {
    type Word = *mut u8;
    type Evidence = CompactPollEvidence<T>;
    type EnqueueEvidence = CompactEnqueueEvidence<T>;

    open spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& core.compact_bounded_protocol().matches_core(core)
        &&& reader.id() == core.compact_bounded_protocol().reader_id()
    }

    open spec fn reader_key(core: &Core<T, Self>) -> BoundedKey {
        core.compact_bounded_protocol().window_key()
    }

    closed spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<*mut u8> {
        poll_observation(evidence.events, evidence.sample)
    }

    closed spec fn registry(core: &Core<T, Self>) -> Option<InstanceId> {
        core.compact_bounded_protocol().shared_key().registry
    }

    closed spec fn enqueued(evidence: Self::EnqueueEvidence) -> ObservedItem<T, *mut u8> {
        let witness = evidence.witness;
        describe_publication(witness.record(), witness.registry())
    }

    closed spec fn claimed(evidence: Self::Evidence) -> Option<ObservedItem<T, *mut u8>> {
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

    open spec fn vacancy() -> *mut u8 { core::ptr::null_mut() }

    open spec fn held_ready(
        core: &Core<T, Self>, front: HeldCompactFront<T>, reader: PhysicalReader, view: ThreadView,
    ) -> bool {
        &&& front.at_core(core, reader)
        &&& front.repeats(&core.compact_bounded_protocol(), reader)
        &&& front.visible(view)
        &&& <Self as Sealed>::park_ready(core.compact_bounded_protocol(), front, reader, view)
    }

    open spec fn held_item(front: HeldCompactFront<T>) -> Option<T> { Some(front.item()) }

    closed spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool {
        let protocol = core.compact_bounded_protocol();
        let events = evidence.events;
        let front = events.front;
        &&& item.is_none() == events.consumed.is_none()
        &&& claims_publication(protocol.shared_key().registry, events, evidence.claim)
        &&& item.is_some() ==> {
            let hit = events.consumed.unwrap();
            &&& front.word.addr() != 0 &&& front.word.addr() != crate::queues::queue_utils::LINK_ADDRESS
            &&& item.unwrap() == crate::queues::chunk::compact_payload::physical::packed_item(hit.publication)
            &&& hit.reload.rereads(front) &&& hit.clear.before == hit.reload.after
            &&& crate::queues::chunk::compact_payload::physical::records(protocol.slot_values(),
                front.index, hit.publication, front.point, front.publication.unwrap())
        }
    }
}

} // verus!

#[verus_verify]
impl<T: CompactPointer> BoundedConsume<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn poll_bounded(
        core: &Core<T, Self>,
        _role: Tracked<&RoleRight>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _held: Tracked<Option<ReceiverFront<Self>>>,
        _credit: Tracked<Option<OpenInvariantCredit>>,
    ) -> ConsumeOutcome<T, Self> {
        let _protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(core);
            let tracked role = _role.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked held = _held.get();
            let tracked credit = _credit.get();
            let ghost before = view@;
            let ghost prior = reader@.unclaimed();
            let ghost binding = core.binding_for_slots(protocol.slot_values());
            let tracked cursor;
            let ghost sample;
        }
        proof! {
            if let Some(front) = &held {
                front.project_core(core, *reader);
            }
        }
        // SAFETY: The consumer owns the published head of the stationary allocation.
        let (slot, head) = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(&*reader), Tracked(&mut *view)
                    => (Tracked(cursor), Ghost(sample))
            }
            core.bounded_front_slot::<CompactReadParts<T>, (), *mut u8>()
        };
        proof! {
            if let Some(front) = &held {
                front.visible_later(before, view@);
            }
        }
        proof_decl! { let ghost events; let tracked receipt; }
        // SAFETY: This is the exact bounded front selected by the same exclusive consumer.
        let item = unsafe {
            proof_with! {
                Tracked(protocol), Tracked(role), Tracked(reader), Tracked(view), Tracked(cursor), Ghost(sample),
                    Tracked(held), Tracked(credit) => (Ghost(events), Tracked(receipt))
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
            let tracked evidence = CompactPollEvidence { sample, events, claim: receipt };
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
        let _protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(core);
            let tracked role = _role.get();
            let tracked lease = _lease.get();
            let tracked view = _view.get();
            let tracked credit = _credit.get();
            let tracked reissue_credit = _reissue_credit.get();
            let ghost flag = core.role_fields().consumer_flag();
            let ghost prior = lease;
            let ghost parking = lease.parking_id();
            compact_parking_id::<T>(*protocol);
            let tracked out = if lease.parking_receipt().is_some() && lease.parking_receipt().unwrap().mark().is_some() {
                let tracked (Ghost(head), mut reader, mut receipt) = lease.into_reissued(flag.id(), role.stamp());
                let tracked restored = ParkedCompactFront::resume_current(
                    core, protocol, credit, &reader, &mut receipt, role, *view);
                let tracked held = restored.reissue_in(shared, reissue_credit, &mut reader, core, view@);
                let tracked next = ReaderLease::bind(head, flag.id(), role.stamp(), parking, reader)
                    .with_held_idle(Some(receipt));
                compact_held_ready::<T>(core, held, next.physical(), view@);
                (next, Some(held))
            } else {
                (lease, None)
            };
        }
        verus_exec_expr! { Tracked(out) }
    }
}
