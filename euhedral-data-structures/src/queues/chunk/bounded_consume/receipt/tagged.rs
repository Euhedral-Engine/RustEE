// verus: proven
//! Bounded tagged poll using its original slot and consumer cursor.

use super::super::{BoundedConsume, Core, PhysicalReader, RoleRight, ViewSeen};
use super::{BoundedRead, ConsumeOutcome};
use crate::queues::chunk::TaggedSlot;
use crate::queues::chunk::boxed_storage::{TaggedReadParts, TaggedVacancy};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{BoundedPollRead, bounded_poll_completed, claims_publication};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadSample;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::PollReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};

verus! {

broadcast use group_thread_view_axioms;

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct TaggedPollEvidence<T> {
    #[allow(dead_code, reason = "the receipt carries the exact erased poll outcome")]
    ghost returned: Option<T>,
    #[cfg(verus_keep_ghost)]
    ghost sample: HeadSample,
    #[cfg(verus_keep_ghost)]
    ghost events: PollReceipt<TaggedReadParts<T>, u8, ()>,
    #[cfg(verus_keep_ghost)]
    tracked claim: Option<ClaimedPublication<TaggedReadParts<T>, u8>>,
}

impl<T> TaggedPollEvidence<T> {
    pub(in crate::queues) proof fn observes_full(&self, core: &Core<T, TaggedSlot<T>>, item: Option<T>)
        requires item.is_some(), TaggedSlot::<T>::result_matches(core, item, *self),
        ensures TaggedSlot::<T>::observation(*self).slot.word == FULL,
    {}
}

impl<T> BoundedRead<T> for TaggedSlot<T> {
    type Word = u8;
    type Evidence = TaggedPollEvidence<T>;

    open spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& core.tagged_bounded_protocol().matches_core(core)
        &&& reader.id() == core.tagged_bounded_protocol().reader_id()
    }

    open spec fn reader_key(core: &Core<T, Self>) -> BoundedKey {
        core.tagged_bounded_protocol().window_key()
    }

    closed spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<u8> {
        evidence.events.observation(evidence.sample)
    }

    open spec fn vacancy() -> u8 { EMPTY }

    closed spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool {
        let protocol = core.tagged_bounded_protocol();
        let events = evidence.events;
        let front = events.front;
        &&& evidence.returned == item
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
    ) -> ConsumeOutcome<T, Self> {
        let _protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(core);
            let tracked role = _role.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let ghost before = view@;
            let ghost prior = reader@;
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
            let tracked evidence = TaggedPollEvidence { returned: item, sample, events, claim: receipt };
            assert(Self::result_matches(core, item, evidence));
            assert(bounded_poll_completed(core, prior, reader@, item, evidence, before, view@));
        }
        verus_exec_expr! { (item, Tracked(evidence)) }
    }
}
