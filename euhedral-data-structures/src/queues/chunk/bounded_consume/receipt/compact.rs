// verus: proven
//! Bounded compact poll using its original slot and consumer cursor.

use super::super::{BoundedConsume, Core, PhysicalReader, RoleRight, ViewSeen};
use super::{BoundedRead, ConsumeOutcome};
use crate::queues::chunk::boxed_storage::CompactReadParts;
use crate::queues::chunk::{CompactPointer, PointerSlot};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{BoundedPollRead, bounded_poll_completed, claims_publication};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadSample;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::{CompactReload, PollReceipt};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};

verus! {

broadcast use group_thread_view_axioms;

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct CompactPollEvidence<T> {
    #[allow(dead_code, reason = "the receipt carries the exact erased poll outcome")]
    ghost returned: Option<T>,
    #[cfg(verus_keep_ghost)]
    ghost sample: HeadSample,
    #[cfg(verus_keep_ghost)]
    ghost events: PollReceipt<CompactReadParts<T>, *mut u8, CompactReload>,
    #[cfg(verus_keep_ghost)]
    tracked claim: Option<ClaimedPublication<CompactReadParts<T>, *mut u8>>,
}

impl<T> CompactPollEvidence<T> {
    pub(in crate::queues) closed spec fn reload(self) -> Option<CompactReload> {
        if self.events.consumed.is_some() { Some(self.events.consumed.unwrap().reload) } else { None }
    }
}

impl<T: CompactPointer> CompactPollEvidence<T> {
    pub(in crate::queues) proof fn reload_matches(&self, core: &Core<T, PointerSlot<T>>, item: Option<T>)
        requires item.is_some(), PointerSlot::<T>::result_matches(core, item, *self),
        ensures self.reload() matches Some(reload) && reload.rereads(PointerSlot::<T>::observation(*self).slot),
    {}
}

impl<T: CompactPointer> BoundedRead<T> for PointerSlot<T> {
    type Word = *mut u8;
    type Evidence = CompactPollEvidence<T>;

    open spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& core.compact_bounded_protocol().matches_core(core)
        &&& reader.id() == core.compact_bounded_protocol().reader_id()
    }

    open spec fn reader_key(core: &Core<T, Self>) -> BoundedKey {
        core.compact_bounded_protocol().window_key()
    }

    closed spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<*mut u8> {
        evidence.events.observation(evidence.sample)
    }

    open spec fn vacancy() -> *mut u8 { core::ptr::null_mut() }

    closed spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool {
        let protocol = core.compact_bounded_protocol();
        let events = evidence.events;
        let front = events.front;
        &&& evidence.returned == item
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
    ) -> ConsumeOutcome<T, Self> {
        let _protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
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
            core.bounded_front_slot::<CompactReadParts<T>, (), *mut u8>()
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
            let tracked evidence = CompactPollEvidence { returned: item, sample, events, claim: receipt };
            assert(Self::result_matches(core, item, evidence));
            assert(bounded_poll_completed(core, prior, reader@, item, evidence, before, view@));
        }
        verus_exec_expr! { (item, Tracked(evidence)) }
    }
}
