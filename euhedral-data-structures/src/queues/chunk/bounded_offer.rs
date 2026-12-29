// verus: proven
//! Publishes the admitted rear item, or hands the original item back.

use super::bounded_consume::BoundedRead;
#[cfg(verus_keep_ghost)]
use super::bounded_consume::{retain_compact_enqueue, retain_tagged_enqueue};
use super::boxed_storage::bounded_offer_types::{
    BoundedAdmission, BoundedOfferActors, CompactCommit, CompactRecord, TaggedCommit, TaggedRecord,
    TaggedVacancy,
};
use super::{CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::BoundedActors;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::bounded_admission::{
    bounded_writer_ready, same_bounded_activation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ProducerPositions;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::store_release;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, reason = "the receipt fields are read only by verifier clients")]
pub(in crate::queues) ghost struct BoundedWrite<R> {
    pub publication: R,
    pub before_publish: ThreadView,
    pub tail: StoreData,
    pub before_tail: ThreadView,
    pub next: i64,
}

type OfferOutcome<T, S> = (Result<(), T>, Tracked<BoundedOfferActors<T, S>>, Tracked<RoleRight>,
    Ghost<(BoundedAdmission, Option<BoundedWrite<<S as BoundedPublication<T>>::Publication>>)>,
    Tracked<Option<<S as BoundedRead<T>>::EnqueueEvidence>>);

pub(in crate::queues) open spec fn bounded_offer_finished<T, S: BoundedPublication<T>>(
    core: &Core<T, S>, prior: BoundedActors<T, S>, after: BoundedActors<T, S>, item: T,
    result: Result<(), T>, credit: BoundedAdmission, written: Option<BoundedWrite<S::Publication>>,
    enqueue: Option<S::EnqueueEvidence>, before: ThreadView, seen: ThreadView,
) -> bool {
    &&& core.active_bounded_writer(after)
    &&& same_bounded_activation(prior, after)
    &&& after.entry == credit.entry
    &&& seen.contains(before)
    &&& credit.matches(prior, before, seen)
    &&& credit.has_credit() == written.is_some()
    &&& enqueue.is_some() == written.is_some()
    &&& if let Some(receipt) = written {
        let index = prior.writer@.end % prior.key@.cells.len() as int;
        let released = S::publication_store(receipt.publication);
        let registered = S::enqueued(enqueue.unwrap());
        &&& Some(registered.registry) == S::registry(core)
        &&& registered.ticket == prior.writer@.end
        &&& registered.cell == prior.key@.cells[index]
        &&& registered.message == (FrontMessage {
            word: S::publication_word(receipt.publication),
            stamp: released.timestamp, message: released.message_view,
        })
        &&& registered.item == item
        &&& result == Ok(())
        &&& 0 <= index < prior.key@.cells.len()
        &&& after.writer@.floor == credit.writer.floor
        &&& after.writer@.end == prior.writer@.end + 1
        &&& after.writer@.seen == seen
        &&& after.writer@.initial == prior.writer@.initial
        &&& after.writer@.park_token == prior.writer@.park_token
        &&& after.writer@.tickets.epoch_word() == credit.writer.tickets.epoch_word()
        &&& after.writer@.tickets.positions() == (ProducerPositions {
            tail: credit.writer.tickets.positions().tail + 2,
            tail_stamp: receipt.tail.timestamp,
            ..credit.writer.tickets.positions()
        })
        &&& receipt.before_publish.contains(credit.after) &&& receipt.before_publish.contains(before)
        &&& S::publication_appends(prior.binding@.slot_values(), index, prior.key@.cells[index],
            item, receipt.before_publish, receipt.before_tail, receipt.publication)
        &&& released.order == Ordering::Release &&& receipt.tail.order == Ordering::Release
        &&& prior.writer@.tickets.positions().tail_stamp < receipt.tail.timestamp
        &&& receipt.tail.message_view.contains(released.message_view)
        &&& store_release(prior.writer@.tickets.tail_word(), after.writer@.tickets.tail_word(),
            receipt.before_tail, seen, receipt.next, receipt.tail.timestamp, receipt.tail.message_view)
    } else {
        &&& result == Err(item)
        &&& after.writer@ == prior.writer@
        &&& after.entry == prior.entry
    }
}

/// Relates the native slot representation to its checked publication receipt.
pub(in crate::queues) trait BoundedPublication<T>: BoundedRead<T> {
    type Publication;

    spec fn publication_appends(
        slots: Seq<Self>, index: int, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool;

    spec fn publication_store(receipt: Self::Publication) -> StoreData;

    spec fn publication_word(receipt: Self::Publication) -> Self::Word;
}

/// Publishes from the original bounded producer activation.
pub(in crate::queues) trait BoundedOffer<T>: BoundedPublication<T> {
    /// # Safety
    /// The producer owns the matching stationary bounded SPSC activation.
    unsafe fn install_bounded(
        core: &Core<T, Self>, value: T,
        Tracked(actors): Tracked<BoundedOfferActors<T, Self>>, Tracked(role): Tracked<RoleRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: OfferOutcome<T, Self>)
        requires bounded_writer_ready(core, actors, role, old(view)@),
        ensures bounded_offer_finished(core, actors, out.1@, value, out.0, out.3@.0, out.3@.1,
            out.4@, old(view)@, final(view)@),
            out.2@ == role, final(view)@.contains(old(view)@),
        opens_invariants any;
}

impl<T> BoundedPublication<T> for TaggedSlot<T> {
    type Publication = TaggedCommit<T>;

    open spec fn publication_appends(
        slots: Seq<Self>, index: int, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool {
        &&& 0 <= index < slots.len()
        &&& slots[index].bounded_word() == cell
        &&& receipt.appends(&slots[index], item, start, seen)
    }

    open spec fn publication_store(receipt: Self::Publication) -> StoreData {
        receipt.release
    }

    open spec fn publication_word(receipt: Self::Publication) -> u8 { receipt.message.word }
}

impl<T: CompactPointer> BoundedPublication<T> for PointerSlot<T> {
    type Publication = CompactCommit<T>;

    open spec fn publication_appends(
        slots: Seq<Self>, index: int, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool {
        &&& 0 <= index < slots.len()
        &&& slots[index].bounded_word() == cell
        &&& receipt.appends(slots, index as usize, item, start, seen)
    }

    open spec fn publication_store(receipt: Self::Publication) -> StoreData {
        receipt.history().release
    }

    open spec fn publication_word(receipt: Self::Publication) -> *mut u8 { receipt.raw() }
}

} // verus!

#[verus_verify]
impl<T> BoundedOffer<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn install_bounded(
        core: &Core<T, TaggedSlot<T>>,
        value: T,
        _actors: Tracked<BoundedOfferActors<T, TaggedSlot<T>>>,
        _role: Tracked<RoleRight>,
        _view: Tracked<&mut ViewSeen>,
    ) -> OfferOutcome<T, TaggedSlot<T>> {
        let _protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked mut actors = _actors.get();
            let tracked role = _role.get();
            let tracked view = _view.get();
            let ghost key = actors.key@;
            let ghost original = view@;
            super::empty_slots::tagged_bounded_slots_match(*protocol, actors.binding@.slot_values(), key,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            let tracked shared = protocol.borrow_slots(core);
            let ghost credit;
        }
        // SAFETY: This role owns the original stationary producer activation.
        let selection = unsafe {
            proof_with! { Tracked(shared), Tracked(&mut actors), Tracked(&role), Tracked(&mut *view) => Ghost(credit) }
            core.prepare_bounded_offer::<TaggedRecord<T>, TaggedVacancy<T>, u8>()
        };
        let Some((slot, next)) = selection else {
            return verus_exec_expr! { (Err(value), Tracked(actors), Tracked(role), Ghost((credit, None)), Tracked(None)) };
        };
        proof_decl! {
            let ghost before_publish = view@;
            let tracked returned;
            let ghost published;
            let tracked enqueued;
        }
        // SAFETY: Admission gave the original rear slot to this role.
        unsafe {
            proof_with! { Tracked(protocol), Tracked(&mut actors.writer), Tracked(&mut *view), Tracked(role) => (Tracked(returned), Ghost(published), Tracked(enqueued)) }
            slot.publish_bounded_payload(core, value);
        }
        proof_decl! { let ghost before_tail = view@; let ghost tail; }
        // SAFETY: This role owns the tail and has published the corresponding rear.
        unsafe {
            proof_with! { Tracked(shared), Tracked(&mut actors.writer), Tracked(&mut *view), Tracked(&returned) => Ghost(tail) }
            core.commit_bounded_tail::<TaggedRecord<T>, TaggedVacancy<T>, u8>(next);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_tail, published.release.message_view);
            ThreadView::contains_trans(before_tail, before_publish, credit.after);
            ThreadView::contains_trans(view@, before_tail, credit.after);
            ThreadView::contains_trans(before_tail, before_publish, original);
            ThreadView::contains_trans(view@, before_tail, original);
            let tracked enqueue = retain_tagged_enqueue(core, enqueued);
            let ghost receipt = BoundedWrite { publication: published, before_publish, tail, before_tail, next };
        }
        verus_exec_expr! { (Ok(()), Tracked(actors), Tracked(returned), Ghost((credit, Some(receipt))), Tracked(Some(enqueue))) }
    }
}

#[verus_verify]
impl<T: CompactPointer> BoundedOffer<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn install_bounded(
        core: &Core<T, PointerSlot<T>>,
        value: T,
        _actors: Tracked<BoundedOfferActors<T, PointerSlot<T>>>,
        _role: Tracked<RoleRight>,
        _view: Tracked<&mut ViewSeen>,
    ) -> OfferOutcome<T, PointerSlot<T>> {
        let _protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked mut actors = _actors.get();
            let tracked role = _role.get();
            let tracked view = _view.get();
            let ghost key = actors.key@;
            let ghost original = view@;
            super::empty_slots::compact_bounded_slots_match(*protocol, actors.binding@.slot_values(), key,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            let tracked shared = protocol.borrow_slots(core);
            let ghost credit;
        }
        // SAFETY: This role owns the original stationary producer activation.
        let selection = unsafe {
            proof_with! { Tracked(shared), Tracked(&mut actors), Tracked(&role), Tracked(&mut *view) => Ghost(credit) }
            core.prepare_bounded_offer::<CompactRecord<T>, (), *mut u8>()
        };
        let Some((slot, next)) = selection else {
            return verus_exec_expr! { (Err(value), Tracked(actors), Tracked(role), Ghost((credit, None)), Tracked(None)) };
        };
        proof_decl! {
            let ghost before_publish = view@;
            let tracked returned;
            let ghost published;
            let tracked enqueued;
        }
        proof_decl! {
            let tracked BoundedActors {
                binding, key, initial_head, reader, writer, entry, words_seen, allocation_seen, slots_seen,
            } = actors;
            let tracked mut next_writer;
        }
        // SAFETY: Admission gave the original rear slot to this role.
        unsafe {
            proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut *view), Tracked(role) => (Tracked(returned), Tracked(next_writer), Ghost(published), Tracked(enqueued)) }
            slot.publish_bounded_payload(core, value);
        }
        proof_decl! { let ghost before_tail = view@; let ghost tail; }
        // SAFETY: This role owns the tail and has published the corresponding rear.
        unsafe {
            proof_with! { Tracked(shared), Tracked(&mut next_writer), Tracked(&mut *view), Tracked(&returned) => Ghost(tail) }
            core.commit_bounded_tail::<CompactRecord<T>, (), *mut u8>(next);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_tail, published.history().release.message_view);
            ThreadView::contains_trans(before_tail, before_publish, credit.after);
            ThreadView::contains_trans(view@, before_tail, credit.after);
            ThreadView::contains_trans(before_tail, before_publish, original);
            ThreadView::contains_trans(view@, before_tail, original);
            let tracked actors = BoundedActors {
                binding, key, initial_head, reader, writer: next_writer, entry, words_seen, allocation_seen, slots_seen,
            };
            published.item_matches_record();
            let tracked enqueue = retain_compact_enqueue(core, enqueued);
            let ghost receipt = BoundedWrite { publication: published, before_publish, tail, before_tail, next };
        }
        verus_exec_expr! { (Ok(()), Tracked(actors), Tracked(returned), Ghost((credit, Some(receipt))), Tracked(Some(enqueue))) }
    }
}
