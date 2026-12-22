// verus: proven
//! Typed installation of the first bounded producer item and its tail commit.

use super::boxed_storage::first_offer_types::{
    CompactCommit, CompactRecord, FirstOfferActors, TaggedCommit, TaggedRecord, TaggedVacancy,
};
use super::{CompactPointer, PointerSlot, SlotStorage, TaggedSlot};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::BoundedActors;
use crate::queues::core::assembly::first_offer::FirstOfferCredit;
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ProducerPositions;
use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::store_release;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, reason = "the receipt fields are read only by verifier clients")]
pub(in crate::queues) ghost struct FirstBoundedWrite<R> {
    pub publication: R,
    pub tail: StoreData,
    pub before_tail: ThreadView,
    pub credit: FirstOfferCredit,
}

type FirstOfferOutcome<T, S> =
    (Tracked<FirstOfferActors<T, S>>, Tracked<RoleRight>, Ghost<FirstBoundedWrite<<S as BoundedPublication<T>>::Publication>>);

pub(in crate::queues) open spec fn first_offer_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, actors: BoundedActors<T, S>, role: RoleRight, seen: ThreadView,
) -> bool {
    &&& core.starts_with_bounded_actors(actors.key@.capacity as u64, actors)
    &&& role.matches(&core.role_fields().producer_flag())
    &&& seen.contains(role.required_view())
    &&& seen.contains(actors.words_seen@)
    &&& seen.contains(actors.allocation_seen@)
    &&& seen.contains(actors.slots_seen@)
}

pub(in crate::queues) open spec fn first_offer_committed<T, S: BoundedPublication<T>>(
    core: &Core<T, S>, prior: BoundedActors<T, S>, after: BoundedActors<T, S>, value: T,
    receipt: FirstBoundedWrite<S::Publication>, before: ThreadView, seen: ThreadView,
) -> bool {
    &&& after.binding == prior.binding &&& after.key == prior.key
    &&& after.initial_head == prior.initial_head &&& after.reader == prior.reader
    &&& after.entry == prior.entry &&& after.allocation_seen == prior.allocation_seen
    &&& after.slots_seen == prior.slots_seen &&& after.words_seen == prior.words_seen
    &&& after.writer.id() == prior.writer.id()
    &&& after.writer@.floor == prior.writer@.floor
    &&& after.writer@.end == 1 &&& !after.writer@.reserved
    &&& after.writer@.seen == seen
    &&& after.writer@.tickets.valid() &&& after.writer@.tickets.visible(seen)
    &&& after.writer@.tickets.epoch_word() == prior.writer@.tickets.epoch_word()
    &&& after.entry.current_for(after.writer@.tickets)
    &&& after.entry.entered(after.initial_head)
    &&& before.contains(after.entry.origin().seen)
    &&& receipt.credit.sampled(core, &prior, before, receipt.before_tail)
    &&& after.writer@.tickets.positions() == (ProducerPositions {
        tail: 2, tail_stamp: receipt.tail.timestamp, ..prior.writer@.tickets.positions()
    })
    &&& S::publication_appends(prior.binding@.slot_values(), prior.key@.cells[0], value,
        receipt.credit.after, receipt.before_tail, receipt.publication)
    &&& S::publication_store(receipt.publication).order == Ordering::Release
    &&& receipt.tail.order == Ordering::Release
    &&& prior.writer@.tickets.positions().tail_stamp < receipt.tail.timestamp
    &&& receipt.tail.message_view.contains(S::publication_store(receipt.publication).message_view)
    &&& store_release(prior.writer@.tickets.tail_word(), after.writer@.tickets.tail_word(),
        receipt.before_tail, seen, 2, receipt.tail.timestamp, receipt.tail.message_view)
}

/// Relates the native slot representation to its checked publication receipt.
pub(in crate::queues) trait BoundedPublication<T>: SlotStorage<T> {
    type Publication;

    spec fn publication_appends(
        slots: Seq<Self>, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool;

    spec fn publication_store(receipt: Self::Publication) -> StoreData;
}

/// Publishes from the original bounded producer activation.
pub(in crate::queues) trait BoundedOffer<T>: BoundedPublication<T> {
    /// # Safety
    /// The producer owns the original activation and has yet to publish.
    unsafe fn install_first(
        core: &Core<T, Self>, value: T,
        Tracked(actors): Tracked<FirstOfferActors<T, Self>>, Tracked(role): Tracked<RoleRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: FirstOfferOutcome<T, Self>)
        requires first_offer_ready(core, actors, role, old(view)@),
        ensures
            first_offer_committed(core, actors, out.0@, value, out.2@, old(view)@, final(view)@),
            out.1@ == role, final(view)@.contains(old(view)@),
        opens_invariants any;
}

impl<T> BoundedPublication<T> for TaggedSlot<T> {
    type Publication = TaggedCommit<T>;

    open spec fn publication_appends(
        slots: Seq<Self>, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool {
        &&& 0 < slots.len()
        &&& slots[0].bounded_word() == cell
        &&& receipt.appends(&slots[0], item, start, seen)
    }

    open spec fn publication_store(receipt: Self::Publication) -> StoreData {
        receipt.release
    }
}

impl<T: CompactPointer> BoundedPublication<T> for PointerSlot<T> {
    type Publication = CompactCommit<T>;

    open spec fn publication_appends(
        slots: Seq<Self>, cell: CellId, item: T, start: ThreadView, seen: ThreadView,
        receipt: Self::Publication,
    ) -> bool {
        &&& 0 < slots.len()
        &&& slots[0].bounded_word() == cell
        &&& receipt.appends(slots, 0, item, start, seen)
    }

    open spec fn publication_store(receipt: Self::Publication) -> StoreData {
        receipt.history().release
    }
}

} // verus!

#[verus_verify]
impl<T> BoundedOffer<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn install_first(
        core: &Core<T, TaggedSlot<T>>,
        value: T,
        _actors: Tracked<FirstOfferActors<T, TaggedSlot<T>>>,
        _role: Tracked<RoleRight>,
        _view: Tracked<&mut ViewSeen>,
    ) -> FirstOfferOutcome<T, TaggedSlot<T>> {
        let _protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked mut actors = _actors.get();
            let tracked role = _role.get();
            let tracked view = _view.get();
            let ghost key = actors.key@;
            super::empty_slots::tagged_bounded_slots_match(*protocol, actors.binding@.slot_values(), key,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            let tracked shared = protocol.borrow_slots(core);
            let tracked returned;
            let ghost published;
            let ghost prior = view@;
            let ghost credit;
        }
        // SAFETY: The checked producer owns this original stationary allocation.
        let (slot, next) = unsafe {
            proof_with! { Tracked(shared), Tracked(&actors), Tracked(&role), Tracked(&mut *view) => Ghost(credit) }
            core.begin_first_bounded_offer::<TaggedRecord<T>, TaggedVacancy<T>, u8>()
        };
        proof_decl! {
            let ghost after_loan = view@;
            lemma_small_mod(0, key.cells.len());
            assert(0int % protocol.shared_key().window.cells.len() as int == 0);
            assert(key.cells[0] == slot.bounded_word());
        }
        // SAFETY: The producer owns the reserved rear in the original allocation.
        unsafe {
            proof_with! { Tracked(protocol), Tracked(&mut actors.writer), Tracked(&mut *view), Tracked(role) => (Tracked(returned), Ghost(published)) }
            slot.publish_bounded_payload(core, value);
        }
        proof_decl! { let ghost before_tail = view@; let ghost tail; }
        // SAFETY: The producer owns the tail and has published this slot under current credit.
        unsafe {
            proof_with! { Tracked(shared), Tracked(&mut actors.writer), Tracked(&mut *view), Tracked(&returned) => Ghost(tail) }
            core.commit_bounded_tail::<TaggedRecord<T>, TaggedVacancy<T>, u8>(next);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_tail, published.release.message_view);
            ThreadView::contains_trans(before_tail, after_loan, credit.after);
            ThreadView::contains_trans(before_tail, after_loan, prior);
            ThreadView::contains_trans(view@, before_tail, prior);
            let ghost receipt = FirstBoundedWrite {
                publication: published, tail, before_tail, credit,
            };
        }
        verus_exec_expr! { (Tracked(actors), Tracked(returned), Ghost(receipt)) }
    }
}

#[verus_verify]
impl<T: CompactPointer> BoundedOffer<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn install_first(
        core: &Core<T, PointerSlot<T>>,
        value: T,
        _actors: Tracked<FirstOfferActors<T, PointerSlot<T>>>,
        _role: Tracked<RoleRight>,
        _view: Tracked<&mut ViewSeen>,
    ) -> FirstOfferOutcome<T, PointerSlot<T>> {
        let _protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked actors = _actors.get();
            let tracked role = _role.get();
            let tracked view = _view.get();
            let ghost window = actors.key@;
            super::empty_slots::compact_bounded_slots_match(*protocol, actors.binding@.slot_values(), window,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            let tracked shared = protocol.borrow_slots(core);
            let tracked returned;
            let tracked mut next_writer;
            let ghost published;
            let ghost prior = view@;
            let ghost credit;
        }
        // SAFETY: The checked producer owns this original stationary allocation.
        let (slot, next) = unsafe {
            proof_with! { Tracked(shared), Tracked(&actors), Tracked(&role), Tracked(&mut *view) => Ghost(credit) }
            core.begin_first_bounded_offer::<CompactRecord<T>, (), *mut u8>()
        };
        proof_decl! {
            let tracked BoundedActors {
                binding, key, initial_head, reader, writer, entry, words_seen, allocation_seen, slots_seen,
            } = actors;
        }
        proof_decl! {
            let ghost after_loan = view@;
            lemma_small_mod(0, window.cells.len());
            assert(0int % protocol.window_key().cells.len() as int == 0);
            assert(window.cells[0] == slot.bounded_word());
        }
        // SAFETY: The producer owns the reserved rear in the original allocation.
        unsafe {
            proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut *view), Tracked(role) => (Tracked(returned), Tracked(next_writer), Ghost(published)) }
            slot.publish_bounded_payload(core, value);
        }
        proof_decl! {
            let ghost before_tail = view@;
            let ghost tail;
        }
        // SAFETY: The producer owns the tail and has published this slot under current credit.
        unsafe {
            proof_with! { Tracked(shared), Tracked(&mut next_writer), Tracked(&mut *view), Tracked(&returned) => Ghost(tail) }
            core.commit_bounded_tail::<CompactRecord<T>, (), *mut u8>(next);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_tail, published.history().release.message_view);
            ThreadView::contains_trans(before_tail, after_loan, credit.after);
            ThreadView::contains_trans(before_tail, after_loan, prior);
            ThreadView::contains_trans(view@, before_tail, prior);
            let tracked after = BoundedActors {
                binding, key, initial_head, reader, writer: next_writer, entry, words_seen, allocation_seen, slots_seen,
            };
            let ghost receipt = FirstBoundedWrite {
                publication: published, tail, before_tail, credit,
            };
        }
        verus_exec_expr! { (Tracked(after), Tracked(returned), Ghost(receipt)) }
    }
}
