// verus: proven
//! Claims the advertised compact front and lends the exact word to the receiver.

use super::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{CompactPublication, HeldCompactFront};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::front_selection::{compact_retains_front, compact_selection_facts};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::front_loan::withdraw_current;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::BoundedFrontRead;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Claims a published item or leaves the reader at the original vacancy.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer of this stationary compact bounded allocation.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "the compact receiver supplies the enrolled reader"
    )]
    #[verus_spec(slot =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>
            -> out: (Tracked<Option<HeldCompactFront<T>>>, Ghost<BoundedFrontRead<*mut u8>>)
        requires
            !self.without_bounded_protocol(), self.compact_bounded_protocol().matches_core(self),
            old(reader).id() == self.compact_bounded_protocol().reader_id(),
            old(reader)@.at_published_head(), !old(reader)@.republished, !old(reader)@.front_parked, !old(reader)@.parked,
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(reader).id() == old(reader).id(), final(view)@.contains(old(view)@),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == old(reader)@.seen, !final(reader)@.parked,
            !final(reader)@.taken, final(reader)@.republished == old(reader)@.republished,
            final(reader)@.front_parked == old(reader)@.front_parked,
            out.1@.at(self.compact_bounded_protocol().window_key(), old(reader)@.ticket,
                core::ptr::null_mut::<u8>(), old(reader)@.seen, old(view)@, final(view)@),
            slot.is_some() == out.0@.is_some(),
            slot.is_some() == out.1@.slot.publication.is_some(),
            slot.is_none() ==> final(reader)@ == old(reader)@,
            slot matches Some(slot) ==> {
                &&& final(reader)@.ticket == old(reader)@.ticket + 1
                &&& final(reader)@.loaned()
                &&& out.0@.unwrap().matches(slot, *final(reader))
                &&& out.0@.unwrap().visible(final(view)@)
                &&& out.0@.unwrap().at_core(self, *final(reader))
                &&& out.0@.unwrap().observed(out.1@.slot)
                &&& out.0@.unwrap().repeats(&self.compact_bounded_protocol(), *final(reader))
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn claim_compact_front(&self) -> Option<&PointerSlot<T>> {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost index = shared.constant().index(reader@.ticket);
            let ghost start = view@;
            let ghost head;
            let tracked observation;
            compact_selection_facts(shared, protocol.slot_values());
        }
        // SAFETY: The original chunk is stationary while this consumer holds its cursor.
        let (slot, _) = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(&mut *reader), Tracked(&mut *view),
                Tracked(None), Ghost(None) => (_, Ghost(head), Tracked(observation))
            }
            self.select_bounded_front()
        };
        proof_decl! {
            let tracked (owned, Ghost(acquire), claim) = observation;
            ThreadView::contains_trans(view@, acquire.before, start);
            assert(view@ == acquire.after);
            let ghost seen = view@;
            let tracked front = if slot.is_some() {
                let tracked packed = owned.tracked_unwrap();
                let tracked claim = claim.tracked_unwrap();
                let ghost selected = slot.unwrap();
                selected.bounded_word_is_tag();
                let tracked published = CompactPublication::unpack_recorded(
                    protocol.slot_values(), index, packed, acquire.point, acquire.publication.unwrap());
                let tracked readable = published.access(selected, acquire.point, *view);
                ThreadView::contains_refl(acquire.after);
                assert(seen.contains(acquire.after));
                let tracked word = withdraw_current(shared, credit, reader);
                assert(word.cell().0 == acquire.point);
                assert(word.message() == acquire.publication.unwrap());
                let tracked captured = HeldCompactFront::pack(
                    word, readable, claim, selected, *reader, seen, acquire, protocol);
                captured.bind_read(acquire);
                captured.bind_core(self, *reader, selected);
                Some(captured)
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(front), Ghost(BoundedFrontRead { head, slot: acquire })) }
        slot
    }
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Selects the held front again through the same adapter, which must name the same slot.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer of this stationary compact bounded allocation.
    #[inline(always)]
    #[verus_spec(slot =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(held): Tracked<&HeldCompactFront<T>>
            -> out: Ghost<BoundedFrontRead<*mut u8>>
        requires
            !self.without_bounded_protocol(), self.compact_bounded_protocol().matches_core(self),
            old(reader).id() == self.compact_bounded_protocol().reader_id(), !old(reader)@.parked,
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            held.at_core(self, *old(reader)), held.visible(old(view)@),
            held.repeats(&self.compact_bounded_protocol(), *old(reader)),
        ensures
            final(reader).id() == old(reader).id(), final(reader)@ == old(reader)@,
            final(view)@.contains(old(view)@),
            slot.is_some(),
            held.observed(out@.slot),
            out@.at(self.compact_bounded_protocol().window_key(), old(reader)@.published,
                core::ptr::null_mut::<u8>(), old(reader)@.seen, old(view)@, final(view)@),
            slot matches Some(slot) ==> {
                &&& held.matches(slot, *final(reader))
                &&& held.visible(final(view)@)
            },
            held.at_core(self, *final(reader)), held.repeats(&self.compact_bounded_protocol(), *final(reader)),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn repeat_compact_front(&self) -> Option<&PointerSlot<T>> {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost head;
            let ghost start = view@;
            let ghost prior = *reader;
            let ghost prior_view = view@;
            let tracked observation;
            compact_selection_facts(shared, protocol.slot_values());
            held.project_core(self, *reader);
            held.repeat_ready(protocol, *reader, view@);
            let tracked point = held.borrow_front_point();
        }
        // SAFETY: The original chunk is stationary while this consumer holds its cursor.
        let (slot, _) = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(&mut *reader), Tracked(&mut *view),
                Tracked(Some(point)), Ghost(Some(held.read())) => (_, Ghost(head), Tracked(observation))
            }
            self.select_bounded_front()
        };
        proof_decl! {
            let tracked (_, Ghost(acquire), _) = observation;
            ThreadView::contains_trans(view@, acquire.before, start);
            if slot.is_some() {
                let selected = slot.unwrap();
                assert(*selected == protocol.slot_values()[shared.constant().index(reader@.published) as int]);
                held.matches_same_progress(selected, prior, *reader);
            }
            if slot.is_some() {
                held.visible_later(prior_view, view@);
                held.same_progress(slot.unwrap(), protocol, prior, *reader);
                held.observes_repeat(slot.unwrap(), protocol, *reader, acquire);
            }
            held.at_core_same_progress(self, prior, *reader);
            held.same_progress(&protocol.slot_values()[
                (prior@.published % protocol.window_key().cells.len() as int) as int], protocol, prior, *reader);
        }
        proof_with! { |= Ghost(BoundedFrontRead { head, slot: acquire }) }
        slot
    }
}

#[verus_verify]
impl<T: CompactPointer> PointerSlot<T> {
    /// Borrows the item and leaves its exact word with the receiver.
    ///
    /// # Safety
    ///
    /// The sole consumer must keep this slot's word live and immutable for the borrow.
    /// Its handoff must include all previous clears and its acquire must see the publication.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        reason = "the tracked loan lives through the returned reference"
    )]
    #[verus_spec(item =>
        with Tracked(held): Tracked<&'a HeldCompactFront<T>>,
            Tracked(reader): Tracked<&PhysicalReader>, Tracked(view): Tracked<&'a ViewSeen>
        requires held.matches(self, *reader), held.visible(view@),
        ensures *item == held.item(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn peek_retained<'a>(&'a self) -> &'a T {
        proof_decl! { let tracked (point, readable) = held.borrow(self, reader, view@); }
        // SAFETY: The retained reader keeps the ordered handoff and
        // publication. Its lease prevents a clear while the borrow is live.
        unsafe {
            proof_with! { Tracked(readable), Tracked(point), Tracked(view) }
            self.peek_payload()
        }
    }
}
