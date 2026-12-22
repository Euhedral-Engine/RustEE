// verus: proven
//! Claims the advertised compact front and lends the exact word to the receiver.

use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::boxed_storage::CompactReadParts;
use crate::queues::core::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{CompactPublication, HeldCompactFront};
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
            old(reader)@.at_published_head(), !old(reader)@.parked,
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(reader).id() == old(reader).id(), final(view)@.contains(old(view)@),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == old(reader)@.seen, !final(reader)@.parked,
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
        }
        // SAFETY: The original chunk is stationary while this consumer holds its cursor.
        let (slot, _) = unsafe {
            proof_with! { Ghost(binding), Tracked(shared), Tracked(role), Tracked(&*reader), Tracked(&mut *view) => (_, Ghost(head)) }
            self.bounded_front_slot::<CompactReadParts<T>, (), *mut u8>()
        };
        proof_decl! {
            slot.bounded_word_is_tag();
            ThreadView::contains_trans(view@, start, reader@.seen);
            let ghost before_claim = view@;
            let tracked owned;
            let tracked claim;
            let ghost acquire;
        }
        let raw = {
            proof_with! { Tracked(shared), Tracked(&mut *reader), Tracked(&mut *view) => (Tracked(owned), Ghost(acquire), Tracked(claim)) }
            slot.ptr.claim_bounded::<CompactReadParts<T>, ()>()
        };
        proof_decl! {
            ThreadView::contains_trans(view@, before_claim, start);
            let tracked front;
        }
        let slot = if raw.addr() == 0 {
            proof! { front = None; }
            None
        } else {
            proof_decl! {
                let tracked packed = owned.tracked_unwrap();
                let tracked claim = claim.tracked_unwrap();
                let tracked published = CompactPublication::unpack_recorded(
                    protocol.slot_values(), index, packed, acquire.point, acquire.publication.unwrap());
                let tracked readable = published.access(slot, acquire.point, *view);
                let tracked word = withdraw_current(shared, credit, reader);
                assert(word.cell().0 == acquire.point);
                // Reconstruct the exact first receipt from the same history.
                assert(word.message() == acquire.publication.unwrap());
                let tracked captured = HeldCompactFront::pack(word, readable, claim, slot, *reader, view@);
                captured.bind_read(acquire);
                captured.bind_core(self, *reader, slot, acquire);
                front = Some(captured);
            }
            Some(slot)
        };
        proof_with! { |= (Tracked(front), Ghost(BoundedFrontRead { head, slot: acquire })) }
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
        proof_with! { Tracked(readable), Tracked(point), Tracked(view) }
        self.peek_payload()
    }
}
