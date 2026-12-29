// verus: proven
//! Teardown of a bounded compact queue: the original allocation, carrying the exact terminal state of its slots.

use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::Chunk;
use crate::queues::core::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::parked_front::{ParkedCompactFront, canonical::parking_namespace};
#[cfg(verus_keep_ghost)]
use super::physical::CompactOffer;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::teardown::FreeRoles;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Recovers the original allocation of a quiescent bounded queue and installs the exact terminal state of
    /// its slots, so that the chunk's destructor scans exactly the tickets from the reader's first to the
    /// writer's end, once each.
    ///
    /// # Safety
    /// The caller is the exclusive destructor. `producer` and `consumer` are the two role flags of this queue
    /// taken apart, both free when last written, and `view` includes both their last writes (the view the
    /// destructor holds after every handle's release). A claimed front belongs to this queue's parking slot.
    #[allow(
        dead_code,
        reason = "the checked bounded destructor dispatch is composed separately"
    )]
    #[verus_spec(owned =>
        with Tracked(producer): Tracked<FreeRoles>, Tracked(consumer): Tracked<FreeRoles>,
            Tracked(view): Tracked<ViewSeen>, Tracked(offer): Tracked<Option<&CompactOffer<T>>>
        requires
            !old(self).without_bounded_protocol(),
            old(self).compact_bounded_protocol().matches_core(old(self)),
            !producer.locked(), !consumer.locked(),
            producer.holds_writer_role(), consumer.holds_reader_role(), consumer.reader_front_unparked(),
            !consumer.reader_unparked() ==> {
                &&& consumer.flag() == old(self).role_fields().consumer_flag().id()
                &&& consumer.parking() == Some(old(self).compact_bounded_protocol().parking_identity())
            },
            producer.visible_in(view@), consumer.visible_in(view@),
            producer.writer_id() == old(self).compact_bounded_protocol().writer_id(),
            consumer.reader_id() == old(self).compact_bounded_protocol().reader_id(),
            old(self).initial_allocation_view() matches Some(initial) && view@.contains(initial),
            offer matches Some(o) ==> {
                &&& o.registry() == old(self).compact_bounded_protocol().registry_id()
                &&& consumer.first() <= o.ticket() < producer.writer_end()
            },
        ensures
            owned.terminal_ready(), final(self).allocation_retired(),
            owned.slot_values() == old(self).compact_bounded_protocol().slot_values(),
            forall |t: int| #[trigger] owned.terminal_items().contains_key(t)
                <==> consumer.first() <= t < producer.writer_end(),
            offer matches Some(o) ==> {
                &&& owned.terminal_items().contains_key(o.ticket())
                &&& owned.terminal_items()[o.ticket()] == o.item()
            },
        opens_invariants [old(self).compact_bounded_protocol().namespace(), parking_namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn teardown_bounded(&mut self) -> Box<Chunk<T, PointerSlot<T>>> {
        proof_decl! {
            let ghost protocol_values = self.compact_bounded_protocol().slot_values();
            let ghost binding = self.binding_for_slots(protocol_values);
            let tracked mut view = view;
        }
        let _borrowed = self.borrow_compact_bounded_protocol();
        proof_decl! {
            let tracked credit = create_open_invariant_credit();
            let tracked (reader, receipt) = consumer.into_reader_and_receipt(view);
            let tracked writer = producer.into_writer(view);
            let tracked held = if receipt.is_some() {
                let tracked mut parked = receipt.tracked_unwrap();
                let tracked protocol = _borrowed.get();
                let tracked front = ParkedCompactFront::retire_current(self, protocol, credit, &reader, &mut parked, view);
                let tracked (held, received) = protocol.retain_for_scan(reader, front, view);
                ThreadView::contains_trans(received@, view@, writer@.seen);
                ThreadView::contains_trans(received@, view@, self.initial_allocation_view().unwrap());
                ThreadView::contains_refl(received@);
                view = received;
                Some(held)
            } else {
                None
            };
        }
        let _protocol = self.take_bounded_protocol();
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked quiescent = protocol.quiesce(writer, Some(reader), None, held);
        }
        // SAFETY: The exclusive destructor owns the original allocation and no loan is live.
        let mut owned = unsafe {
            proof_with! { Ghost(binding), Tracked(&mut view) }
            self.reclaim_bounded_first()
        };
        owned.slot_count_fits();
        proof_decl! {
            if offer.is_some() { quiescent.offered_is_item(offer.tracked_unwrap()); }
            quiescent.covered_from_views(view@);
            quiescent.items_cover_window();
            let tracked terminal = quiescent.into_terminal(view@);
        }
        verus_exec_expr! { owned.install_terminal(Tracked(terminal), Tracked(view)) };
        owned
    }
}
