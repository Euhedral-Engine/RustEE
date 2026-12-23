// verus: proven
//! Teardown of a bounded compact queue: the original allocation, carrying the exact terminal state of its slots.

use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::Chunk;
use crate::queues::core::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::physical::{CompactBoundedState, CompactOffer};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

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
    /// The caller is the exclusive destructor. The writer is the idle producer right and the reader is the unparked
    /// unclaimed one (or its parking receipt), both withdrawn from the free role flags; `view` is the view the
    /// destructor holds after every handle's release.
    #[allow(
        dead_code,
        reason = "the checked bounded destructor dispatch is composed separately"
    )]
    #[verus_spec(owned =>
        with Tracked(writer): Tracked<PhysicalWriter>, Tracked(reader): Tracked<Option<PhysicalReader>>,
            Tracked(receipt): Tracked<Option<ParkedReceipt>>, Tracked(view): Tracked<ViewSeen>,
            Tracked(offer): Tracked<&CompactOffer<T>>
        requires
            !old(self).without_bounded_protocol(),
            old(self).compact_bounded_protocol().matches_core(old(self)),
            writer.id() == old(self).compact_bounded_protocol().writer_id(), !writer@.reserved,
            reader matches Some(r) ==> r.id() == old(self).compact_bounded_protocol().reader_id() && !r@.claimed() && !r@.parked,
            receipt matches Some(c) ==> {
                &&& reader.is_none()
                &&& c.id() == old(self).compact_bounded_protocol().reader_parking_id()
                &&& c.mark() matches Some(m) && m.reader == old(self).compact_bounded_protocol().reader_id() && !m.progress.claimed()
            },
            receipt.is_none() ==> reader.is_some(),
            old(self).initial_allocation_view() matches Some(initial) && view@.contains(initial),
            view@.contains(writer@.seen),
            offer.registry() == old(self).compact_bounded_protocol().registry_id(),
            (match receipt {
                Some(c) => c.mark().unwrap().progress.ticket,
                None => reader.unwrap()@.ticket,
            }) <= offer.ticket() < writer@.end,
            view@.contains(match receipt {
                Some(c) => c.mark().unwrap().progress.seen,
                None => reader.unwrap()@.seen,
            }),
        ensures
            owned.terminal_ready(),
            owned.slot_values() == old(self).compact_bounded_protocol().slot_values(),
            forall |t: int| #[trigger] owned.terminal_items().contains_key(t) <==> (match receipt {
                Some(c) => c.mark().unwrap().progress.ticket,
                None => reader.unwrap()@.ticket,
            }) <= t < writer@.end,
            owned.terminal_items().contains_key(offer.ticket()),
            owned.terminal_items()[offer.ticket()] == offer.item(),
        opens_invariants [old(self).compact_bounded_protocol().namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn teardown_bounded(&mut self) -> Box<Chunk<T, PointerSlot<T>>> {
        proof_decl! {
            let ghost protocol_values = self.compact_bounded_protocol().slot_values();
            let ghost binding = self.binding_for_slots(protocol_values);
            let tracked mut view = view;
        }
        let _protocol = self.take_bounded_protocol();
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked quiescent = protocol.quiesce(writer, reader, receipt);
        }
        // SAFETY: The exclusive destructor owns the original allocation and no loan is live.
        let mut owned = unsafe {
            proof_with! { Ghost(binding), Tracked(&mut view) }
            self.reclaim_bounded_first()
        };
        owned.slot_count_fits();
        proof_decl! {
            quiescent.offered_is_item(offer);
            quiescent.covered_from_views(view@);
            quiescent.items_cover_window();
            let tracked terminal = quiescent.into_terminal(view@);
        }
        verus_exec_expr! { owned.install_terminal(Tracked(terminal), Tracked(view)) };
        owned
    }
}
