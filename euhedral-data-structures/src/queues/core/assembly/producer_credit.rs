// verus: proven
//! The native tail and epoch sample used by a single offer.

use super::{Core, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant,
    live::{PhysicalWriter, writer_matches_key},
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{LoadData, load_relaxed};
use euhedral_weak_memory::thread_view::Objective;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[verus_spec(out =>
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<(LoadData, LoadData, ThreadView)>
        requires
            tickets.tail_word().loc() == self.tail_counter().loc(),
            tickets.epoch_word().loc() == self.epoch_counter().loc(),
            tickets.valid(), tickets.owns_tail(), tickets.visible(old(view)@),
        ensures
            represents(out.0, tickets.positions().tail),
            out.1 <==> tickets.positions().tail == tickets.positions().epoch,
            tickets.visible(final(view)@), final(view)@.contains(old(view)@),
            observed@.0.order == Ordering::Relaxed, observed@.1.order == Ordering::Relaxed,
            observed@.0.timestamp == tickets.positions().tail_stamp,
            observed@.1.timestamp == tickets.positions().epoch_stamp,
            load_relaxed(tickets.tail_word(), old(view)@, observed@.2, out.0,
                observed@.0.timestamp, observed@.0.message_view),
            load_relaxed(tickets.epoch_word(), observed@.2, final(view)@,
                tickets.epoch_word().hist().value(tickets.positions().epoch_stamp),
                observed@.1.timestamp, observed@.1.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(dead_code, reason = "used by Verus bounded credit proof clients")]
    pub(in crate::queues) fn sp_sample_offer_credit(&self) -> (i64, bool) {
        proof_decl! {
            let ghost before = view@;
            let ghost tail_read;
            let ghost epoch_read;
        }
        let tail = {
            proof_with! { Tracked(tickets), Tracked(view) => Ghost(tail_read) }
            self.tail_word().sp_load_tail()
        };
        proof_decl! { let ghost middle = view@; }
        let epoch = {
            proof_with! { Tracked(tickets), Tracked(view) => Ghost(epoch_read) }
            self.epoch_word().sp_load_epoch()
        };
        proof_decl! { let ghost positions = (tickets.positions().tail, tickets.positions().epoch); }
        let exhausted = {
            proof_with! { Ghost(positions) }
            crate::queues::queue_utils::sp_credit_exhausted(epoch, tail)
        };
        proof! { ThreadView::contains_trans(view@, middle, before); }
        proof_with! { |= Ghost((tail_read, epoch_read, middle)) }
        (tail, exhausted)
    }

    /// Samples the live bounded producer's original ticket words in native offer order.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the slot representation is carried by the erased bounded invariant"
    )]
    #[verus_spec(out =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>, Tracked(writer): Tracked<&PhysicalWriter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(entry): Tracked<&EntryCache>
            -> observed: Ghost<(LoadData, LoadData, ThreadView)>
        requires
            shared.is_bounded(),
            shared.constant().window.matches_core(self),
            writer.id() == shared.constant().writer,
            writer@.tickets.valid(),
            old(view)@.contains(writer@.seen),
            entry.current_for(writer@.tickets), entry.origin() == writer@.floor,
        ensures
            represents(out.0, writer@.tickets.positions().tail),
            out.1 <==> writer@.tickets.positions().tail == writer@.tickets.positions().epoch,
            writer@.tickets.valid(), writer@.tickets.visible(final(view)@),
            writer_matches_key(writer@, shared.constant().window),
            entry.current_for(writer@.tickets), entry.origin() == writer@.floor,
            final(view)@.contains(old(view)@),
            observed@.0.order == Ordering::Relaxed, observed@.1.order == Ordering::Relaxed,
            observed@.0.timestamp == writer@.tickets.positions().tail_stamp,
            observed@.1.timestamp == writer@.tickets.positions().epoch_stamp,
            load_relaxed(writer@.tickets.tail_word(), old(view)@, observed@.2, out.0,
                observed@.0.timestamp, observed@.0.message_view),
            load_relaxed(writer@.tickets.epoch_word(), observed@.2, final(view)@,
                writer@.tickets.epoch_word().hist().value(observed@.1.timestamp),
                observed@.1.timestamp, observed@.1.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sp_sample_bounded_credit<R: Objective, E: Objective, V>(
        &self,
    ) -> (i64, bool) {
        proof_decl! {
            let ghost before = view@;
            let ghost tail_read;
            let ghost epoch_read;
        }
        let tail = {
            proof_with! { Tracked(shared), Tracked(writer), Tracked(view) => Ghost(tail_read) }
            self.tail_word().sp_load_bounded::<R, E, V, true>()
        };
        proof_decl! {
            let ghost middle = view@;
            ThreadView::contains_trans(middle, before, writer@.seen);
        }
        let epoch = {
            proof_with! { Tracked(shared), Tracked(writer), Tracked(view) => Ghost(epoch_read) }
            self.epoch_word().sp_load_bounded::<R, E, V, false>()
        };
        proof_decl! { let ghost positions = (writer@.tickets.positions().tail, writer@.tickets.positions().epoch); }
        let exhausted = {
            proof_with! { Ghost(positions) }
            crate::queues::queue_utils::sp_credit_exhausted(epoch, tail)
        };
        proof! { ThreadView::contains_trans(view@, middle, before); }
        proof_with! { |= Ghost((tail_read, epoch_read, middle)) }
        (tail, exhausted)
    }
}
