// verus: proven
//! The original bounded producer's first slot and credit observation.

use super::{Core, SlotStorage};
use euhedral_weak_memory::thread_view::Objective;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::activation::BoundedActors;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::exact_ticket_distance;
use euhedral_weak_memory::atomic_weak::LoadData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::load_relaxed;
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, reason = "the credit receipt fields are read only by verifier clients")]
pub(in crate::queues) ghost struct FirstOfferCredit {
    pub tail: LoadData,
    pub epoch: LoadData,
    pub before: ThreadView,
    pub between: ThreadView,
    pub after: ThreadView,
}

impl FirstOfferCredit {
    pub(in crate::queues) open spec fn sampled<T, S: SlotStorage<T>>(
        self, core: &Core<T, S>, actors: &BoundedActors<T, S>, prior: ThreadView, seen: ThreadView,
    ) -> bool {
        let tickets = actors.writer@.tickets;
        &&& self.before == prior &&& seen.contains(self.after)
        &&& self.tail.order == Ordering::Relaxed &&& self.epoch.order == Ordering::Relaxed
        &&& tickets.tail_word().loc() == core.tail_counter().loc()
        &&& tickets.epoch_word().loc() == core.epoch_counter().loc()
        &&& self.tail.timestamp == tickets.positions().tail_stamp
        &&& self.epoch.timestamp == tickets.positions().epoch_stamp
        &&& load_relaxed(tickets.tail_word(), self.before, self.between, 0,
            self.tail.timestamp, self.tail.message_view)
        &&& load_relaxed(tickets.epoch_word(), self.between, self.after,
            tickets.epoch_word().hist().value(self.epoch.timestamp), self.epoch.timestamp,
            self.epoch.message_view)
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Checks the initial credit before accessing the original physical slot.
    ///
    /// # Safety
    /// The caller holds the producer role for this Core. The original bounded allocation
    /// remains stationary during the slot borrow.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the typed slot representation is carried by the erased invariant"
    )]
    #[verus_spec(out =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(actors): Tracked<&BoundedActors<T, S>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen> -> sampled: Ghost<FirstOfferCredit>
        requires
            self.starts_with_bounded_actors(actors.key@.capacity as u64, *actors),
            shared.constant().window == actors.key@,
            shared.constant().writer == actors.writer.id(),
            role.matches(&self.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(actors.words_seen@),
            old(view)@.contains(actors.allocation_seen@),
            old(view)@.contains(actors.slots_seen@),
        ensures
            sampled@.sampled(self, actors, old(view)@, final(view)@),
            0 < actors.key@.cells.len(),
            *out.0 == actors.binding@.slot_values()[0],
            out.1 == 2,
            actors.entry.current_for(actors.writer@.tickets),
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn begin_first_bounded_offer<R: Objective, E: Objective, V>(
        &self,
    ) -> (&S, i64) {
        proof_decl! { let ghost before = view@; let ghost reads; }
        let (tail, _exhausted) = {
            proof_with! { Tracked(shared), Tracked(&actors.writer), Tracked(&mut *view), Tracked(&actors.entry) => Ghost(reads) }
            self.sp_sample_bounded_credit::<R, E, V>()
        };
        proof_decl! {
            exact_ticket_distance(tail, 0, 0, 0);
            assert(tail == 0);
            assert(!_exhausted);
            let ghost after = view@;
        }
        let slot = unsafe {
            proof_with! { Ghost(actors.binding@), Tracked(role), Tracked(&mut *view) }
            self.bounded_tail_slot(tail)
        };
        proof! {
            assert(0 < self.ring_layout().slots());
            assert(actors.key@.matches_core(self));
            lemma_small_mod(0, self.ring_layout().slots() as nat);
            assert(self.slot_index(tail) == 0);
        }
        let next = {
            proof_with! { Ghost(0) }
            crate::queues::queue_utils::sp_next_ticket(tail)
        };
        proof_decl! {
            assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
            assert(vstd::wrapping::i64_specs::wrapping_add(0, 2) == 2) by (compute);
            assert(next == 2);
            ThreadView::contains_trans(view@, after, before);
            let ghost credit = FirstOfferCredit { tail: reads.0, epoch: reads.1, before, between: reads.2, after };
        }
        proof_with! { |= Ghost(credit) }
        (slot, next)
    }
}
