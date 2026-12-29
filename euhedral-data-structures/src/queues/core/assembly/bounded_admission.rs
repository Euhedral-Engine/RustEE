// verus: proven
//! Observes bounded SPSC credit and selects the original slot for an admitted offer.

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
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

#[cfg(verus_keep_ghost)]
mod receipt;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use receipt::{
    BoundedAdmission, bounded_offer_ready, bounded_writer_ready, same_bounded_activation,
};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Selects the physical rear only if current credit or a renewal admits an offer.
    ///
    /// # Safety
    ///
    /// The producer must own this Core's stationary bounded SPSC activation.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the shared slot rights and the observation history are erased"
    )]
    #[allow(
        clippy::question_mark,
        reason = "refusal returns the erased receipt alongside the native None"
    )]
    #[verus_spec(out =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(actors): Tracked<&mut BoundedActors<T, S>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen> -> checked: Ghost<BoundedAdmission>
        requires
            shared.is_bounded(),
            bounded_writer_ready(self, *old(actors), *role, old(view)@),
            shared.constant().window == old(actors).key@,
            shared.constant().writer == old(actors).writer.id(),
        ensures
            bounded_offer_ready(self, *final(actors), *role, final(view)@),
            same_bounded_activation(*old(actors), *final(actors)),
            checked@.matches(*old(actors), old(view)@, final(view)@),
            final(actors).writer@ == checked@.writer, final(actors).entry == checked@.entry,
            final(view)@.contains(old(view)@),
            out.is_some() == checked@.has_credit(),
            out matches Some((slot, next)) ==> {
                let index = old(actors).writer@.end % old(actors).key@.cells.len() as int;
                &&& 0 <= index < old(actors).binding@.slot_values().len()
                &&& *slot == old(actors).binding@.slot_values()[index]
                &&& represents(next, old(actors).writer@.tickets.positions().tail + 2)
                &&& old(actors).writer@.tickets.positions().tail + 2
                    <= final(actors).writer@.tickets.positions().epoch
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn prepare_bounded_offer<R: Objective, E: Objective, V>(
        &self,
    ) -> Option<(&S, i64)> {
        proof_decl! {
            let ghost before = view@;
            let ghost prior = *actors;
            let ghost loads;
            let ghost mut renewal = None;
        }
        let (tail, exhausted) = {
            proof_with! { Tracked(shared), Tracked(&actors.writer), Tracked(&mut *view), Tracked(&actors.entry) => Ghost(loads) }
            self.sp_sample_bounded_credit::<R, E, V>()
        };
        proof_decl! { let ghost sampled = view@; }
        if exhausted {
            proof_decl! { let ghost refreshed; }
            // SAFETY: This role owns the original bounded producer with exhausted credit.
            let epoch = unsafe {
                proof_with! {
                    Tracked(shared), Tracked(&mut actors.writer), Tracked(&mut actors.entry),
                    Tracked(role), Tracked(&mut *view), Tracked(None) => Ghost(refreshed)
                }
                self.refresh_bounded_offer::<R, E, V>(tail)
            };
            proof! { renewal = Some((refreshed.0, refreshed.1, epoch)); }
            if epoch.is_none() {
                proof_decl! {
                    ThreadView::contains_trans(view@, sampled, before);
                    let ghost checked = BoundedAdmission {
                        wire_tail: tail, tail: loads.0, epoch: loads.1, before, between: loads.2,
                        sampled, after: view@, renewal, writer: actors.writer@, entry: actors.entry,
                    };
                }
                return {
                    proof_with! { |= Ghost(checked) }
                    None
                };
            }
        }
        proof! {
            if !exhausted {
                ThreadView::contains_trans(view@, before, actors.writer@.seen);
            }
        }
        let _shift = verus_exec_expr! { self.ring_config().slot_exponent() };
        proof_decl! {
            let ghost after = view@;
            ThreadView::contains_trans(after, sampled, before);
            let ghost checked = BoundedAdmission {
                wire_tail: tail, tail: loads.0, epoch: loads.1, before, between: loads.2,
                sampled, after, renewal, writer: actors.writer@, entry: actors.entry,
            };
            assert(checked.matches(prior, before, after));
            assert(checked.has_credit());
            assert(2 * prior.writer@.end == prior.writer@.tickets.positions().tail);
            self.index_at_ticket(tail, prior.writer@.end, _shift@);
        }
        // SAFETY: This role keeps the original stationary allocation alive for the returned loan.
        let slot = unsafe {
            proof_with! { Ghost(actors.binding@), Tracked(role), Tracked(&mut *view) }
            self.bounded_tail_slot(tail)
        };
        proof_decl! { let ghost logical = prior.writer@.tickets.positions().tail; }
        let next = {
            proof_with! { Ghost(logical) }
            crate::queues::queue_utils::sp_next_ticket(tail)
        };
        proof! {
            assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
            assert(represents(next, logical + 2));
            let index = prior.writer@.end % prior.key@.cells.len() as int;
            assert(self.slot_index(tail) == index);
            assert(0 <= index < prior.binding@.slot_values().len());
            assert(*slot == prior.binding@.slot_values()[index]);
            assert(logical + 2 <= actors.writer@.tickets.positions().epoch);
            ThreadView::contains_trans(view@, after, before);
        }
        proof_with! { |= Ghost(checked) }
        Some((slot, next))
    }
}
