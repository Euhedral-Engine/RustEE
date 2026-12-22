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
use crate::queues::sp_access::verus::{CreditRenewal, EntryCache, HeadRight, ProducerPositions};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalInvariant, live::WriterProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::covers_head_message;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{LoadData, load_acquire, load_relaxed, store_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::queues) open spec fn bounded_offer_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, actors: BoundedActors<T, S>, role: RoleRight, seen: ThreadView,
) -> bool {
    &&& core.active_bounded_writer(actors)
    &&& role.matches(&core.role_fields().producer_flag())
    &&& seen.contains(role.required_view())
    &&& seen.contains(actors.writer@.seen)
    &&& seen.contains(actors.allocation_seen@)
    &&& seen.contains(actors.slots_seen@)
}

pub(in crate::queues) open spec fn same_bounded_activation<T, S: SlotStorage<T>>(
    prior: BoundedActors<T, S>, after: BoundedActors<T, S>,
) -> bool {
    &&& after.binding == prior.binding &&& after.key == prior.key
    &&& after.initial_head == prior.initial_head &&& after.reader == prior.reader
    &&& after.allocation_seen == prior.allocation_seen
    &&& after.slots_seen == prior.slots_seen &&& after.words_seen == prior.words_seen
    &&& after.writer.id() == prior.writer.id()
    &&& after.entry.owner() == prior.entry.owner() &&& after.entry.marker() == prior.entry.marker()
    &&& after.entry.floor() == prior.entry.floor() &&& after.entry.start() == prior.entry.start()
}

#[allow(dead_code, reason = "the offer admission receipt is erased")]
pub(in crate::queues) ghost struct BoundedAdmission {
    pub wire_tail: i64,
    pub tail: LoadData,
    pub epoch: LoadData,
    pub before: ThreadView,
    pub between: ThreadView,
    pub sampled: ThreadView,
    pub after: ThreadView,
    pub renewal: Option<(HeadRight, CreditRenewal, Option<i64>)>,
    pub writer: WriterProgress,
    pub entry: EntryCache,
}

impl BoundedAdmission {
    pub(in crate::queues) open spec fn admits(self) -> bool {
        self.writer.tickets.positions().tail < self.writer.tickets.positions().epoch
    }

    pub(in crate::queues) open spec fn matches<T, S: SlotStorage<T>>(
        self, prior: BoundedActors<T, S>, before: ThreadView, seen: ThreadView,
    ) -> bool {
        let tickets = prior.writer@.tickets;
        let positions = tickets.positions();
        &&& self.before == before &&& seen.contains(self.after)
        &&& self.tail.order == Ordering::Relaxed &&& self.epoch.order == Ordering::Relaxed
        &&& self.tail.timestamp == positions.tail_stamp &&& self.epoch.timestamp == positions.epoch_stamp
        &&& represents(self.wire_tail, positions.tail)
        &&& load_relaxed(tickets.tail_word(), before, self.between, self.wire_tail,
            self.tail.timestamp, self.tail.message_view)
        &&& load_relaxed(tickets.epoch_word(), self.between, self.sampled,
            tickets.epoch_word().hist().value(self.epoch.timestamp), self.epoch.timestamp, self.epoch.message_view)
        &&& self.renewal.is_some() == (positions.tail == positions.epoch)
        &&& self.writer.end == prior.writer@.end
        &&& !self.writer.reserved &&& self.writer.pending_refresh.is_none()
        &&& self.writer.tickets.valid() &&& self.writer.tickets.visible(self.after)
        &&& self.writer.tickets.tail_word() == tickets.tail_word()
        &&& self.writer.tickets.epoch_word().loc() == tickets.epoch_word().loc()
        &&& self.entry.current_for(self.writer.tickets) &&& self.entry.origin() == self.writer.floor
        &&& self.entry.start() == prior.entry.start() &&& self.entry.floor() == prior.entry.floor()
        &&& self.entry.owner() == prior.entry.owner() &&& self.entry.marker() == prior.entry.marker()
        &&& self.after.contains(self.writer.seen)
        &&& if let Some((head, refresh, epoch)) = self.renewal {
            &&& head.valid() &&& head.word().loc() == prior.key@.head
            &&& covers_head_message(head, refresh.floor)
            &&& refresh.read.order == Ordering::Acquire &&& refresh.read.timestamp == refresh.floor.stamp
            &&& load_acquire(head.word(), self.sampled, refresh.floor.seen, refresh.sampled,
                refresh.read.timestamp, refresh.read.message_view)
            &&& self.after.contains(refresh.floor.seen)
            &&& epoch.is_some() == refresh.epoch_write.is_some()
            &&& if let Some(wire) = epoch {
                let write = refresh.epoch_write.unwrap();
                &&& self.admits() &&& self.writer.floor == refresh.floor &&& self.writer.seen == self.after
                &&& self.writer.tickets.positions() == (ProducerPositions {
                    epoch: refresh.floor.position + positions.window, epoch_stamp: write.timestamp, ..positions
                })
                &&& write.order == Ordering::Relaxed &&& positions.epoch_stamp < write.timestamp
                &&& store_relaxed(tickets.epoch_word(), self.writer.tickets.epoch_word(), refresh.floor.seen,
                    self.after, wire, write.timestamp, write.message_view)
            } else {
                &&& !self.admits() &&& refresh.floor.position == prior.writer@.floor.position
                &&& self.writer == prior.writer@ &&& self.entry == prior.entry
            }
        } else {
            &&& self.admits() &&& self.after == self.sampled
            &&& self.writer == prior.writer@ &&& self.entry == prior.entry
        }
    }
}

} // verus!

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
    #[verus_spec(out =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(actors): Tracked<&mut BoundedActors<T, S>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen> -> checked: Ghost<BoundedAdmission>
        requires
            bounded_offer_ready(self, *old(actors), *role, old(view)@),
            shared.constant().window == old(actors).key@,
            shared.constant().writer == old(actors).writer.id(),
        ensures
            bounded_offer_ready(self, *final(actors), *role, final(view)@),
            same_bounded_activation(*old(actors), *final(actors)),
            checked@.matches(*old(actors), old(view)@, final(view)@),
            final(actors).writer@ == checked@.writer, final(actors).entry == checked@.entry,
            final(view)@.contains(old(view)@),
            out.is_some() == checked@.admits(),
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
    pub(in crate::queues) unsafe fn admit_bounded_offer<R: Objective, E: Objective, V>(
        &self,
    ) -> Option<(&S, i64)> {
        proof_decl! {
            let ghost before = view@;
            let ghost prior = *actors;
            let ghost loads;
            let ghost renewal;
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
                    Tracked(role), Tracked(&mut *view) => Ghost(refreshed)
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
        } else {
            proof! {
                renewal = None;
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
            assert(checked.admits());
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
