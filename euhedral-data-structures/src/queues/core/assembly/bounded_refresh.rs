// verus: proven
//! Bounded offer renewal and refusal from a physical head Acquire.

use super::{Core, SlotStorage};
use crate::queues::queue_utils::sp_credit_epoch;
use euhedral_weak_memory::thread_view::Objective;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{CreditRenewal, EntryCache, HeadRight, ProducerPositions};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalReader, live::PhysicalWriter,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::covers_head_message;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{refreshed_credit_is_safe, represents};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{load_acquire, store_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Renews exhausted credit using the current writer and its original cache.
    ///
    /// # Safety
    ///
    /// The producer owns this bounded Core and has exhausted credit at `tail`.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the physical slot permissions and renewal receipt are erased"
    )]
    #[verus_spec(epoch =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(role): Tracked<&RoleRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(reader_hint): Tracked<Option<&PhysicalReader>>
            -> renewal: Ghost<(HeadRight, CreditRenewal)>
        requires
            shared.is_bounded(),
            shared.constant().window.matches_core(self),
            role.matches(&self.role_fields().producer_flag()), old(view)@.contains(role.required_view()),
            old(writer).id() == shared.constant().writer,
            old(writer)@.tickets.valid(), old(writer)@.tickets.visible(old(writer)@.seen),
            !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2,
            old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
            old(writer)@.tickets.positions().epoch
                == old(writer)@.floor.position + 2 * shared.constant().window.capacity,
            old(writer)@.tickets.positions().window == 2 * shared.constant().window.capacity,
            old(writer)@.tickets.epoch_word().loc() == self.epoch_counter().loc(),
            old(view)@.contains(old(writer)@.seen),
            old(cache).current_for(old(writer)@.tickets), old(cache).origin() == old(writer)@.floor,
            represents(tail, old(writer)@.tickets.positions().tail),
            reader_hint matches Some(reader) ==> reader.id() == shared.constant().reader
                && old(view)@.contains(reader@.seen),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@.end == old(writer)@.end, !final(writer)@.reserved,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.pending_refresh.is_none(),
            final(writer)@.tickets.valid(), final(writer)@.tickets.owns_tail(), final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(cache).current_for(final(writer)@.tickets),
            final(cache).origin() == final(writer)@.floor,
            final(cache).owner() == old(cache).owner(), final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(), final(cache).floor() == old(cache).floor(),
            final(view)@.contains(old(view)@), final(view)@.contains(final(writer)@.seen),
            final(view)@.contains(renewal@.1.floor.seen),
            renewal@.0.valid(), renewal@.0.word().loc() == self.head_counter().loc(),
            covers_head_message(renewal@.0, renewal@.1.floor),
            renewal@.1.read.order == Ordering::Acquire,
            renewal@.1.read.timestamp == renewal@.1.floor.stamp,
            load_acquire(renewal@.0.word(), old(view)@, renewal@.1.floor.seen, renewal@.1.sampled,
                renewal@.1.read.timestamp, renewal@.1.read.message_view),
            reader_hint matches Some(reader) ==> renewal@.1.read.timestamp == renewal@.0.tip()
                && renewal@.1.floor.position == 2 * reader@.published,
            epoch.is_some() <==> old(writer)@.floor.position < renewal@.1.floor.position,
            if epoch.is_some() {
                let write = renewal@.1.epoch_write.unwrap();
                &&& renewal@.1.epoch_write.is_some() &&& write.order == Ordering::Relaxed
                &&& old(writer)@.tickets.positions().epoch_stamp < write.timestamp
                &&& final(writer)@.floor == renewal@.1.floor
                &&& final(writer)@.seen == final(view)@
                &&& final(writer)@.tickets.positions() == (ProducerPositions {
                    epoch: final(writer)@.floor.position + 2 * shared.constant().window.capacity,
                    epoch_stamp: write.timestamp, ..old(writer)@.tickets.positions()
                })
                &&& final(writer)@.tickets.positions().tail < final(writer)@.tickets.positions().epoch
                &&& final(writer)@.tickets.epoch_word().loc() == self.epoch_counter().loc()
                &&& store_relaxed(old(writer)@.tickets.epoch_word(), final(writer)@.tickets.epoch_word(),
                    renewal@.1.floor.seen, final(view)@, epoch.unwrap(), write.timestamp, write.message_view)
            } else {
                &&& renewal@.1.epoch_write.is_none() &&& renewal@.1.floor.position == old(writer)@.floor.position
                &&& final(writer)@ == old(writer)@ &&& *final(cache) == *old(cache)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn refresh_bounded_offer<R: Objective, E: Objective, V>(
        &self,
        tail: i64,
    ) -> Option<i64> {
        let window = self.bounded_offer_window();
        proof_decl! {
            let ghost observed;
            let ghost before = writer@;
            let ghost start = view@;
        }
        let head = {
            proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(&mut *view), Tracked(reader_hint) => Ghost(observed) }
            self.head_word().acquire_bounded_credit_head::<R, E, V>()
        };
        proof! {
            assert(window == 2 * shared.constant().window.capacity);
            ThreadView::contains_trans(view@, start, before.seen);
            ThreadView::contains_refl(view@);
            refreshed_credit_is_safe(head, tail, window, observed.1.position, before.tickets.positions().tail,
                observed.0.positions()[observed.0.tip()]);
        }
        let granted = sp_credit_epoch(head, tail, window);
        if let Some(value) = granted {
            proof_decl! {
                assert(observed.1.position > before.floor.position);
                assert(writer@.pending_refresh == Some(observed.1));
                assert(represents(value, observed.1.position + window));
                let ghost write;
            }
            // SAFETY: The matching role owns the epoch. The real head Acquire grants this credit.
            unsafe {
                proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(cache), Tracked(&mut *view) => Ghost(write) }
                self.epoch_word().install_bounded_credit::<R, E, V>(value);
            }
            proof_decl! {
                assert(view@.contains(observed.1.seen));
                ThreadView::contains_refl(view@);
                ThreadView::contains_trans(view@, observed.1.seen, start);
                assert(before.tickets.positions().tail < writer@.tickets.positions().epoch);
                let ghost receipt = (observed.0, CreditRenewal {
                    sampled: head, floor: observed.1, read: observed.2, epoch_write: Some(write),
                });
            }
            return {
                proof_with! { |= Ghost(receipt) }
                Some(value)
            };
        }
        proof_decl! {
            assert(observed.1.position == before.floor.position);
            assert(writer@ == before);
            before.tickets.tail_word().get_timestamp_monotonic(view@, start);
            before.tickets.epoch_word().get_timestamp_monotonic(view@, start);
            before.tickets.tail_word().get_timestamp_monotonic(start, before.seen);
            before.tickets.epoch_word().get_timestamp_monotonic(start, before.seen);
            assert(before.tickets.visible(view@));
            let ghost receipt = (observed.0, CreditRenewal {
                sampled: head, floor: observed.1, read: observed.2, epoch_write: None,
            });
        }
        proof_with! { |= Ghost(receipt) }
        None
    }
}
