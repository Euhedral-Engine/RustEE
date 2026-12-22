// verus: proven
//! Bounded slots borrow the original allocation through Core.

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::raw_owner::borrow_raw;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ProducerPositions;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
use euhedral_weak_memory::thread_view::Objective;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_thread_view_axioms, group_view_history};
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// The actual cursor and slot read hold an immutable loan of the original allocation.
    ///
    /// # Safety
    /// The caller owns the consumer cursor and can see the chunk's initialization. The bounded
    /// allocation must remain stationary for the entire shared slot loan.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers exercise the same native cursor and slot access"
    )]
    #[verus_spec(slot =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(view): Tracked<&ViewSeen>
        requires
            self.retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == self.ring_layout().slots(),
            self.initial_allocation_view() matches Some(initial) && view@.contains(initial),
            role.matches(&self.role_fields().consumer_flag()),
            view@.contains(role.required_view()),
        ensures
            0 <= self.slot_index(position) < binding.slot_values().len(),
            *slot == binding.slot_values()[self.slot_index(position)],
    )]
    pub(in crate::queues) unsafe fn bounded_head_slot(&self, position: i64) -> &S {
        proof_decl! {
            let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right) = initial.head_loan(
                self.head_chunk_id(), self.tail_chunk_loc(), binding.pointer(), binding.slot_values());
        }
        let pointer = unsafe {
            proof_with! { Tracked(pointer_right) }
            padded_get(&self.consumer).read_chunk()
        };
        // SAFETY: The original Core allocation is borrowed for the entire returned lifetime.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(view)) } };
        unsafe { self.slot_at(chunk, position) }
    }

    /// The producer's actual Relaxed cursor read selects the original bounded allocation.
    /// # Safety
    /// The caller owns the producer cursor and can see the chunk's initialization. The bounded
    /// allocation must remain stationary for the entire shared slot loan.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers exercise the same native cursor and slot access"
    )]
    #[verus_spec(slot =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == self.ring_layout().slots(),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            role.matches(&self.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
        ensures
            final(view)@.contains(old(view)@),
            0 <= self.slot_index(position) < binding.slot_values().len(),
            *slot == binding.slot_values()[self.slot_index(position)],
    )]
    pub(in crate::queues) unsafe fn bounded_tail_slot(&self, position: i64) -> &S {
        proof_decl! {
            let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right, Ghost(stamp)) = initial.tail_loan(
                self.head_chunk_id(), self.tail_chunk_loc(), binding.pointer(), binding.slot_values());
            let ghost observed;
        }
        let pointer = {
            proof_with! { Tracked(pointer_right), Tracked(view) => Ghost(observed) }
            padded_get(&self.producer).read_chunk()
        };
        proof! {
            assert(pointer_right.hist().contains_timestamp(observed.timestamp));
            assert(observed.timestamp == stamp);
        }
        // SAFETY: The original Core allocation is borrowed for the entire returned lifetime.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(&*view)) } };
        unsafe { self.slot_at(chunk, position) }
    }

    /// Commits the tail after the corresponding slot Release.
    ///
    /// # Safety
    ///
    /// The caller must own this bounded queue's producer role. `value` must
    /// advance its tail by one ticket for a slot already published under its
    /// current credit.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the bounded protocol supplies erased slot rights and records the real tail Release"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(role): Tracked<&RoleRight> -> receipt: Ghost<StoreData>
        requires
            shared.constant().window.matches_core(self),
            old(writer).id() == shared.constant().writer, !old(writer)@.reserved,
            role.matches(&self.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(old(writer)@.seen),
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2 + 1,
            old(writer)@.tickets.positions().tail + 2 <= old(writer)@.tickets.positions().epoch,
            represents(value, old(writer)@.tickets.positions().tail + 2),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@.end == old(writer)@.end, !final(writer)@.reserved,
            final(writer)@.floor == old(writer)@.floor,
            final(writer)@.pending_refresh.is_none(),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.seen == final(view)@,
            final(view)@.contains(old(view)@),
            final(writer)@.tickets.tail_word().loc() == self.tail_counter().loc(),
            old(writer)@.tickets.tail_word().loc() == self.tail_counter().loc(),
            final(writer)@.tickets.valid(),
            final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.positions() == (ProducerPositions {
                tail: old(writer)@.tickets.positions().tail + 2,
                tail_stamp: receipt@.timestamp,
                ..old(writer)@.tickets.positions()
            }),
            final(writer)@.tickets.epoch_word() == old(writer)@.tickets.epoch_word(),
            old(writer)@.tickets.positions().tail_stamp < receipt@.timestamp,
            receipt@.order == std::sync::atomic::Ordering::Release,
            store_release(old(writer)@.tickets.tail_word(), final(writer)@.tickets.tail_word(),
                old(view)@, final(view)@, value, receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn commit_bounded_tail<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost receipt; }
        // SAFETY: This is the bounded queue's tail and the corresponding slot is published.
        unsafe {
            proof_with! { Tracked(shared), Tracked(writer), Tracked(view) => Ghost(receipt) }
            padded_get(&self.tail).sp_publish_bounded_tail::<R, E, V>(value);
        }
        proof_with! { |= Ghost(receipt) }
        ()
    }
}
