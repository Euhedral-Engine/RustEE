// verus: proven
//! Bounded slots borrow the original allocation through Core.

#[cfg(verus_keep_ghost)]
use super::producer_slot::view_selects_tail_chunk;
use super::{Core, FirstChunkBinding, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::raw_owner::borrow_raw;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ProducerPositions;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalInvariant, PhysicalReader};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
use euhedral_weak_memory::thread_view::Objective;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;

verus! {
broadcast use {group_thread_view_axioms, group_view_history};

pub(in crate::queues) trait BoundedMpCoreLoanSpec<T, S: SlotStorage<T>>: Sized {
    spec fn loan_core(val: Self) -> Core<T, S>;
}

impl<T, S: SlotStorage<T>> BoundedMpCoreLoanSpec<T, S> for Core<T, S> {
    open spec fn loan_core(val: Self) -> Core<T, S> { val }
}

/// Stationary first-chunk slot borrows for bounded multi-producer cores.
pub(in crate::queues) trait BoundedMpCoreLoan<T, S: SlotStorage<T>>: BoundedMpCoreLoanSpec<T, S> {

    /// Borrows a slot from the stationary bounded head chunk without requiring an exclusive role flag.
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access to the head cursor and cover the chunk's
    /// initialization view.
    unsafe fn bounded_mp_head_slot(
        &self,
        position: i64,
        Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(view): Tracked<&ViewSeen>,
    ) -> (slot: &S)
        requires
            Self::loan_core(*self).retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == Self::loan_core(*self).ring_layout().slots(),
            Self::loan_core(*self).initial_allocation_view() matches Some(initial) && view@.contains(initial),
        ensures
            0 <= Self::loan_core(*self).slot_index(position) < binding.slot_values().len(),
            *slot == binding.slot_values()[Self::loan_core(*self).slot_index(position)],
        opens_invariants none
        no_unwind;

    /// Borrows a slot from the stationary bounded tail chunk for a multi-producer caller.
    ///
    /// # Safety
    /// The caller must cover the chunk's initialization view on this stationary bounded Core.
    unsafe fn bounded_mp_tail_slot(
        &self,
        position: i64,
        Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (slot: &S)
        requires
            Self::loan_core(*self).retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == Self::loan_core(*self).ring_layout().slots(),
            Self::loan_core(*self).initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(view)@.contains(old(view)@),
            0 <= Self::loan_core(*self).slot_index(position) < binding.slot_values().len(),
            *slot == binding.slot_values()[Self::loan_core(*self).slot_index(position)],
        opens_invariants none
        no_unwind;
}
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
        opens_invariants any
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

    /// Samples the advertised head and borrows the slot for that exact logical ticket.
    ///
    /// # Safety
    ///
    /// The caller must be the sole consumer of this bounded Core and must cover its
    /// initialization. The original chunk must remain the head chunk for the whole
    /// borrow, and the reference must expire before any later consumer operation.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the bounded reader carries erased per-slot and cursor permissions"
    )]
    #[verus_spec(result =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
            Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: (Tracked<HeadCursor>, Ghost<HeadSample>)
        requires
            shared.is_bounded(),
            shared.constant().window.matches_core(self),
            self.retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == self.ring_layout().slots(),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(reader@.seen),
            reader.id() == shared.constant().reader,
            !reader@.parked,
        ensures
            final(view)@.contains(old(view)@),
            shared.constant().index(reader@.published) < binding.slot_values().len(),
            *result.0 == binding.slot_values()[shared.constant().index(reader@.published) as int],
            result.1 == sample.1@.word, sample.0@.at(result.1),
            sample.0@.position().word == self.head_counter().loc(),
            sample.0@.position().published_stamp == sample.1@.read.timestamp,
            sample.0@.position().completed == 0, sample.0@.position().limit == 1, !sample.0@.position().pending,
            sample.0@.position().first == 2 * reader@.published,
            sample.1@.at(self.head_counter().loc(), reader@.published, old(view)@, final(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn bounded_front_slot<R: Objective, E: Objective, V>(
        &self,
    ) -> (&S, i64) {
        proof_decl! { let tracked cursor; let ghost head; }
        let position = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Tracked(cursor), Ghost(head)) }
            self.head_word().sc_sample_bounded_head::<R, E, V>()
        };
        self.ring_config().slots_are_power_of_two();
        proof! { self.index_matches_ticket(position, reader@.published); }
        // SAFETY: The caller holds the sole reader, and the loan uses the stationary head chunk.
        let slot = unsafe {
            proof_with! { Ghost(binding), Tracked(role), Tracked(&*view) }
            self.bounded_head_slot(position)
        };
        proof_with! { |= (Tracked(cursor), Ghost(head)) }
        (slot, position)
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
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn bounded_tail_slot(&self, position: i64) -> &S {
        proof_decl! {
            let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right, Ghost(stamp)) = initial.tail_loan(
                self.head_chunk_id(), self.tail_chunk_loc(), binding.pointer(), binding.slot_values());
            let ghost expected = binding.pointer();
            assert forall |read: nat| #[trigger] pointer_right.hist().contains_timestamp(read) implies
                pointer_right.hist().value(read) == expected by {
                assert(read == stamp);
            };
            assert(view_selects_tail_chunk(*pointer_right, view@, expected));
        }
        proof_decl! { let ghost _observed; }
        // SAFETY: This role protects the original stationary chunk for the returned loan.
        unsafe {
            proof_with! { Ghost(expected), Tracked(lease), Tracked(pointer_right), Tracked(view) => Ghost(_observed) }
            self.producer_tail_slot(position)
        }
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
            shared.is_bounded(),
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
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.floor == old(writer)@.floor,
            final(writer)@.pending_refresh.is_none(),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.seen == final(view)@,
            final(view)@.contains(old(view)@),
            final(writer)@.tickets.tail_word().loc() == self.tail_counter().loc(),
            old(writer)@.tickets.tail_word().loc() == self.tail_counter().loc(),
            final(writer)@.tickets.valid(),
            final(writer)@.tickets.owns_tail(),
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

#[verus_verify]
impl<T, S: SlotStorage<T>> BoundedMpCoreLoan<T, S> for Core<T, S> {
    #[inline(always)]
    unsafe fn bounded_mp_head_slot(
        &self,
        position: i64,
        _binding: Ghost<FirstChunkBinding<T, S>>,
        _view: Tracked<&ViewSeen>,
    ) -> &S {
        proof_decl! {
            let ghost binding = _binding@;
            let tracked view = _view.get();
            let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right) = initial.head_loan(
                self.head_chunk_id(), self.tail_chunk_loc(), binding.pointer(), binding.slot_values());
        }
        let pointer = unsafe {
            proof_with! { Tracked(pointer_right) }
            padded_get(&self.consumer).read_chunk()
        };
        // SAFETY: The original bounded Core allocation stays live for the returned loan.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(view)) } };
        unsafe { self.slot_at(chunk, position) }
    }

    #[inline(always)]
    unsafe fn bounded_mp_tail_slot(
        &self,
        position: i64,
        _binding: Ghost<FirstChunkBinding<T, S>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> &S {
        proof_decl! {
            let ghost binding = _binding@;
            let tracked view = _view.get();
            let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right, Ghost(stamp)) = initial.tail_loan(
                self.head_chunk_id(), self.tail_chunk_loc(), binding.pointer(), binding.slot_values());
            let ghost expected = binding.pointer();
            assert forall |read: nat| #[trigger] pointer_right.hist().contains_timestamp(read) implies
                pointer_right.hist().value(read) == expected by {
                assert(read == stamp);
            };
            assert(view_selects_tail_chunk(*pointer_right, view@, expected));
        }
        proof_decl! { let ghost _observed; }
        // SAFETY: The bounded queue never replaces its first chunk while live.
        unsafe {
            proof_with! { Ghost(expected), Tracked(lease), Tracked(pointer_right), Tracked(view) => Ghost(_observed) }
            self.producer_tail_slot(position)
        }
    }
}
