// verus: proven
//! Reads the current bounded slot with the original single consumer's custody.

use super::boxed_storage::{CompactReadParts, TaggedReadParts, TaggedVacancy};
use super::{CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::LINK_ADDRESS;
use crate::queues::queue_utils::compact_slot_state;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadSample;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontRead;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;

pub(in crate::queues) ghost struct BoundedFrontRead<V> {
    pub head: HeadSample,
    pub slot: FrontRead<V>,
}
}

#[verus_verify]
impl<T> Core<T, TaggedSlot<T>> {
    /// Reads the selected tag byte with Acquire.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and see this bounded Core's
    /// initialization. Its head chunk must remain stationary for the duration of
    /// the read, and no other consumer operation may overlap.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers supply the original consumer role"
    )]
    #[verus_spec(state =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: Ghost<BoundedFrontRead<u8>>
        requires
            !self.without_bounded_protocol(),
            self.tagged_bounded_protocol().matches_core(self),
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(reader@.seen),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            reader.id() == self.tagged_bounded_protocol().reader_id(),
            reader@.at_published_head(), !reader@.parked,
        ensures
            state == super::EMPTY || state == super::FULL,
            sample@.head.at(self.head_counter().loc(), reader@.ticket, old(view)@, sample@.slot.before),
            ({
                let cells = self.tagged_bounded_protocol().window_key().cells;
                let index = sample@.slot.index;
                &&& index < cells.len()
                &&& index as int == reader@.ticket % cells.len() as int
                &&& sample@.slot.at(cells[index as int], reader@.ticket, index,
                    super::EMPTY, sample@.head.after, final(view)@)
            }),
            (state == super::EMPTY) == sample@.slot.publication.is_none(),
            state == sample@.slot.word,
            final(view)@.contains(old(view)@),
        opens_invariants [self.tagged_bounded_protocol().namespace()]
    )]
    pub(in crate::queues) unsafe fn observe_tagged_bounded_front(&self) -> u8 {
        let _protocol = verus_exec_expr! { self.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost head;
        }
        // SAFETY: The caller owns the consumer cursor of the stationary bounded allocation.
        let slot = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(reader), Tracked(view)
                    => (_, Ghost(head))
            }
            self.bounded_front_slot::<TaggedReadParts<T>, TaggedVacancy<T>, u8>()
        };
        proof_decl! {
            let ghost index = shared.constant().index(reader@.ticket);
            assert(slot.bounded_word() == shared.constant().window.cells[index as int]);
            slot.bounded_word_is_tag();
            let ghost read;
        }
        let state = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => Ghost(read) }
            slot.state
                .observe_bounded::<TaggedReadParts<T>, TaggedVacancy<T>>()
        };
        proof_with! { |= Ghost(BoundedFrontRead { head, slot: read }) }
        state
    }
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Reads the selected pointer word with Acquire.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and see this bounded Core's
    /// initialization. Its head chunk must remain stationary for the duration of
    /// the read, and no other consumer operation may overlap.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers supply the original consumer role"
    )]
    #[verus_spec(state =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: Ghost<BoundedFrontRead<*mut u8>>
        requires
            !self.without_bounded_protocol(),
            self.compact_bounded_protocol().matches_core(self),
            role.matches(&self.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(reader@.seen),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            reader.id() == self.compact_bounded_protocol().reader_id(),
            reader@.at_published_head(), !reader@.parked,
        ensures
            state == super::EMPTY || state == super::FULL,
            sample@.head.at(self.head_counter().loc(), reader@.ticket, old(view)@, sample@.slot.before),
            ({
                let cells = self.compact_bounded_protocol().window_key().cells;
                let index = sample@.slot.index;
                &&& index < cells.len()
                &&& index as int == reader@.ticket % cells.len() as int
                &&& sample@.slot.at(cells[index as int], reader@.ticket, index,
                    core::ptr::null_mut::<u8>(), sample@.head.after, final(view)@)
            }),
            (state == super::EMPTY) == sample@.slot.publication.is_none(),
            state == super::EMPTY ==> sample@.slot.word == core::ptr::null_mut::<u8>(),
            state == super::FULL ==> sample@.slot.word.addr() != 0 && sample@.slot.word.addr() != LINK_ADDRESS,
            final(view)@.contains(old(view)@),
        opens_invariants [self.compact_bounded_protocol().namespace()]
    )]
    pub(in crate::queues) unsafe fn observe_compact_bounded_front(&self) -> u8 {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost head;
        }
        // SAFETY: The caller owns the consumer cursor of the stationary bounded allocation.
        let slot = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(reader), Tracked(view)
                    => (_, Ghost(head))
            }
            self.bounded_front_slot::<CompactReadParts<T>, (), *mut u8>()
        };
        proof_decl! {
            let ghost index = shared.constant().index(reader@.ticket);
            assert(slot.bounded_word() == shared.constant().window.cells[index as int]);
            slot.bounded_word_is_tag();
            let ghost read;
        }
        let raw = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => Ghost(read) }
            slot.ptr.observe_bounded::<CompactReadParts<T>, ()>()
        };
        let state = compact_slot_state(raw.addr());
        proof_with! { |= Ghost(BoundedFrontRead { head, slot: read }) }
        state
    }
}
