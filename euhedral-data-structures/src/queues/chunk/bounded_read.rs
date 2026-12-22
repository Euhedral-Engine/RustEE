// verus: proven
//! Reads the current bounded slot with the original single consumer's custody.

use super::boxed_storage::{CompactReadParts, TaggedReadParts, TaggedVacancy};
use super::{CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::queue_utils::compact_slot_state;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::LoadData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T> Core<T, TaggedSlot<T>> {
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers supply the original consumer role"
    )]
    #[verus_spec(state =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: Ghost<(LoadData, LoadData, Option<FrontMessage<u8>>)>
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
            sample@.0.order == std::sync::atomic::Ordering::Relaxed,
            sample@.1.order == std::sync::atomic::Ordering::Acquire,
            (state == super::EMPTY) == sample@.2.is_none(),
            sample@.2 matches Some(full) ==> full.word == state
                && full.stamp == sample@.1.timestamp && final(view)@.contains(full.message),
            final(view)@.contains(old(view)@),
        opens_invariants [self.tagged_bounded_protocol().namespace()]
    )]
    pub(in crate::queues) fn observe_tagged_bounded_front(&self) -> u8 {
        let _protocol = verus_exec_expr! { self.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost head;
        }
        let slot = {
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
            let ghost front;
        }
        let state = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Ghost(read), Ghost(front)) }
            slot.state
                .observe_bounded::<TaggedReadParts<T>, TaggedVacancy<T>>()
        };
        proof_with! { |= Ghost((head, read, front)) }
        state
    }
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers supply the original consumer role"
    )]
    #[verus_spec(state =>
        with Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: Ghost<(LoadData, LoadData, Option<FrontMessage<*mut u8>>)>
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
            sample@.0.order == std::sync::atomic::Ordering::Relaxed,
            sample@.1.order == std::sync::atomic::Ordering::Acquire,
            (state == super::EMPTY) == sample@.2.is_none(),
            sample@.2 matches Some(full) ==> full.word.addr() != 0
                && full.stamp == sample@.1.timestamp && final(view)@.contains(full.message),
            final(view)@.contains(old(view)@),
        opens_invariants [self.compact_bounded_protocol().namespace()]
    )]
    pub(in crate::queues) fn observe_compact_bounded_front(&self) -> u8 {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
        proof_decl! {
            let tracked protocol = _protocol.get();
            let tracked shared = protocol.borrow_slots(self);
            let ghost binding = self.binding_for_slots(protocol.slot_values());
            let ghost head;
        }
        let slot = {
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
            let ghost front;
        }
        let raw = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Ghost(read), Ghost(front)) }
            slot.ptr.observe_bounded::<CompactReadParts<T>, ()>()
        };
        let state = compact_slot_state(raw.addr());
        proof_with! { |= Ghost((head, read, front)) }
        state
    }
}
