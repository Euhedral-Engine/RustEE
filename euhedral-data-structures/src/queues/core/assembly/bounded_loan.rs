// verus: proven
//! The current bounded head slot borrows the original allocation through Core.

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::raw_owner::borrow_raw;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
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
}
