// verus: proven
//! Borrows the selected physical slot of an owned chunk.

use super::{Chunk, SlotStorage};
use vstd::prelude::*;

#[verus_verify]
impl<T, S: SlotStorage<T>> Chunk<T, S> {
    /// # Safety
    /// The index must be in this chunk's slot array.
    #[inline(always)]
    #[verus_spec(slot =>
        requires index < self.slot_values().len(),
        ensures *slot == self.slot_values()[index as int],
    )]
    pub(in crate::queues) unsafe fn slot_by_index(&self, index: usize) -> &S {
        debug_assert!(index < self.slots.len());
        // SAFETY: The caller proved this index is in the slot array.
        unsafe { self.slots.get_unchecked(index) }
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "the checked terminal client borrows the original slice"
    )]
    #[verus_spec(slots =>
        ensures slots@ == old(self).slot_values(), final(slots)@ == final(self).slot_values(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::chunk) fn terminal_slots(&mut self) -> &mut [S] {
        &mut self.slots
    }
}
