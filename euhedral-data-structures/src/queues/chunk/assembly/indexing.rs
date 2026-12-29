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
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn slot_by_index(&self, index: usize) -> &S {
        // SAFETY: The caller proved this index is in the slot array.
        unsafe { crate::queues::chunk::trusted_drop::slice_get_unchecked(&self.slots, index) }
    }
}
