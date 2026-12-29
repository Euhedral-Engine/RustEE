// verus: proven
//! Exclusive recovery of the bounded Core's original allocation.

use super::{Chunk, Core, SlotStorage};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::_VERUS_VERIFIED_reclaim_chunk;
use crate::queues::chunk::raw_owner::reclaim_chunk;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;

verus! {

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn allocation_retired(&self) -> bool { self.bounded_chunk@.is_none() }
}

broadcast use {group_thread_view_axioms, group_view_history};

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Recovers the original box after bounded operations and loans have ended.
    ///
    /// # Safety
    /// The caller must be the exclusive destructor and must visit this allocation exactly once.
    /// Initialization and every earlier access to the allocation must precede this call.
    #[allow(
        dead_code,
        reason = "the checked bounded destructor dispatch is composed separately"
    )]
    #[verus_spec(owned =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>, Tracked(view): Tracked<&mut ViewSeen>
        requires
            old(self).retains_first_chunk(binding.pointer(), binding.slot_values()),
            old(self).initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            owned.slot_values() == binding.slot_values(),
            owned.terminal_empty(),
            final(self).allocation_retired(),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn reclaim_bounded_first(&mut self) -> Box<Chunk<T, S>> {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost head = self.head_chunk_id();
            let ghost tail = self.tail_chunk_loc();
            let tracked initial = self.bounded_chunk.borrow_mut().tracked_take();
            let tracked (allocation, cursor, next) =
                initial.into_retirement(head, tail, binding.pointer(), binding.slot_values());
        }
        // SAFETY: The exclusive destructor owns the initial cursor.
        let pointer = unsafe {
            proof_with! { Tracked(&cursor) }
            padded_get(&self.consumer).read_chunk()
        };
        proof_decl! { let ghost observed; }
        // SAFETY: This pointer owns the original allocation, with no live bounded loans.
        let (owned, _successor) = unsafe {
            proof_with! { Tracked(allocation), Tracked(&next), Tracked(view) => Ghost(observed) }
            reclaim_chunk(pointer)
        };
        proof! {
            assert(next.hist().contains_timestamp(observed.timestamp));
            assert(_successor == next.hist().value(observed.timestamp));
            assert(_successor == ptr::null_mut::<Chunk<T, S>>());
        }
        owned
    }
}
