// verus: proven
//! Slot selection through the current producer's tail cursor.

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::raw_owner::borrow_raw;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{Chunk, raw_owner::ChunkLease};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, group_view_history, load_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

verus! {

broadcast use group_view_history;

pub(in crate::queues::core) open spec fn view_selects_tail_chunk<C>(
    point: AtomicPointsTo<*mut C>, seen: ThreadView, pointer: *mut C,
) -> bool {
    forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) && {
        point.get_timestamp(seen).is_none() || point.get_timestamp(seen).unwrap() <= stamp
    } ==> point.hist().value(stamp) == pointer
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Selects a slot in the producer's current chunk.
    ///
    /// # Safety
    ///
    /// The caller owns the sole producer role, and its current chunk must remain
    /// live with a valid shared reference for the entire returned loan.
    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the allocation permission and the returned slot share a lifetime"
    )]
    #[verus_spec(slot =>
        with Ghost(expected): Ghost<*mut Chunk<T, S>>, Tracked(lease): Tracked<&'a ChunkLease<T, S>>,
            Tracked(points): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen> -> read: Ghost<LoadData>
        requires
            points.loc() == self.tail_chunk_loc(),
            lease.binds(expected),
            lease.chunk_value().slot_values().len() == self.ring_layout().slots(),
            old(view)@.contains(lease.initialized_at()),
            view_selects_tail_chunk(*points, old(view)@, expected),
        ensures
            final(view)@.contains(old(view)@),
            read@.order == Ordering::Relaxed,
            load_relaxed(*points, old(view)@, final(view)@, expected, read@.timestamp, read@.message_view),
            0 <= self.slot_index(position) < lease.chunk_value().slot_values().len(),
            *slot == lease.chunk_value().slot_values()[self.slot_index(position)],
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::core) unsafe fn producer_tail_slot<'a>(&'a self, position: i64) -> &'a S {
        proof_decl! { let ghost observed; let ghost before = view@; }
        let pointer = {
            proof_with! { Tracked(points), Tracked(view) => Ghost(observed) }
            padded_get(&self.producer).read_chunk()
        };
        proof! {
            assert(observed.order == Ordering::Relaxed);
            assert(load_relaxed(*points, before, view@, pointer, observed.timestamp, observed.message_view));
            assert(points.hist().contains_timestamp(observed.timestamp));
            assert(pointer == expected);
            ThreadView::contains_trans(view@, before, lease.initialized_at());
        }
        // SAFETY: The caller keeps the allocation selected by this cursor live for the loan.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(&*view)) } };
        let slot = unsafe { self.slot_at(chunk, position) };
        proof_with! { |= Ghost(observed) }
        slot
    }
}
