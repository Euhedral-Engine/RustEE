// verus: proven
//! The return of a detached predecessor to its queue's recycler.

use super::{Chunk, ChunkPool, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::recover_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::SuccessorRead;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, store_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::{ptr, sync::atomic::Ordering};
use vstd::prelude::*;

#[verus_verify]
impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    /// Keeps the chunk for reuse if the ring has room, or drops it.
    #[inline]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged chunk")]
    #[verus_spec(
        with Tracked(invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Ghost<Option<(int, CellLease<Chunk<T, S>>)>>,
                Tracked<Option<Dropped<Box<Chunk<T, S>>>>>)
        requires
            self.ring_matches(*invariant), (invariant.constant().accepts)(*chunk),
            (invariant.constant().covers_payload(*chunk, old(view)@)),
            old(owner).id() == invariant.constant().tail_owner, !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position
                + if self.max_spec() > 0 && old(owner)@.position - final(owner)@.peer_position
                    < self.max_spec() { 1int } else { 0int },
            out.0@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            old(owner)@.peer_position <= final(owner)@.peer_position,
            out.0@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& invariant.constant().index(ticket) < invariant.constant().cells.len()
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value() == *chunk
                &&& lease.lease.pointer().addr() != 0
            },
            out.1@.is_some() <==> out.0@.is_none(),
            out.1@ matches Some(item) ==> *item.value() == *chunk,
            final(view)@.contains(final(owner)@.view), final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) fn push(&self, chunk: Box<Chunk<T, S>>) {
        proof_decl! { let ghost transfer; let tracked dropped; }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => (Ghost(transfer), Tracked(dropped)) }
            self.ring.push(self.max, self.ring_mask, chunk);
        }
        proof_with! { |= (Ghost(transfer), Tracked(dropped)) }
        ()
    }

    /// Returns the fully consumed predecessor after its successor pointer is cleared.
    ///
    /// # Safety
    ///
    /// The caller exclusively owns the detached allocation and the recycler's return side.
    /// All accesses to the predecessor must have finished and be ordered before recovery.
    /// Its slots must all be empty and its successor null. The caller must never access the
    /// predecessor after this call because another thread may reuse the allocation at once.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged chunk")]
    #[verus_spec(
        with Tracked(custody): Tracked<ChunkLease<T, S>>,
            Tracked(next): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>,
            Ghost(prior): Ghost<AtomicPointsTo<*mut Chunk<T, S>>>,
            Ghost(followed): Ghost<SuccessorRead<Chunk<T, S>>>, Ghost(reset): Ghost<StoreData>,
            Ghost(reset_views): Ghost<(ThreadView, ThreadView)>,
            Tracked(invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Ghost<Option<(int, CellLease<Chunk<T, S>>)>>,
                Tracked<Option<Dropped<Box<Chunk<T, S>>>>>)
        requires
            custody.binds(pointer), old(view)@.contains(custody.initialized_at()),
            next.loc() == custody.chunk_value().successor_location(),
            followed.matches(prior), followed.receipt().timestamp < reset.timestamp,
            reset.order == Ordering::Relaxed,
            store_relaxed(prior, *next, reset_views.0, reset_views.1, ptr::null_mut::<Chunk<T, S>>(),
                reset.timestamp, reset.message_view),
            reset_views.0.contains(followed.after()),
            old(view)@.contains(reset_views.1), sees_latest(*next, old(view)@, reset.timestamp),
            self.ring_matches(*invariant), (invariant.constant().accepts)(custody.chunk_value()),
            (invariant.constant().covers_payload(custody.chunk_value(), old(view)@)),
            old(owner).id() == invariant.constant().tail_owner, !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position
                + if self.max_spec() > 0 && old(owner)@.position - final(owner)@.peer_position
                    < self.max_spec() { 1int } else { 0int },
            out.0@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            old(owner)@.peer_position <= final(owner)@.peer_position,
            out.0@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& invariant.constant().index(ticket) < invariant.constant().cells.len()
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value() == custody.chunk_value()
                &&& lease.lease.pointer().addr() != 0
            },
            out.1@.is_some() <==> out.0@.is_none(),
            out.1@ matches Some(item) ==> *item.value() == custody.chunk_value(),
            final(view)@.contains(final(owner)@.view), final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn return_retired(&self, pointer: *mut Chunk<T, S>) {
        // SAFETY: The consumer transfers the exact allocation after its last access.
        let chunk =
            verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(*view)) } };
        proof_decl! { let ghost transfer; let tracked dropped; }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => (Ghost(transfer), Tracked(dropped)) }
            self.push(chunk);
        }
        proof_with! { |= (Ghost(transfer), Tracked(dropped)) }
        ()
    }
}
