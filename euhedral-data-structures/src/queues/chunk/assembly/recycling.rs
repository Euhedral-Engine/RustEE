// verus: proven
//! The return of a detached predecessor to its queue's recycler.

#[cfg(verus_keep_ghost)]
use super::vacancy::{live_accepts, live_required_view, packet::vacant_chunk};
use super::{Chunk, ChunkPool, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::boxed_storage::VacantChunk;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::recover_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[verus_verify]
impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    /// Keeps the chunk for reuse if the ring has room, or drops it.
    #[inline]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged chunk")]
    #[verus_spec(
        with Tracked(invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> transfer: Ghost<Option<(int, CellLease<Chunk<T, S>>)>>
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
            transfer@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            old(owner)@.peer_position <= final(owner)@.peer_position,
            transfer@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& invariant.constant().index(ticket) < invariant.constant().cells.len()
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value() == *chunk
                &&& lease.lease.pointer().addr() != 0
            },
            final(view)@.contains(final(owner)@.view), final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) fn push(&self, chunk: Box<Chunk<T, S>>) {
        proof_decl! { let ghost transfer; }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => Ghost(transfer) }
            self.ring.push(self.max, self.ring_mask, chunk);
        }
        proof_with! { |= Ghost(transfer) }
        ()
    }

    /// Returns the fully consumed predecessor after its successor pointer is cleared.
    ///
    /// # Safety
    ///
    /// The caller exclusively owns the detached allocation and the recycler's return side.
    /// All accesses to the predecessor must have finished and be ordered before recovery.
    /// Its slots must all be empty and its successor null, which `vacancy` proves. The caller
    /// must never access the predecessor after this call because another thread may reuse the
    /// allocation at once.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged chunk")]
    #[verus_spec(
        with Tracked(custody): Tracked<ChunkLease<T, S>>, Tracked(vacancy): Tracked<VacantChunk<T, S>>,
            Tracked(invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> transfer: Ghost<Option<(int, CellLease<Chunk<T, S>>)>>
        requires
            custody.binds(pointer), old(view)@.contains(custody.initialized_at()),
            custody.chunk_value().terminal_empty(), custody.chunk_value().recycle_view().is_none(),
            vacant_chunk(custody.chunk_value(), vacancy, old(view)@),
            self.ring_matches(*invariant),
            (invariant.constant().accepts) == (live_accepts::<T, S>()),
            (invariant.constant().required_view) == (live_required_view::<T, S>()),
            old(owner).id() == invariant.constant().tail_owner, !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position
                + if self.max_spec() > 0 && old(owner)@.position - final(owner)@.peer_position
                    < self.max_spec() { 1int } else { 0int },
            transfer@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            old(owner)@.peer_position <= final(owner)@.peer_position,
            transfer@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& invariant.constant().index(ticket) < invariant.constant().cells.len()
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value().same_cells(&custody.chunk_value())
                &&& lease.lease.value().recycle_ready()
                &&& lease.lease.value().holds_vacancy(vacancy)
                &&& lease.lease.pointer().addr() != 0
            },
            final(view)@.contains(final(owner)@.view), final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn return_retired(&self, pointer: *mut Chunk<T, S>) {
        // SAFETY: The consumer transfers the exact allocation after its last access.
        let mut chunk =
            verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(*view)) } };
        proof_decl! { let ghost entered = view@; }
        {
            proof_with! { Tracked(vacancy), Tracked(&mut *view) }
            chunk.install_vacancy();
        }
        proof_decl! {
            assert(chunk.recycle_ready());
            assert((invariant.constant().accepts)(*chunk));
            assert(chunk.recycle_view() == Some(view@));
            assert(invariant.constant().covers_payload(*chunk, view@)) by {
                ThreadView::contains_refl(view@);
            }
        }
        proof_decl! { ThreadView::contains_trans(view@, entered, owner@.view); }
        proof_decl! { let ghost transfer; let ghost installed = view@; }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => Ghost(transfer) }
            self.push(chunk);
        }
        proof_decl! { ThreadView::contains_trans(view@, installed, entered); }
        proof_with! { |= Ghost(transfer) }
        ()
    }
}
