// verus: proven
//! The return of a detached predecessor to its queue's recycler.

#[cfg(verus_keep_ghost)]
use super::vacancy::{entry_ready, live_accepts, live_required_view, packet::vacant_chunk};
use super::{Chunk, ChunkPool, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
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
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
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

    /// A retired chunk, if one is waiting. The allocating side only.
    ///
    /// The chunk comes out carrying its sealed vacancy, and the caller's view holds the view it was sealed at.
    #[inline]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(mp): Ghost<bool>, Ghost(len): Ghost<usize>, Ghost(head): Ghost<CellId>
            -> transfer: Ghost<Option<(int, CellLease<Chunk<T, S>>)>>
        requires
            self.ring_matches(*invariant),
            (invariant.constant().accepts) == (live_accepts::<T, S>(mp, len, head)),
            (invariant.constant().required_view) == (live_required_view::<T, S>()),
            old(owner).id() == invariant.constant().head_owner, !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position + if result.is_some() { 1int } else { 0int },
            result.is_some() <==> self.max_spec() > 0 && old(owner)@.position < final(owner)@.peer_position,
            transfer@.is_some() == result.is_some(),
            result matches Some(chunk) ==> {
                &&& chunk.recycle_ready_for(mp, len, head)
                &&& final(view)@.contains(chunk.recycle_view().unwrap())
            },
            transfer@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& *result.unwrap() == lease.lease.value()
                &&& lease.lease.pointer().addr() != 0
            },
            final(view)@.contains(final(owner)@.view), final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn pop(&self) -> Option<Box<Chunk<T, S>>> {
        proof_decl! { let ghost transfer; }
        let chunk = {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => Ghost(transfer) }
            self.ring.pop(self.max, self.ring_mask)
        };
        proof_decl! {
            if chunk.is_some() {
                assert((invariant.constant().accepts)(*chunk.unwrap()));
                chunk.unwrap().recycle_ready_for_has_view(mp, len, head);
                assert(invariant.constant().covers_payload(*chunk.unwrap(), view@));
                assert(view@.contains(chunk.unwrap().recycle_view().unwrap()));
            }
        }
        proof_with! { |= Ghost(transfer) }
        chunk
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
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(mp): Ghost<bool>, Ghost(len): Ghost<usize>, Ghost(head): Ghost<CellId>
            -> out: (Ghost<Option<(int, CellLease<Chunk<T, S>>)>>,
                Tracked<Option<Dropped<Box<Chunk<T, S>>>>>)
        requires
            custody.binds(pointer), old(view)@.contains(custody.initialized_at()),
            custody.chunk_value().terminal_empty(), custody.chunk_value().recycle_view().is_none(),
            vacant_chunk(custody.chunk_value(), vacancy, old(view)@),
            custody.chunk_value().slot_values().len() == len, entry_ready(mp, vacancy, head),
            self.ring_matches(*invariant),
            (invariant.constant().accepts) == (live_accepts::<T, S>(mp, len, head)),
            (invariant.constant().required_view) == (live_required_view::<T, S>()),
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
                &&& lease.lease.value().same_cells(&custody.chunk_value())
                &&& lease.lease.value().installed_on(&custody.chunk_value())
                &&& lease.lease.value().recycle_ready()
                &&& lease.lease.value().recycle_ready_for(mp, len, head)
                &&& lease.lease.value().holds_vacancy(vacancy)
                &&& lease.lease.pointer().addr() != 0
            },
            out.1@.is_some() <==> out.0@.is_none(),
            out.1@ matches Some(item) ==> {
                &&& item.value().installed_on(&custody.chunk_value())
                &&& item.value().same_cells(&custody.chunk_value())
                &&& item.value().recycle_ready_for(mp, len, head)
                &&& item.value().holds_vacancy(vacancy)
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
            proof_with! { Tracked(vacancy), Tracked(&mut *view), Ghost(mp), Ghost(len), Ghost(head) }
            chunk.install_vacancy();
        }
        proof_decl! {
            assert((invariant.constant().accepts)(*chunk));
            assert(chunk.recycle_view() == Some(view@));
            assert(invariant.constant().covers_payload(*chunk, view@)) by {
                ThreadView::contains_refl(view@);
            }
        }
        proof_decl! { ThreadView::contains_trans(view@, entered, owner@.view); }
        proof_decl! { let ghost transfer; let ghost installed = view@; let tracked dropped; let ghost offered = *chunk; }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view) => (Ghost(transfer), Tracked(dropped)) }
            self.push(chunk);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, installed, entered);
            assert(dropped matches Some(item) ==> *item.value() == offered);
        }
        proof_with! { |= (Ghost(transfer), Tracked(dropped)) }
        ()
    }
}
