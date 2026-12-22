// verus: proven
//! The cold consumer transition between two live chunk allocations.

use super::{Chunk, Core, SlotStorage};
#[cfg(verus_keep_ghost)]
use super::{ChunkPool, HeadChunkPointsTo};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{
    LinkHandoff, LinkPublication, StagedSuccessor, SuccessorRead,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    BoundaryHead, EntryPublication, EntryRight, HeadCursor, HeadRight,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, store_relaxed, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::{ptr, sync::atomic::Ordering};
use vstd::prelude::*;

verus! {
broadcast use group_thread_view_axioms;

pub(in crate::queues::core) ghost struct HandoffEvents<C> {
    pub followed: SuccessorRead<C>,
    pub tag_clear: StoreData,
    pub before_reset: ThreadView,
    pub reset: StoreData,
    pub after_reset: ThreadView,
    pub boundary: BoundaryHead,
    pub head: StoreData,
    pub entry: EntryPublication,
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn growing_recycler(&self) -> ChunkPool<T, S> {
        padded_inner(self.shared).pool
    }
}
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Follows the current head chunk's LINK and retires that chunk.
    ///
    /// # Safety
    ///
    /// The sole consumer owns the current cursor and predecessor, whose slot at `head` has
    /// acquired LINK. The caller must establish vacancy for every other predecessor slot and
    /// that all tagged payload cells are uninitialized. Every earlier access must be ordered
    /// before retirement, and shared references to the predecessor must end before recycling.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns allocation and atomic receipts"
    )]
    #[verus_spec(
        with Tracked(predecessor): Tracked<ChunkLease<T, S>>,
            Tracked(tag): Tracked<&mut AtomicPointsTo<S::MarkerWord>>,
            Tracked(next_word): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(staged): Tracked<StagedSuccessor<T, S>>,
            Tracked(link): Tracked<LinkHandoff<Chunk<T, S>>>,
            Tracked(publication): Tracked<&LinkPublication<Chunk<T, S>, S::MarkerWord>>,
            Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<T, S>>>,
            Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
            Tracked(entry): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>, Tracked(return_side): Tracked<&mut SideRight>
            -> handoff: (Tracked<ChunkLease<T, S>>, Ghost<HandoffEvents<Chunk<T, S>>>,
                Ghost<Option<(int, CellLease<Chunk<T, S>>)>>)
        requires
            predecessor.binds(chunk_ptr), self.backed_by(&predecessor.chunk_value()),
            old(pointer).id() == self.head_chunk_id(), *old(pointer).value() == chunk_ptr,
            old(view)@.contains(predecessor.initialized_at()),
            staged.matches(*old(next_word)),
            old(next_word).loc() == predecessor.chunk_value().successor_location(),
            staged.write() == publication.successor(),
            link.acquired_from(publication, old(view)@),
            publication.recorded_by(*old(tag)), S::is_link(publication.marker()),
            0 <= self.slot_index(head) < predecessor.chunk_value().slot_values().len(),
            old(tag).loc() == predecessor.chunk_value().slot_values()[self.slot_index(head)].link_location(),
            sees_latest(*old(tag), old(view)@, link.receipt().timestamp),
            old(entry).valid(), old(entry).entry().is_none(),
            old(entry).activation().0 == staged.custody().chunk_value().entry_location(),
            staged.write().activation matches Some(activation) ==> activation == old(entry).activation(),
            old(entry).owner().is_some() ==> old(entry).owner() == Some(self.head_counter().loc()),
            old(entry).start() == old(cursor).position().logical(),
            old(view)@.contains(old(entry).reset_seen()),
            self.head_counter().loc() == old(right).word().loc(),
            old(cursor).current_for(*old(right)), old(cursor).at(head), !old(cursor).position().pending,
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
            self.growing_recycler().ring_matches(*ring),
            (ring.constant().accepts)(predecessor.chunk_value()),
            old(return_side).id() == ring.constant().tail_owner, !old(return_side)@.pending,
            old(view)@.contains(old(return_side)@.view),
        ensures
            handoff.0@ == staged.custody(), handoff.0@.binds(*final(pointer).value()),
            final(pointer).id() == self.head_chunk_id(),
            final(right).valid(), final(cursor).at(head), final(cursor).current_for(*final(right)),
            final(right).word().loc() == self.head_counter().loc(),
            final(right).positions() == old(right).positions().insert(handoff.1@.head.timestamp, old(entry).start()),
            handoff.1@.head.order == Ordering::Release, final(right).tip() == handoff.1@.head.timestamp,
            handoff.1@.boundary.floor().matches(*final(right)),
            handoff.1@.boundary.floor().stamp == handoff.1@.head.timestamp,
            handoff.1@.boundary.activation() == old(entry).activation(),
            store_release(old(right).word(), final(right).word(), handoff.1@.after_reset,
                handoff.1@.boundary.floor().seen, head, handoff.1@.head.timestamp, handoff.1@.head.message_view),
            final(entry).valid(), final(entry).activation() == old(entry).activation(),
            final(entry).owner() == old(entry).owner(), final(entry).start() == old(entry).start(),
            old(entry).initial_entered() ==> *final(entry) == *old(entry) && handoff.1@.entry.write.is_none(),
            !old(entry).initial_entered() ==> {
                &&& final(entry).entry().is_some()
                &&& final(entry).entry().unwrap().floor.matches(*final(right))
                &&& final(entry).entry().unwrap().floor.stamp == handoff.1@.head.timestamp
                &&& handoff.1@.entry.write matches Some(release) && release.order == Ordering::Release
            },
            handoff.1@.followed.matches(*old(next_word)), handoff.1@.followed.followed_link(publication),
            handoff.1@.followed.write().cell.lease == handoff.0@.allocation_identity(),
            store_relaxed(*old(tag), *final(tag), handoff.1@.followed.after(), handoff.1@.before_reset,
                S::link_vacancy(), handoff.1@.tag_clear.timestamp, handoff.1@.tag_clear.message_view),
            store_relaxed(*old(next_word), *final(next_word), handoff.1@.before_reset, handoff.1@.after_reset,
                ptr::null_mut::<Chunk<T, S>>(), handoff.1@.reset.timestamp, handoff.1@.reset.message_view),
            handoff.1@.tag_clear.order == Ordering::Relaxed, final(tag).loc() == old(tag).loc(),
            link.receipt().timestamp < handoff.1@.tag_clear.timestamp,
            final(tag).hist().get_value(handoff.1@.tag_clear.timestamp) == Some(S::link_vacancy()),
            sees_latest(*final(tag), final(view)@, handoff.1@.tag_clear.timestamp),
            handoff.1@.reset.order == Ordering::Relaxed, final(next_word).loc() == old(next_word).loc(),
            final(next_word).hist().get_value(handoff.1@.reset.timestamp) == Some(ptr::null_mut::<Chunk<T, S>>()),
            sees_latest(*final(next_word), final(view)@, handoff.1@.reset.timestamp),
            final(return_side).id() == old(return_side).id(), !final(return_side)@.pending,
            handoff.2@.is_some() <==> final(return_side)@.position == old(return_side)@.position + 1,
            old(return_side)@.peer_position <= final(return_side)@.peer_position,
            final(view)@.contains(final(return_side)@.view),
            final(view)@.contains(handoff.0@.initialized_at()), final(view)@.contains(old(view)@),
            handoff.2@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(return_side)@.position
                &&& lease.lease.value() == predecessor.chunk_value()
                &&& ring.constant().index(ticket) < ring.constant().cells.len()
                &&& lease.loc() == ring.constant().cells[ring.constant().index(ticket) as int]
            },
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_advance_chunk(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
        head: i64,
    ) {
        proof_decl! {
            let ghost prior_next = *next_word;
            let ghost before = view@;
            let ghost activation = staged.write().activation;
            publication.expose_record(*tag);
            let tracked successor;
            let tracked followed;
            let ghost tag_clear;
            let ghost reset;
            let ghost follow_receipt;
            let ghost before_reset;
            let ghost after_reset;
        }
        let next = {
            // SAFETY: The matched, initialized predecessor is owned through the last clear.
            let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
            let next = {
                proof_with! { Tracked(&*next_word), Tracked(view), Tracked(staged), Tracked(link),
                Ghost(activation) => (Tracked(successor), Tracked(followed)) }
                chunk.successor().follow()
            };
            proof_decl! {
                follow_receipt = followed;
                tag.get_timestamp_monotonic(view@, before);
            }
            // SAFETY: The selected slot belongs to this Core's exact current allocation.
            let slot = unsafe { self.slot_at(chunk, head) };
            let _clear = verus_exec_expr! { unsafe {
                slot.clear_followed_link(Tracked(tag), Tracked(view), Ghost(followed.link_receipt()))
            } };
            proof_decl! {
                tag_clear = _clear@;
                before_reset = view@;
                assert(before_reset.contains(follow_receipt.after()));
            }
            {
                proof_with! { Tracked(next_word), Tracked(view), Tracked(followed) => Ghost(reset) }
                chunk.successor().clear();
            }
            proof_decl! { after_reset = view@; }
            next
        };
        proof_decl! {
            ThreadView::contains_trans(after_reset, before_reset, follow_receipt.after());
            ThreadView::contains_trans(after_reset, follow_receipt.after(), before);
            right.word().get_timestamp_monotonic(after_reset, before);
            let tracked boundary;
            let ghost head_write;
            let ghost entry_write;
            let ghost transfer;
        }
        // SAFETY: The sole consumer installs the live successor before publishing its boundary.
        unsafe {
            proof_with! { Tracked(pointer), Tracked(right), Tracked(cursor), Tracked(&*entry),
            Tracked(view), Tracked(&successor), Ghost(follow_receipt) => (Tracked(boundary), Ghost(head_write)) }
            padded_get(&self.consumer).advance_chunk_boundary(next, head);
        }
        proof_decl! { let ghost head_view = view@; let ghost boundary_receipt = boundary; }
        // SAFETY: The successor is installed in the exact cursor owned by this consumer.
        unsafe {
            proof_with! { Tracked(&*pointer), Tracked(&successor), Tracked(entry), Tracked(view),
            Tracked(boundary) => Ghost(entry_write) }
            padded_get(&self.consumer).publish_successor_entry(next);
        }
        proof_decl! {
            let ghost before_return = view@;
            ThreadView::contains_trans(before_return, head_view, after_reset);
            ThreadView::contains_trans(before_return, after_reset, before);
            assert(before_return.contains(after_reset));
            next_word.get_timestamp_monotonic(before_return, after_reset);
        }
        // SAFETY: No reference to the detached predecessor survives into the recycler.
        unsafe {
            proof_with! { Tracked(predecessor), Tracked(&*next_word), Ghost(prior_next), Ghost(follow_receipt),
            Ghost(reset), Ghost((before_reset, after_reset)), Tracked(ring), Tracked(return_side),
            Tracked(view) => Ghost(transfer) }
            padded_get(&self.shared).pool.return_retired(chunk_ptr);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_return, after_reset);
            ThreadView::contains_trans(view@, before_return, before);
            tag.get_timestamp_monotonic(view@, before_reset);
            next_word.get_timestamp_monotonic(view@, after_reset);
        }
        proof_with! { |= (Tracked(successor), Ghost(HandoffEvents {
            followed: follow_receipt, tag_clear, before_reset, reset, after_reset,
            boundary: boundary_receipt, head: head_write, entry: entry_write,
        }), Ghost(transfer)) }
        ()
    }
}
