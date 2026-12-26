// verus: proven
//! The cold consumer transition between two live chunk allocations.

#[cfg(verus_keep_ghost)]
use super::HeadChunkPointsTo;
use super::{Chunk, Core, SlotStorage};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication, StagedSuccessor};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{live_accepts, vacant_chunk};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::head_cover::{
    head_append_keeps_from_link, head_covered,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    EntryRight, HeadCursor, HeadRight, MpTailHistory, ResizeClaim,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, store_relaxed, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::{ptr, sync::atomic::Ordering};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod receipts;
#[cfg(verus_keep_ghost)]
use self::receipts::{HandoffEvents, returned_predecessor, successor_entry_completed, witnesses};

verus! {
broadcast use group_thread_view_axioms;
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
            Tracked(tag): Tracked<AtomicPointsTo<S::MarkerWord>>,
            Tracked(next_word): Tracked<AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(rest): Tracked<S::Initialization>, Tracked(cell): Tracked<S::LinkCell>,
            Tracked(own_entry): Tracked<EntryRight>,
            Tracked(staged): Tracked<StagedSuccessor<T, S>>,
            Tracked(link): Tracked<LinkHandoff<Chunk<T, S>>>,
            Tracked(publication): Tracked<&LinkPublication<Chunk<T, S>, S::MarkerWord>>,
            Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<T, S>>>,
            Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
            Tracked(entry): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>, Tracked(return_side): Tracked<&mut SideRight>
            -> handoff: (Tracked<ChunkLease<T, S>>, Ghost<HandoffEvents<Chunk<T, S>>>,
                Ghost<Option<(int, CellLease<Chunk<T, S>>)>>, Tracked<Option<Dropped<Box<Chunk<T, S>>>>>)
        requires self.growing_handoff_ready(chunk_ptr, head, predecessor, tag, next_word, rest, cell,
            own_entry, staged, link, *publication, *old(pointer), *old(right), *old(cursor),
            *old(entry), old(view)@, *ring, *old(return_side)),
        ensures
            handoff.0@ == staged.custody(), handoff.0@.binds(*final(pointer).value()),
            final(pointer).id() == self.head_chunk_id(),
            final(right).valid(), final(cursor).at(head), final(cursor).current_for(*final(right)),
            final(cursor).position().logical() == old(cursor).position().logical(),
            final(right).word().loc() == self.head_counter().loc(),
            final(right).positions() == old(right).positions().insert(handoff.1@.head.timestamp, old(entry).start()),
            handoff.1@.head.order == Ordering::Release, final(right).tip() == handoff.1@.head.timestamp,
            handoff.1@.boundary.floor().matches(*final(right)),
            handoff.1@.boundary.floor().stamp == handoff.1@.head.timestamp,
            handoff.1@.boundary.activation() == old(entry).activation(),
            store_release(old(right).word(), final(right).word(), handoff.1@.after_reset,
                handoff.1@.boundary.floor().seen, head, handoff.1@.head.timestamp, handoff.1@.head.message_view),
            handoff.1@.head.message_view.contains(publication.receipt().message_view),
            successor_entry_completed(*old(entry), *final(entry), handoff.1@.boundary,
                handoff.1@.entry, handoff.1@.after_entry, final(view)@),
            handoff.1@.followed.before() == old(view)@,
            handoff.1@.followed.matches(next_word), handoff.1@.followed.followed_link(publication),
            handoff.1@.followed.write().cell.lease == handoff.0@.allocation_identity(),
            handoff.1@.tag_clear.order == Ordering::Relaxed,
            link.receipt().timestamp < handoff.1@.tag_clear.timestamp,
            handoff.1@.reset.order == Ordering::Relaxed,
            exists|tag_after: AtomicPointsTo<S::MarkerWord>, next_after: AtomicPointsTo<*mut Chunk<T, S>>,
                full: S::Initialization, mp: bool| #![trigger witnesses(tag_after, next_after, full, mp)] {
                &&& witnesses(tag_after, next_after, full, mp)
                &&& store_relaxed(tag, tag_after, handoff.1@.followed.after(), handoff.1@.before_reset,
                    S::link_vacancy(), handoff.1@.tag_clear.timestamp, handoff.1@.tag_clear.message_view)
                &&& tag_after.loc() == tag.loc()
                &&& tag_after.hist().get_value(handoff.1@.tag_clear.timestamp) == Some(S::link_vacancy())
                &&& sees_latest(tag_after, final(view)@, handoff.1@.tag_clear.timestamp)
                &&& store_relaxed(next_word, next_after, handoff.1@.before_reset, handoff.1@.after_reset,
                    ptr::null_mut::<Chunk<T, S>>(), handoff.1@.reset.timestamp, handoff.1@.reset.message_view)
                &&& next_after.loc() == next_word.loc()
                &&& next_after.hist().get_value(handoff.1@.reset.timestamp) == Some(ptr::null_mut::<Chunk<T, S>>())
                &&& sees_latest(next_after, final(view)@, handoff.1@.reset.timestamp)
                &&& handoff.2@ matches Some((_, lease)) ==> {
                    &&& ring.constant().accepts
                        == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& S::slots_vacant(predecessor.chunk_value().slot_values(), full)
                    &&& lease.lease.value().recycle_ready_for(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& lease.lease.value().holds_vacancy((full, next_after, Ghost(handoff.1@.reset.timestamp), own_entry))
                }
            },
            returned_predecessor(*ring, self.growing_recycler().max_spec(), predecessor.chunk_value(),
                *old(return_side), *final(return_side), handoff.2@, final(view)@),
            handoff.3@.is_some() == handoff.2@.is_none(),
            handoff.3@ matches Some(item) ==> {
                &&& item.value().installed_on(&predecessor.chunk_value())
                &&& item.value().same_cells(&predecessor.chunk_value())
                &&& exists|mp: bool| {
                    &&& ring.constant().accepts
                        == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& #[trigger] item.value().recycle_ready_for(mp, self.ring_layout().slots(), self.head_counter().loc())
                }
            },
            final(view)@.contains(handoff.0@.initialized_at()), final(view)@.contains(old(view)@),

        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_advance_chunk(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
        head: i64,
    ) {
        proof_decl! {
            self.expose_growing_recycler();
            let tracked mut tag_value = tag;
            let tracked mut next_word = next_word;
            let ghost before = view@;
            let ghost mp = choose|mp: bool| ring.constant().accepts
                == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                && (mp ==> own_entry.initial_entered());
            let ghost activation = staged.write().activation;
            publication.expose_record(tag_value);
            let tracked tag = &mut tag_value;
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
                proof_with! { Tracked(&next_word), Tracked(view), Tracked(staged), Tracked(link),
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
                proof_with! { Tracked(&mut next_word), Tracked(view), Tracked(followed) => Ghost(reset) }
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
            let tracked dropped;
        }
        // SAFETY: The sole consumer installs the live successor before publishing its boundary.
        unsafe {
            proof_with! { Tracked(pointer), Tracked(right), Tracked(cursor), Tracked(&*entry),
            Tracked(view), Tracked(&successor), Ghost(follow_receipt) => (Tracked(boundary), Ghost(head_write)) }
            padded_get(&self.consumer).advance_chunk_boundary(next, head);
        }
        proof_decl! {
            let ghost head_view = view@;
            let ghost boundary_receipt = boundary;
            ThreadView::contains_trans(head_write.message_view, follow_receipt.after(), before);
            ThreadView::contains_trans(head_write.message_view, before, publication.receipt().message_view);
        }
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
            tag.get_timestamp_monotonic(before_return, before_reset);
            own_entry.word().get_timestamp_monotonic(before_return, before);
            let ghost index = self.slot_index(head) as usize;
            assert(sees_latest(tag_value, before_return, tag_clear.timestamp));
            assert(sees_latest(next_word, before_return, reset.timestamp));
            let ghost tag_after = tag_value;
            let ghost next_after = next_word;
            let tracked now = *view;
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            assert(now@.contains(S::vacancy_view(rest)));
            let tracked full = S::complete_vacancy(predecessor.chunk_value().slot_values(), rest,
                index, cell, tag_value, tag_clear.timestamp, now);
            let ghost full_value = full;
            let tracked vacancy = (full, next_word, Ghost(reset.timestamp), own_entry);
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            ThreadView::contains_trans(before_return, before, own_entry.reset_seen());
            assert(vacant_chunk(predecessor.chunk_value(), vacancy, before_return));
        }
        // SAFETY: No reference to the detached predecessor survives into the recycler.
        unsafe {
            proof_with! { Tracked(predecessor), Tracked(vacancy), Tracked(ring), Tracked(return_side),
            Tracked(view), Ghost(mp), Ghost(self.ring_layout().slots()), Ghost(self.head_counter().loc()) => (Ghost(transfer), Tracked(dropped)) }
            padded_get(&self.shared).pool.return_retired(chunk_ptr);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_return, after_reset);
            ThreadView::contains_trans(view@, before_return, before);
            tag_after.get_timestamp_monotonic(view@, before_return);
            next_after.get_timestamp_monotonic(view@, before_return);
            assert(witnesses(tag_after, next_after, full_value, mp));
        }
        proof_with! { |= (Tracked(successor), Ghost(HandoffEvents {
            followed: follow_receipt, tag_clear, before_reset, reset, after_reset,
            boundary: boundary_receipt, head: head_write, entry: entry_write, after_entry: before_return,
        }), Ghost(transfer), Tracked(dropped)) }
        ()
    }
}

verus! {

/// Discharges `head_covered` across `Core::sc_advance_chunk`'s boundary head store at position `L`
/// using the pre-freeze unfrozen tail write `t_unfrozen = claim.freeze().load_timestamp`, without
/// requiring the resizer's reopening `mp_finish_won` / `mp_finish_shared` to have executed yet.
pub(in crate::queues) proof fn sc_advance_chunk_keeps_head_covered<T, S: SlotStorage<T>>(
    tails: MpTailHistory,
    tail: AtomicPointsTo<i64>,
    prior_head: HeadRight,
    after_head: HeadRight,
    head_word: i64,
    handoff: HandoffEvents<Chunk<T, S>>,
    publication: LinkPublication<Chunk<T, S>, S::MarkerWord>,
    claim: ResizeClaim,
    boundary_pos: int,
)
    requires
        head_covered(tails, tail, prior_head),
        prior_head.valid(),
        after_head.valid(),
        after_head.positions() == prior_head.positions().insert(handoff.head.timestamp, boundary_pos),
        !prior_head.positions().contains_key(handoff.head.timestamp),
        store_release(
            prior_head.word(), after_head.word(), handoff.after_reset,
            handoff.boundary.floor().seen, head_word, handoff.head.timestamp, handoff.head.message_view,
        ),
        handoff.head.message_view.contains(publication.receipt().message_view),
        boundary_pos <= claim.sample().logical_tail,
        tails.positions().contains_key(claim.freeze().load_timestamp),
        tails.positions()[claim.freeze().load_timestamp] == claim.sample().logical_tail,
        tail.hist().value(claim.freeze().load_timestamp) & crate::queues::queue_utils::RESIZING == 0,
        claim.freeze().store_message_view.contains(tail.hist().thread_view(claim.freeze().load_timestamp)),
        publication.receipt().message_view.contains(claim.freeze().store_message_view),
    ensures
        head_covered(tails, tail, after_head),
{
    assert(after_head.positions().dom() =~= prior_head.positions().dom().insert(handoff.head.timestamp));
    head_append_keeps_from_link(
        tails, tail, prior_head, after_head, head_word,
        handoff.head.timestamp, handoff.head.message_view, publication.receipt().message_view, claim,
    );
}

} // verus!
