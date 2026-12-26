// verus: proven
//! Installs a followed successor in the consumer cursor before publishing its boundary.

use super::ConsumerState;
#[cfg(verus_keep_ghost)]
use super::PointsTo;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::SuccessorRead;
use crate::queues::chunk::{Chunk, SlotStorage, raw_owner::borrow_raw};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    BoundaryHead, ConsumerPosition, EntryPublication, EntryRight, HeadCursor, HeadRight,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, load_relaxed, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[verus_verify]
impl<T, S: SlotStorage<T>> ConsumerState<Chunk<T, S>> {
    /// # Safety
    ///
    /// The caller exclusively owns the head cursor and has followed its current chunk's LINK.
    /// The successor is live and will become the current head chunk.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the boundary receipt")]
    #[verus_spec(
        with Tracked(pointer): Tracked<&mut PointsTo<*mut Chunk<T, S>>>,
            Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
            Tracked(entry): Tracked<&EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(lease): Tracked<&ChunkLease<T, S>>, Ghost(followed): Ghost<SuccessorRead<Chunk<T, S>>>
            -> publication: (Tracked<BoundaryHead>, Ghost<StoreData>)
        requires
            old(pointer).id() == self.head_chunk_id(),
            lease.binds(next), followed.write().cell.lease == lease.allocation_identity(),
            followed.write().cell.lease.pointer() == next,
            old(view)@.contains(followed.after()),
            entry.activation().0 == lease.chunk_value().entry_location(),
            followed.write().activation matches Some(activation) ==> entry.activation() == activation,
            self.head_word().loc() == old(right).word().loc(),
            old(cursor).current_for(*old(right)), old(cursor).at(head), !old(cursor).position().pending,
            entry.valid(), entry.owner().is_some() ==> entry.owner() == Some(self.head_word().loc()),
            entry.start() == old(cursor).position().logical(),
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
        ensures
            final(pointer).id() == self.head_chunk_id(), *final(pointer).value() == next,
            final(right).valid(), final(cursor).at(head), final(cursor).current_for(*final(right)),
            final(cursor).position() == (ConsumerPosition {
                published_stamp: publication.1@.timestamp, ..old(cursor).position()
            }),
            final(right).word().loc() == self.head_word().loc(),
            final(right).positions() == old(right).positions().insert(publication.1@.timestamp, entry.start()),
            old(right).tip() < publication.1@.timestamp == final(right).tip(),
            publication.0@.activation() == entry.activation(),
            publication.0@.floor().matches(*final(right)),
            publication.0@.floor().position == entry.start(),
            publication.0@.floor().seen == final(view)@,
            publication.1@.timestamp == publication.0@.floor().stamp,
            publication.1@.order == Ordering::Release,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@,
                head, publication.1@.timestamp, publication.1@.message_view),
            publication.1@.message_view.contains(followed.after()),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "legacy boundary step retained for unit proof clients"
    )]
    pub(in crate::queues) unsafe fn advance_chunk_boundary(
        &self,
        next: *mut Chunk<T, S>,
        head: i64,
    ) {
        unsafe {
            proof_with! { Tracked(pointer) }
            self.write_chunk(next);
        }
        proof_decl! { let tracked boundary; let ghost write; }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(cursor), Tracked(entry) =>
            (Tracked(boundary), Ghost(write)) }
            self.head.publish_boundary(head);
        }
        proof_decl! {
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            ThreadView::contains_strict_contains(write.message_view, old(view)@);
            ThreadView::contains_trans(write.message_view, old(view)@, followed.after());
        }
        proof_with! { |= (Tracked(boundary), Ghost(write)) }
        ()
    }

    /// Announces entry after installing the followed successor as the current head chunk.
    ///
    /// # Safety
    ///
    /// The caller holds the sole consumer role and has installed this live successor in the
    /// head cursor. The allocation must remain live and permit shared access for the call.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the entry receipt")]
    #[verus_spec(
        with Tracked(pointer): Tracked<&PointsTo<*mut Chunk<T, S>>>,
            Tracked(lease): Tracked<&ChunkLease<T, S>>,
            Tracked(right): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(boundary): Tracked<BoundaryHead> -> event: Ghost<EntryPublication>
        requires
            pointer.id() == self.head_chunk_id(), *pointer.value() == next,
            lease.binds(next), old(view)@.contains(lease.initialized_at()),
            old(right).valid(), old(right).entry().is_none(),
            lease.chunk_value().entry_location() == old(right).activation().0,
            old(right).activation() == boundary.activation(),
            old(right).start() == boundary.floor().position,
            boundary.floor().head == self.head_word().loc(),
            old(right).owner().is_some() ==> old(right).owner() == Some(boundary.floor().head),
            old(view)@.contains(old(right).reset_seen()),
            old(view)@.contains(boundary.floor().seen),
        ensures
            final(right).valid(),
            final(right).activation() == old(right).activation(),
            final(right).owner() == old(right).owner(),
            final(right).start() == old(right).start(),
            final(right).reset_seen() == old(right).reset_seen(),
            final(right).initial_entered() == old(right).initial_entered(),
            final(view)@.contains(old(view)@),
            event@.read.order == Ordering::Relaxed,
            event@.read.timestamp == old(right).reset(),
            load_relaxed(old(right).word(), old(view)@, event@.after_read, old(right).initial_entered(),
                event@.read.timestamp, event@.read.message_view),
            if old(right).initial_entered() {
                &&& *final(right) == *old(right)
                &&& event@.write.is_none()
                &&& final(view)@ == event@.after_read
            } else {
                &&& final(right).entry().is_some()
                &&& final(right).entry().unwrap().floor == boundary.floor()
                &&& event@.write.is_some()
                &&& event@.write.unwrap().order == Ordering::Release
                &&& event@.write.unwrap().timestamp == final(right).latest()
                &&& event@.write.unwrap().message_view.contains(boundary.floor().seen)
                &&& store_release(old(right).word(), final(right).word(), event@.after_read,
                    final(view)@, true, event@.write.unwrap().timestamp, event@.write.unwrap().message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "legacy entry publication retained for unit proof clients"
    )]
    pub(in crate::queues) unsafe fn publish_successor_entry(&self, next: *mut Chunk<T, S>) {
        // SAFETY: The installed head cursor keeps the matched successor allocation live.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(next, Tracked(lease), Tracked(&*view)) } };
        proof_decl! {
            let ghost event;
            let ghost entered = right.initial_entered();
            let ghost before = view@;
            let ghost floor = boundary.floor();
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(boundary) => Ghost(event) }
            chunk.entry_marker().publish();
        }
        proof_decl! {
            if !entered {
                let ghost released = event.write.unwrap().message_view;
                ThreadView::contains_strict_contains(released, event.after_read);
                ThreadView::contains_trans(released, event.after_read, before);
                ThreadView::contains_trans(released, before, floor.seen);
            }
        }
        proof_with! { |= Ghost(event) }
        ()
    }
}
