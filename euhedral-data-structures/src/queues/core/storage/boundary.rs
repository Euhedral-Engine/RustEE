// verus: proven
//! Installs a followed successor in the consumer cursor before publishing its boundary.

use super::ConsumerState;
#[cfg(verus_keep_ghost)]
use super::PointsTo;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::SuccessorRead;
use crate::queues::chunk::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    BoundaryHead, ConsumerPosition, EntryRight, HeadCursor, HeadRight,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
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
        opens_invariants none
        no_unwind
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
        proof_with! { |= (Tracked(boundary), Ghost(write)) }
        ()
    }
}
