// verus: proven
//! Receipts for following a LINK, entering its successor, and returning the predecessor.

use super::super::ChunkPool;
use super::{Chunk, Core, HeadChunkPointsTo, SlotStorage};
use crate::atomics::verus::padding::padded_inner;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::successor::verus::{
    LinkHandoff, LinkPublication, StagedSuccessor, SuccessorRead,
};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::sp_access::verus::{
    BoundaryHead, EntryPublication, EntryRight, HeadCursor, HeadRight,
};
use crate::queues::verus::chunk_access::CellLease;
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, load_relaxed, store_release};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
pub(in crate::queues) ghost struct HandoffEvents<C> {
    pub followed: SuccessorRead<C>,
    pub tag_clear: StoreData,
    pub before_reset: ThreadView,
    pub reset: StoreData,
    pub after_reset: ThreadView,
    pub boundary: BoundaryHead,
    pub head: StoreData,
    pub entry: EntryPublication,
    pub after_entry: ThreadView,
}

pub(in crate::queues) open spec fn successor_entry_completed(
    prior: EntryRight, current: EntryRight, boundary: BoundaryHead, event: EntryPublication,
    after_entry: ThreadView, receiving: ThreadView,
) -> bool {
    &&& current.valid()
    &&& current.activation() == prior.activation()
    &&& current.owner() == prior.owner()
    &&& current.start() == prior.start()
    &&& current.reset_seen() == prior.reset_seen()
    &&& current.initial_entered() == prior.initial_entered()
    &&& receiving.contains(after_entry)
    &&& after_entry.contains(boundary.floor().seen)
    &&& event.read.order == Ordering::Relaxed
    &&& event.read.timestamp == prior.reset()
    &&& load_relaxed(prior.word(), boundary.floor().seen, event.after_read, prior.initial_entered(),
        event.read.timestamp, event.read.message_view)
    &&& if prior.initial_entered() {
        &&& current == prior
        &&& event.write.is_none()
        &&& after_entry == event.after_read
    } else {
        &&& current.entry().is_some()
        &&& current.entry().unwrap().floor == boundary.floor()
        &&& event.write matches Some(release) && {
            &&& release.order == Ordering::Release
            &&& release.timestamp == current.latest()
            &&& release.timestamp > prior.reset()
            &&& release.message_view.contains(boundary.floor().seen)
            &&& store_release(prior.word(), current.word(), event.after_read, after_entry, true,
                release.timestamp, release.message_view)
        }
    }
}

/// Marks the values an existential of the handoff contract names, so that it has a trigger.
pub(in crate::queues) open spec fn witnesses<A, B, C>(a: A, b: B, c: C, d: bool) -> bool { true }

pub(in crate::queues) open spec fn returned_predecessor<T, S: SlotStorage<T>>(
    ring: RingInvariant<Chunk<T, S>>, max: usize, predecessor: Chunk<T, S>, prior: SideRight,
    current: SideRight, transfer: Option<(int, CellLease<Chunk<T, S>>)>, receiving: ThreadView,
) -> bool {
    &&& current.id() == prior.id()
    &&& !current@.pending
    &&& current@.position == prior@.position
        + if max > 0 && prior@.position - current@.peer_position < max { 1int } else { 0int }
    &&& transfer.is_some() <==> current@.position == prior@.position + 1
    &&& prior@.peer_position <= current@.peer_position
    &&& receiving.contains(current@.view)
    &&& transfer matches Some((ticket, lease)) ==> {
        &&& ticket == prior@.position
        &&& lease.lease.value().same_cells(&predecessor)
        &&& lease.lease.value().recycle_ready()
        &&& lease.lease.pointer().addr() != 0
        &&& ring.constant().index(ticket) < ring.constant().cells.len()
        &&& lease.loc() == ring.constant().cells[ring.constant().index(ticket) as int]
    }
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn growing_recycler(&self) -> ChunkPool<T, S> {
        padded_inner(self.shared).pool
    }

    pub(in crate::queues::core::assembly) proof fn expose_growing_recycler(&self)
        ensures self.growing_recycler() == padded_inner(self.shared).pool,
    {}

    pub(in crate::queues) open spec fn growing_handoff_ready(
        &self, chunk_ptr: *mut Chunk<T, S>, head: i64, predecessor: ChunkLease<T, S>,
        tag: AtomicPointsTo<S::MarkerWord>, next_word: AtomicPointsTo<*mut Chunk<T, S>>,
        rest: S::Initialization, cell: S::LinkCell, own_entry: EntryRight,
        staged: StagedSuccessor<T, S>, link: LinkHandoff<Chunk<T, S>>,
        publication: LinkPublication<Chunk<T, S>, S::MarkerWord>, pointer: HeadChunkPointsTo<*mut Chunk<T, S>>,
        right: HeadRight, cursor: HeadCursor, entry: EntryRight, view: ThreadView,
        ring: RingInvariant<Chunk<T, S>>, return_side: SideRight,
    ) -> bool {
        &&& predecessor.binds(chunk_ptr)
        &&& self.backed_by(&predecessor.chunk_value())
        &&& pointer.id() == self.head_chunk_id()
        &&& *pointer.value() == chunk_ptr
        &&& view.contains(predecessor.initialized_at())
        &&& staged.matches(next_word)
        &&& next_word.loc() == predecessor.chunk_value().successor_location()
        &&& staged.write() == publication.successor()
        &&& link.acquired_from(&publication, view)
        &&& publication.recorded_by(tag)
        &&& S::is_link(publication.marker())
        &&& 0 <= self.slot_index(head) < predecessor.chunk_value().slot_values().len()
        &&& tag.loc() == predecessor.chunk_value().slot_values()[self.slot_index(head)].link_location()
        &&& sees_latest(tag, view, link.receipt().timestamp)
        &&& tag.covers_messages(link.receipt().timestamp, view)
        &&& entry.valid()
        &&& entry.entry().is_none()
        &&& entry.activation().0 == staged.custody().chunk_value().entry_location()
        &&& staged.write().activation matches Some(activation) ==> activation == entry.activation()
        &&& entry.owner().is_some() ==> entry.owner() == Some(self.head_counter().loc())
        &&& entry.start() == cursor.position().logical()
        &&& view.contains(entry.reset_seen())
        &&& self.head_counter().loc() == right.word().loc()
        &&& cursor.current_for(right)
        &&& cursor.at(head)
        &&& !cursor.position().pending
        &&& sees_latest(right.word(), view, right.tip())
        &&& predecessor.chunk_value().terminal_empty()
        &&& predecessor.chunk_value().recycle_view().is_none()
        &&& S::slots_vacant_but(predecessor.chunk_value().slot_values(), rest, self.slot_index(head) as usize)
        &&& S::link_cell_vacant(predecessor.chunk_value().slot_values(), self.slot_index(head) as usize, cell)
        &&& view.contains(S::vacancy_view(rest))
        &&& own_entry.valid()
        &&& own_entry.owner().is_none() || own_entry.owner() == Some(self.head_counter().loc())
        &&& own_entry.word().loc() == predecessor.chunk_value().entry_location()
        &&& view.contains(own_entry.reset_seen())
        &&& sees_latest(own_entry.word(), view, own_entry.latest())
        &&& self.growing_recycler().ring_matches(ring)
        &&& exists|mp: bool| {
            &&& ring.constant().accepts == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
            &&& mp ==> own_entry.initial_entered()
        }
        &&& ring.constant().required_view == live_required_view::<T, S>()
        &&& return_side.id() == ring.constant().tail_owner
        &&& !return_side@.pending
        &&& view.contains(return_side@.view)
    }
}
}
