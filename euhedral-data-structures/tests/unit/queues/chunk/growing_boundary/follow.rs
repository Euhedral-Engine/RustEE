// verus: proven
//! Consumer traversal and vacancy receipts for the ordered growth fixture.

use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::successor::verus::{LinkPublication, StagedSuccessor};
use crate::queues::chunk::{Chunk, EMPTY, TaggedSlot};
use crate::queues::queue_utils::LINK;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, load_acquire,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(successor =>
    with Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
        Tracked(next): Tracked<&mut AtomicPointsTo<*mut Chunk<u64>>>,
        Tracked(staged): Tracked<StagedSuccessor<u64, TaggedSlot<u64>>>,
        Tracked(publication): Tracked<&LinkPublication<Chunk<u64>, u8>>,
        Tracked(seen): Tracked<&mut ViewSeen>, Ghost(activation): Ghost<(CellId, nat)>
        -> traversal: (Tracked<ChunkLease<u64>>, Ghost<StoreData>, Ghost<StoreData>)
    requires
        chunk.successor_location() == old(next).loc(),
        slot.state.loc() == old(tag).loc(),
        staged.matches(*old(next)), staged.write().activation == Some(activation),
        staged.write() == publication.successor(),
        publication.recorded_by(*old(tag)), publication.marker() == LINK,
        sees_latest(*old(tag), old(seen)@, publication.receipt().timestamp),
    ensures
        successor == staged.custody().pointer(),
        traversal.0@ == staged.custody(),
        traversal.0@.binds(successor),
        final(seen)@.contains(traversal.0@.initialized_at()),
        final(seen)@.contains(old(seen)@),
        final(tag).loc() == old(tag).loc(), traversal.1@.order == Ordering::Relaxed,
        final(tag).hist().get_value(traversal.1@.timestamp) == Some(EMPTY),
        final(next).loc() == old(next).loc(), traversal.2@.order == Ordering::Relaxed,
        final(next).hist().is_max_timestamp(traversal.2@.timestamp),
        final(next).hist().get_value(traversal.2@.timestamp) == Some(std::ptr::null_mut::<Chunk<u64>>()),
    opens_invariants none
    no_unwind
)]
pub(super) fn follow_and_clear(chunk: &Chunk<u64>, slot: &TaggedSlot<u64>) -> *mut Chunk<u64> {
    proof_decl! {
        let ghost before_link_read = seen@;
        let tracked observed;
        let ghost link_read;
    }
    let word = {
        proof_with! { Tracked(&*tag), Tracked(seen), Tracked(Some(publication)) => (Tracked(observed), Ghost(link_read)) }
        slot.state.observe_link::<Chunk<u64>>()
    };
    proof_decl! {
        assert(load_acquire(*tag, before_link_read, seen@, word, link_read.timestamp, link_read.message_view));
        assert(link_read.timestamp == publication.receipt().timestamp);
        assert(word == LINK);
        let tracked acquired = observed.tracked_unwrap();
        let tracked reset_right;
        let tracked owner;
        let ghost cleared;
        let ghost reset;
    }
    let successor = {
        proof_with! { Tracked(&*next), Tracked(seen), Tracked(staged), Tracked(acquired), Ghost(Some(activation)) => (Tracked(owner), Tracked(reset_right)) }
        chunk.successor().follow()
    };
    proof_decl! {
        let ghost followed_view = seen@;
    }
    {
        proof_with! { Tracked(tag), Tracked(seen) => Ghost(cleared) }
        slot.state.store(EMPTY, Ordering::Relaxed);
    }
    proof_decl! { let ghost after_clear = seen@; }
    {
        proof_with! { Tracked(next), Tracked(seen), Tracked(reset_right) => Ghost(reset) }
        chunk.successor().clear();
    }
    proof! {
        assert(tag.hist().get_value(cleared.timestamp) == Some(EMPTY));
        ThreadView::contains_trans(seen@, after_clear, followed_view);
        ThreadView::contains_trans(seen@, followed_view, owner.initialized_at());
    }
    proof_with! { |= (Tracked(owner), Ghost(cleared), Ghost(reset)) }
    successor
}
