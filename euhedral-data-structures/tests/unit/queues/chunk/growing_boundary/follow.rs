// verus: proven
//! Consumer traversal and vacancy receipts for the ordered growth fixture.

use crate::queues::chunk::link_clear::{LinkClearance, expose_tagged_link_words};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::successor::verus::{LinkPublication, StagedSuccessor, SuccessorRead};
use crate::queues::chunk::{Chunk, EMPTY, TaggedSlot};
use crate::queues::queue_utils::LINK;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, load_acquire, store_relaxed,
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
        -> traversal: (Tracked<ChunkLease<u64>>, Ghost<StoreData>, Ghost<StoreData>,
            Ghost<(SuccessorRead<Chunk<u64>>, ThreadView, ThreadView)>)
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
        final(tag).hist().is_max_timestamp(traversal.1@.timestamp),
        final(seen)@.contains(final(tag).hist().thread_view(traversal.1@.timestamp)),
        final(tag).get_timestamp(final(seen)@) matches Some(latest) && traversal.1@.timestamp <= latest,
        final(next).loc() == old(next).loc(), traversal.2@.order == Ordering::Relaxed,
        final(next).hist().is_max_timestamp(traversal.2@.timestamp),
        final(next).hist().get_value(traversal.2@.timestamp) == Some(std::ptr::null_mut::<Chunk<u64>>()),
        traversal.3@.0.write() == staged.write(),
        traversal.3@.0.matches(*old(next)),
        traversal.3@.0.followed_link(publication),
        traversal.0@.allocation_identity() == traversal.3@.0.write().cell.lease,
        traversal.3@.0.write().cell.lease.pointer() == successor,
        traversal.3@.0.receipt().timestamp < traversal.2@.timestamp,
        traversal.3@.1.contains(traversal.3@.0.after()),
        final(seen)@ == traversal.3@.2,
        store_relaxed(*old(next), *final(next), traversal.3@.1, traversal.3@.2,
            std::ptr::null_mut::<Chunk<u64>>(), traversal.2@.timestamp, traversal.2@.message_view),
    opens_invariants none
    no_unwind
)]
pub(super) fn follow_and_clear(chunk: &Chunk<u64>, slot: &TaggedSlot<u64>) -> *mut Chunk<u64> {
    proof_decl! {
        let ghost before_link_read = seen@;
        let ghost prior_tag = *tag;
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
        publication.expose_record(*tag);
        expose_tagged_link_words(slot, word);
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
        let ghost followed = reset_right;
        let ghost followed_view = seen@;
        tag.get_timestamp_monotonic(seen@, before_link_read);
    }
    let _clear = verus_exec_expr! { unsafe {
        slot.clear_followed_link(Tracked(tag), Tracked(seen), Ghost(reset_right.link_receipt()))
    } };
    proof_decl! {
        cleared = _clear@;
        assert(store_relaxed(prior_tag, *tag, followed_view, seen@, EMPTY, cleared.timestamp, cleared.message_view));
        let ghost after_clear = seen@;
    }
    {
        proof_with! { Tracked(next), Tracked(seen), Tracked(reset_right) => Ghost(reset) }
        chunk.successor().clear();
    }
    proof! {
        owner.expose_allocation_identity();
        assert(tag.hist().get_value(cleared.timestamp) == Some(EMPTY));
        tag.get_timestamp_monotonic(seen@, after_clear);
        ThreadView::contains_trans(seen@, after_clear, followed_view);
        ThreadView::contains_trans(seen@, followed_view, owner.initialized_at());
        assert(tag.hist().thread_view(cleared.timestamp) == cleared.message_view);
        ThreadView::contains_trans(seen@, after_clear, cleared.message_view);
    }
    proof_decl! { let ghost after_reset = seen@; }
    proof_with! { |= (Tracked(owner), Ghost(cleared), Ghost(reset), Ghost((followed, after_clear, after_reset))) }
    successor
}
