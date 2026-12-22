// verus: proven
//! The MP consumer follows the recorded LINK and publishes the matching boundary.

use crate::queues::chunk::raw_owner::{ChunkLease, borrow_raw};
use crate::queues::chunk::successor::verus::{LinkPublication, StagedSuccessor};
use crate::queues::chunk::{Chunk, TaggedSlot};
use crate::queues::core::ConsumerState;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::queue_utils::{EMPTY, LINK, RingLayout};
use crate::queues::sp_access::verus::{EntryRight, HeadCursor, HeadFloor, HeadRight, ResizeClaim};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(successor =>
    with Tracked(claim): Tracked<&ResizeClaim>, Tracked(publication): Tracked<&LinkPublication<Chunk<T>, u8>>,
        Tracked(staged): Tracked<StagedSuccessor<T, TaggedSlot<T>>>,
        Tracked(original): Tracked<&ChunkLease<T>>, Tracked(point): Tracked<&mut HeadChunkPointsTo<*mut Chunk<T>>>,
        Tracked(next): Tracked<&mut AtomicPointsTo<*mut Chunk<T>>>, Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
        Tracked(head): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(entry): Tracked<&EntryRight>, Tracked(view): Tracked<&mut ViewSeen>
        -> crossed: (Tracked<ChunkLease<T>>, Ghost<HeadFloor>, Ghost<(StoreData, StoreData)>)
    requires
        original.binds(predecessor), old(view)@.contains(original.initialized_at()),
        old(point).id() == state.head_chunk_id(), *old(point).value() == predecessor,
        original.chunk_value().successor_location() == old(next).loc(),
        original.chunk_value().slot_values().len() == ring.slots(),
        {
            let index = (ticket as int / 2) % ring.slots() as int;
            &&& 0 <= index < ring.slots()
            &&& original.chunk_value().slot_values()[index].bounded_word() == old(tag).loc()
        },
        claim.installed().is_some(), claim.linked() == Some(publication.receipt()),
        publication.recorded_by(*old(tag)), publication.marker() == LINK,
        publication.successor().slot == claim.sample().link_slot,
        publication.successor().cell.loc() == claim.sample().successor_cell,
        publication.receipt().message_view.contains(claim.installed().unwrap().1),
        staged.write() == publication.successor(), staged.write().activation.is_none(),
        staged.matches(*old(next)),
        sees_latest(*old(tag), old(view)@, publication.receipt().timestamp),
        state.head_word().loc() == old(head).word().loc(), state.head_word().loc() == claim.head(),
        old(cursor).current_for(*old(head)), old(cursor).at(ticket), !old(cursor).position().pending,
        old(cursor).position().logical() == claim.sample().logical_tail,
        entry.valid(), entry.owner().is_some() ==> entry.owner() == Some(claim.head()),
        entry.activation().0 == staged.custody().chunk_value().entry_location(),
        entry.start() == claim.sample().logical_tail,
        sees_latest(old(head).word(), old(view)@, old(head).tip()),
    ensures
        crossed.0@ == staged.custody(), crossed.0@.binds(successor),
        final(point).id() == state.head_chunk_id(), *final(point).value() == successor,
        final(tag).hist().get_value(crossed.2@.0.timestamp) == Some(EMPTY),
        final(next).hist().is_max_timestamp(crossed.2@.1.timestamp),
        final(next).hist().get_value(crossed.2@.1.timestamp) == Some(ptr::null_mut::<Chunk<T>>()),
        claim.head_carries_install(*final(head), crossed.1@),
        crossed.1@.stamp == final(head).tip(), crossed.1@.seen == final(view)@,
    opens_invariants any
)]
fn the_matching_follow_carries_the_epoch_into_the_boundary<T>(
    state: &ConsumerState<Chunk<T>>,
    ring: &RingLayout,
    predecessor: *mut Chunk<T>,
    ticket: i64,
) -> *mut Chunk<T> {
    let old_chunk =
        verus_exec_expr! { unsafe { borrow_raw(predecessor, Tracked(original), Tracked(&*view)) } };
    let index = ring.index(ticket);
    let slot = verus_exec_expr! { unsafe { old_chunk.slot_by_index(index) } };
    proof_decl! { slot.bounded_word_is_tag(); let ghost before_acquire = view@; let tracked observed; let ghost read; }
    let word = {
        proof_with! { Tracked(&*tag), Tracked(view), Tracked(Some(publication)) => (Tracked(observed), Ghost(read)) }
        slot.state.observe_link::<Chunk<T>>()
    };
    proof_decl! {
        assert(read.timestamp == publication.receipt().timestamp);
        assert(word == LINK);
        let tracked acquired = observed.tracked_unwrap();
        let tracked owner;
        let tracked reset_right;
    }
    let successor = {
        proof_with! { Tracked(&*next), Tracked(view), Tracked(staged), Tracked(acquired), Ghost(None) =>
        (Tracked(owner), Tracked(reset_right)) }
        old_chunk.successor().follow()
    };
    proof_decl! {
        let ghost followed = reset_right;
        owner.expose_allocation_identity();
        assert(followed.followed_link(publication));
        let ghost cleared;
        let ghost reset;
    }
    {
        proof_with! { Tracked(tag), Tracked(view) => Ghost(cleared) }
        slot.state.store(EMPTY, Ordering::Relaxed);
    }
    {
        proof_with! { Tracked(next), Tracked(view), Tracked(reset_right) => Ghost(reset) }
        old_chunk.successor().clear();
    }
    proof_decl! {
        let ghost before_boundary = view@;
        head.word().get_timestamp_monotonic(view@, before_acquire);
        let ghost prior_head = *head;
        let tracked boundary;
        let ghost write;
    }
    unsafe {
        proof_with! { Tracked(point), Tracked(head), Tracked(cursor), Tracked(entry), Tracked(view),
        Tracked(&owner), Ghost(followed) => (Tracked(boundary), Ghost(write)) }
        state.advance_chunk_boundary(successor, ticket);
    }
    proof_decl! {
        claim.record_followed_boundary(publication, &followed, prior_head, *head, &boundary, before_boundary, write, ticket);
        let ghost floor = boundary.floor();
    }
    proof_with! { |= (Tracked(owner), Ghost(floor), Ghost((cleared, reset))) }
    successor
}
