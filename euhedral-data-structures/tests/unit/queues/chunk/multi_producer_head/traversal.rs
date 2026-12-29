// verus: proven
//! The MP consumer follows the recorded LINK or keeps the staged successor.

use super::publication;
use crate::queues::chunk::raw_owner::{ChunkLease, borrow_raw};
use crate::queues::chunk::successor::verus::{LinkPublication, StagedLink, StagedSuccessor};
use crate::queues::chunk::{Chunk, TaggedSlot};
use crate::queues::core::ConsumerState;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::queue_utils::{EMPTY, LINK, RingLayout};
use crate::queues::sp_access::verus::{
    BoundaryHead, EntryRight, HeadCursor, HeadRight, ResizeClaim,
};
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, StoreData, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(successor =>
    with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(link): Tracked<StagedLink<Chunk<T>>>,
        Tracked(staged): Tracked<StagedSuccessor<T, TaggedSlot<T>>>,
        Tracked(original): Tracked<&ChunkLease<T>>, Tracked(point): Tracked<&mut HeadChunkPointsTo<*mut Chunk<T>>>,
        Tracked(next): Tracked<&mut AtomicPointsTo<*mut Chunk<T>>>, Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
        Tracked(head): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(entry): Tracked<&EntryRight>, Tracked(resizer): Tracked<&mut ViewSeen>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
        -> crossed: (Tracked<Option<(ChunkLease<T>, BoundaryHead)>>,
            Tracked<Option<StagedSuccessor<T, TaggedSlot<T>>>>, Tracked<LinkPublication<Chunk<T>, u8>>,
            Ghost<(LoadData, Option<(StoreData, StoreData)>)>)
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
        old(claim).installed().is_some(), old(claim).linked().is_none(),
        old(claim).boundary_slot(*old(tag), vacant),
        link.source().is_none(), link.write() == staged.write(), staged.write().activation.is_none(),
        staged.write().slot == old(claim).sample().link_slot,
        staged.write().cell.loc() == old(claim).sample().successor_cell,
        staged.write().cell.matches(*old(next)), staged.matches(*old(next)),
        sees_latest(*old(tag), old(resizer)@, vacant),
        old(resizer)@.contains(old(tag).hist().thread_view(vacant)),
        old(resizer)@.contains(staged.write().cell.stored_at()),
        old(resizer)@.contains(old(claim).installed().unwrap().1),
        old(tag).get_timestamp(old(view)@) matches Some(floor) && vacant <= floor,
        state.head_word().loc() == old(head).word().loc(), state.head_word().loc() == old(claim).head(),
        old(cursor).current_for(*old(head)), old(cursor).at(ticket), !old(cursor).position().pending,
        old(cursor).position().logical() == old(claim).sample().logical_tail,
        entry.valid(), entry.owner().is_some() ==> entry.owner() == Some(old(claim).head()),
        entry.activation().0 == staged.custody().chunk_value().entry_location(),
        entry.start() == old(claim).sample().logical_tail,
        sees_latest(old(head).word(), old(view)@, old(head).tip()),
    ensures
        final(claim).sample() == old(claim).sample(), final(claim).head() == old(claim).head(),
        final(claim).freeze() == old(claim).freeze(), final(claim).installed() == old(claim).installed(),
        final(claim).linked() == Some(crossed.2@.receipt()),
        crossed.2@.successor() == staged.write(),
        crossed.3@.0.order == Ordering::Acquire,
        final(view)@.contains(old(view)@),
        final(tag).loc() == old(tag).loc(), final(next).loc() == old(next).loc(),
        successor.is_some() == crossed.0@.is_some(),
        successor.is_none() == crossed.1@.is_some(),
        successor.is_some() == crossed.3@.1.is_some(),
        successor matches Some(ptr) ==> {
            let (owner, boundary) = crossed.0@.unwrap();
            let (clear, reset) = crossed.3@.1.unwrap();
            &&& owner == staged.custody() && owner.binds(ptr)
            &&& final(point).id() == state.head_chunk_id() && *final(point).value() == ptr
            &&& crossed.3@.0.timestamp == crossed.2@.receipt().timestamp
            &&& crossed.3@.0.message_view == crossed.2@.receipt().message_view
            &&& clear.order == Ordering::Relaxed && reset.order == Ordering::Relaxed
            &&& final(tag).hist().is_max_timestamp(clear.timestamp)
            &&& final(tag).hist().get_value(clear.timestamp) == Some(EMPTY)
            &&& final(next).hist().is_max_timestamp(reset.timestamp)
            &&& final(next).hist().get_value(reset.timestamp) == Some(ptr::null_mut::<Chunk<T>>())
            &&& final(claim).head_carries_install(*final(head), boundary.floor())
            &&& boundary.activation() == entry.activation()
            &&& boundary.floor().stamp == final(head).tip() && boundary.floor().seen == final(view)@
        },
        successor.is_none() ==> {
            &&& crossed.1@ == Some(staged)
            &&& staged.matches(*final(next))
            &&& *final(point) == *old(point) && *final(next) == *old(next)
            &&& *final(head) == *old(head) && *final(cursor) == *old(cursor)
            &&& crossed.3@.0.timestamp == vacant
            &&& final(claim).boundary_slot(*final(tag), vacant)
            &&& crossed.2@.recorded_by(*final(tag))
        },
    opens_invariants any
)]
fn the_vacancy_floor_allows_empty_or_the_matching_successor<T>(
    state: &ConsumerState<Chunk<T>>,
    ring: &RingLayout,
    predecessor: *mut Chunk<T>,
    ticket: i64,
) -> Option<*mut Chunk<T>> {
    let old_chunk =
        verus_exec_expr! { unsafe { borrow_raw(predecessor, Tracked(original), Tracked(&*view)) } };
    let index = ring.index(ticket);
    let slot = verus_exec_expr! { unsafe { old_chunk.slot_by_index(index) } };
    proof_decl! {
        slot.bounded_word_is_tag();
        let ghost vacant_tag = *tag;
        let ghost before_acquire = view@;
        let tracked publication;
    }
    {
        proof_with! { Tracked(claim), Tracked(link), Tracked(&*next), Tracked(tag), Tracked(resizer), Ghost(vacant) =>
        Tracked(publication) }
        publication::publish_resize_link::<Chunk<T>>(&slot.state);
    }
    proof_decl! {
        tag.get_timestamp_loc(vacant_tag, before_acquire);
        let tracked observed;
        let ghost read;
    }
    let (word, (token, observed_load)) = verus_exec_expr! {
        slot.state.observe_link::<Chunk<T>>(Tracked(&*tag), Tracked(view), Tracked(Some(&publication)))
    };
    proof! {
        observed = token.get();
        read = observed_load@;
    }
    proof_decl! {
        claim.classify_boundary_load(*tag, vacant, before_acquire, view@, word, read);
        let ghost acquired_view = view@;
        let tracked accepted;
        let tracked pending;
        let ghost clear_receipts;
    }
    let result = if word == LINK {
        proof_decl! {
            assert(read.timestamp == publication.receipt().timestamp);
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
            assert(followed.followed_link(&publication));
            let ghost before_clear = view@;
            let ghost linked_tag = *tag;
            tag.get_timestamp_monotonic(before_clear, acquired_view);
            assert(sees_latest(*tag, before_clear, read.timestamp));
            let ghost cleared;
            let ghost reset;
        }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(cleared) }
            slot.state.store(EMPTY, Ordering::Relaxed);
        }
        proof! {
            published_latest(linked_tag, *tag, before_clear, view@, EMPTY, read.timestamp, cleared);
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
        proof! {
            claim.record_followed_boundary(&publication, &followed, prior_head, *head, &boundary, before_boundary, write, ticket);
            ThreadView::contains_strict_contains(view@, before_boundary);
            accepted = Some((owner, boundary));
            pending = None;
            clear_receipts = Some((cleared, reset));
        }
        Some(successor)
    } else {
        proof! {
            assert(word == EMPTY);
            assert(read.timestamp == vacant);
            accepted = None;
            pending = Some(staged);
            clear_receipts = None;
        }
        None
    };
    proof_with! { |= (Tracked(accepted), Tracked(pending), Tracked(publication), Ghost((read, clear_receipts))) }
    result
}
