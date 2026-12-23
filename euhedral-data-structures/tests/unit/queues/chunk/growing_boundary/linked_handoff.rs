// verus: proven
//! The chunk the allocator returns and the link a producer publishes reach the consumer's chunk
//! advance.
//!
//! The producer half is the real `allocate_chunk` and `Core::link`; the consumer half observes the
//! LINK the producer stored and calls the real `sc_advance_chunk`. The producer's and consumer's
//! thread views are one view here, so the consumer sees everything the producer did; weaker
//! consumer views are not modeled.
//!
//! Inputs the fixture does not build, each stated as a requirement:
//! - the old chunk's lease, successor word and the vacant slot's right (`SlotRight`), whose supplier
//!   is the growing slot loop (single producer) or the producer link (multi producer);
//! - the old chunk's own entry right, which the allocator takes as the active marker;
//! - the consumer's head word, cursor and pointer, and the recycler's two side rights.

use crate::queues::chunk::Chunk;
use crate::queues::chunk::TaggedSlot;
use crate::queues::chunk::link_clear::{LinkWord, expose_tagged_link_words};
use crate::queues::chunk::raw_owner::{ChunkLease, borrow_raw};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::core::Core;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::core::assembly::chunk_link::SlotRight;
use crate::queues::queue_utils::LINK;
use crate::queues::sp_access::verus::{EntryRight, HeadCursor, HeadRight, ProducerTickets};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, load_acquire};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(
    with Tracked(ring): Tracked<&RingInvariant<Chunk<u64>>>, Tracked(take): Tracked<&mut SideRight>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(tickets): Tracked<&mut Option<ProducerTickets>>,
        Tracked(active): Tracked<Option<EntryRight>>,
        Tracked(prior): Tracked<ChunkLease<u64>>, Tracked(slot): Tracked<SlotRight<u64, TaggedSlot<u64>>>,
        Tracked(successor): Tracked<AtomicPointsTo<*mut Chunk<u64>>>,
        Ghost(empty): Ghost<nat>, Ghost(vacant): Ghost<nat>, Ghost(start): Ghost<int>,
        Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<u64>>>,
        Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(returner): Tracked<&mut SideRight>
    requires
        core.growing_recycler().ring_matches(*ring),
        ring.constant().accepts == live_accepts::<u64, TaggedSlot<u64>>(false, core.ring_layout().slots(),
            core.head_counter().loc()),
        ring.constant().required_view == live_required_view::<u64, TaggedSlot<u64>>(),
        old(take).id() == ring.constant().head_owner, !old(take)@.pending,
        old(view)@.contains(old(take)@.view),
        old(tickets).is_some(), old(tickets).unwrap().ready_to_stage(start),
        old(tickets).unwrap().visible(old(view)@),
        old(tickets).unwrap().positions().head == core.head_counter().loc(),
        active is Some, active.unwrap().valid(), active.unwrap().activation() == old(tickets).unwrap().active(),
        active.unwrap().owner().is_none() || active.unwrap().owner() == Some(core.head_counter().loc()),
        active.unwrap().word().loc() == prior.chunk_value().entry_location(),
        old(view)@.contains(active.unwrap().reset_seen()),
        sees_latest(active.unwrap().word(), old(view)@, active.unwrap().latest()),
        prior.binds(chunk), core.backed_by(&prior.chunk_value()),
        old(view)@.contains(prior.initialized_at()),
        prior.chunk_value().terminal_empty(), prior.chunk_value().recycle_view().is_none(),
        slot.vacant_at(prior.chunk_value(), core.slot_index(head), vacant),
        sees_latest(slot.tag, old(view)@, vacant),
        old(view)@.contains(slot.tag.hist().thread_view(vacant)),
        old(view)@.contains(TaggedSlot::<u64>::vacancy_view(slot.rest)),
        successor.loc() == prior.chunk_value().successor_location(),
        successor.hist().is_max_timestamp(empty),
        successor.hist().get_value(empty) == Some(ptr::null_mut::<Chunk<u64>>()),
        successor.get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
        old(pointer).id() == core.head_chunk_id(), *old(pointer).value() == chunk,
        core.head_counter().loc() == old(right).word().loc(),
        old(cursor).current_for(*old(right)), old(cursor).at(head), !old(cursor).position().pending,
        old(cursor).position().logical() == start,
        sees_latest(old(right).word(), old(view)@, old(right).tip()),
        old(returner).id() == ring.constant().tail_owner, !old(returner)@.pending,
        old(view)@.contains(old(returner)@.view),
)]
unsafe fn the_allocated_and_linked_chunk_is_advanced(
    core: &Core<u64>,
    chunk: *mut Chunk<u64>,
    head: i64,
) {
    proof_decl! {
        let tracked mut slot = slot;
        let tracked lease;
        let tracked vac;
    }
    let next = {
        proof_with! { Tracked(ring), Tracked(&mut *take), Tracked(&mut *view), Tracked(&mut *tickets),
        Tracked(&active), Ghost(false), Ghost(start) => (Tracked(lease), Tracked(vac)) }
        core.allocate_chunk::<false>()
    };
    proof_decl! {
        let tracked (full, fresh_next, fresh_stamp, entry) = vac;
        let tracked own_entry = active.tracked_unwrap();
        let tracked ready = view.weaken(lease.initialized_at());
        let tracked mut successor = successor;
        let tracked mut entry = entry;
        lease.binds_pointer(next);
        let ghost before_link = view@;
        let ghost entry_after_alloc = entry;
        let tracked staged;
        let tracked publication;
        let tracked released;
        successor.get_timestamp_monotonic(view@, before_link);
    }
    // SAFETY: The caller owns the vacant slot and `next` is the fresh chunk just allocated.
    unsafe {
        proof_with! { Tracked(&prior), Tracked(lease), Tracked(ready), Tracked(&mut successor), Tracked(&mut *view),
        Tracked(Some(&entry)), Tracked(&mut slot), Ghost(empty), Ghost(vacant) =>
        (Tracked(staged), Tracked(publication), Tracked(released)) }
        core.link(chunk, next, head);
    }
    proof_decl! {
        let ghost after_link = view@;
        let tracked mut tag = slot.tag;
        let tracked rest = slot.rest;
        let tracked cell = slot.cell;
        let ghost receipt = publication.receipt();
        publication.expose_record(tag);
    }
    // SAFETY: The caller's lease matches the old chunk, which stays live through the advance.
    let old_chunk =
        verus_exec_expr! { unsafe { borrow_raw(chunk, Tracked(&prior), Tracked(&*view)) } };
    // SAFETY: The sole consumer owns the slot at its head.
    let slot_word = unsafe { core.slot_at(old_chunk, head) };
    proof_decl! {
        expose_tagged_link_words(slot_word, LINK);
        let tracked observed;
        let ghost link_read;
        let ghost before_read = view@;
    }
    let word = {
        proof_with! { Tracked(&tag), Tracked(&mut *view), Tracked(Some(&publication)) =>
        (Tracked(observed), Ghost(link_read)) }
        slot_word.state.observe_link::<Chunk<u64>>()
    };
    proof_decl! {
        assert(load_acquire(tag, before_read, view@, word, link_read.timestamp, link_read.message_view));
        assert(link_read.timestamp == publication.receipt().timestamp);
        let tracked link = observed.tracked_unwrap();
    }
    // SAFETY: The sole consumer owns the cursor and the predecessor, whose slot at `head` acquired LINK.
    unsafe {
        proof_with! { Tracked(prior), Tracked(tag), Tracked(successor), Tracked(rest), Tracked(cell),
        Tracked(own_entry), Tracked(staged), Tracked(link), Tracked(&publication), Tracked(pointer),
        Tracked(right), Tracked(cursor), Tracked(&mut entry), Tracked(&mut *view), Tracked(ring),
        Tracked(returner) => (_, _, _) }
        core.sc_advance_chunk(chunk, head);
    }
}
