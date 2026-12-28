// verus: proven
#![cfg(verus_keep_ghost)]
//! One handoff with a drained predecessor, starting at the private growth check.
//!
//! The producer allocates and links through `Growing`. The consumer uses a separate view
//! and calls `sc_advance_chunk` only if its acquire observes LINK.
//!
//! The prior chunk's entry right goes into its own invariant. The producer borrows a claim to
//! distinguish it from the allocated marker, then releases the claim before publishing LINK. The
//! consumer recovers the right on observing LINK. The logical head stays at the boundary.
//!
//! Inputs the fixture does not build, each stated as a requirement and named with its owner:
//! - the predecessor lease, successor word and vacant link slot (held across publication);
//! - the remaining vacant slots (held separately by the consumer until retirement);
//! - the producer's exhausted tickets and the ring's take side (the producer);
//! - the old chunk's marker right, head word, cursor, pointer and ring return side (the consumer).

use crate::queues::chunk::Chunk;
use crate::queues::chunk::TaggedSlot;
use crate::queues::chunk::linked_handoff;
use crate::queues::chunk::raw_owner::{ChunkLease, borrow_raw};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::exchange::{acquire_claim, agree, share};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::core::Core;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::core::assembly::chunk_link::SlotRight;
use crate::queues::queue_utils::LINK;
use crate::queues::sp_access::verus::{EntryRight, HeadCursor, HeadRight, ProducerTickets};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::entry_markers::{register, retire};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, load_acquire};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(
    with Tracked(ring): Tracked<&RingInvariant<Chunk<u64>>>, Tracked(take): Tracked<&mut SideRight>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(tickets): Tracked<&mut Option<ProducerTickets>>,
        Tracked(own_entry): Tracked<EntryRight>, Tracked(cview): Tracked<&mut ViewSeen>,
        Tracked(credits): Tracked<(OpenInvariantCredit, OpenInvariantCredit, OpenInvariantCredit)>,
        Tracked(prior): Tracked<ChunkLease<u64>>, Tracked(slot): Tracked<SlotRight<u64, TaggedSlot<u64>>>,
        Tracked(rest): Tracked<<TaggedSlot<u64> as Sealed>::Initialization>,
        Tracked(successor): Tracked<AtomicPointsTo<*mut Chunk<u64>>>,
        Ghost(empty): Ghost<nat>, Ghost(vacant): Ghost<nat>, Ghost(start): Ghost<int>,
        Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<u64>>>,
        Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(returner): Tracked<&mut SideRight>,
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
        own_entry.valid(),
        own_entry.owner().is_none() || own_entry.owner() == Some(core.head_counter().loc()),
        own_entry.word().loc() == prior.chunk_value().entry_location(),
        own_entry.activation() == old(tickets).unwrap().active(),
        old(cview)@.contains(own_entry.reset_seen()),
        sees_latest(own_entry.word(), old(cview)@, own_entry.latest()),
        old(cview)@.contains(prior.initialized_at()),
        prior.binds(chunk), core.backed_by(&prior.chunk_value()),
        old(view)@.contains(prior.initialized_at()),
        prior.chunk_value().terminal_empty(), prior.chunk_value().recycle_view().is_none(),
        slot.vacant_at(prior.chunk_value(), core.slot_index(head), vacant),
        sees_latest(slot.tag, old(view)@, vacant),
        sees_latest(slot.tag, old(cview)@, vacant),
        slot.tag.covers_messages(vacant, old(cview)@),
        old(view)@.contains(slot.tag.hist().thread_view(vacant)),
        TaggedSlot::<u64>::slots_vacant_but(prior.chunk_value().slot_values(), rest, core.slot_index(head) as usize),
        old(cview)@.contains(TaggedSlot::<u64>::vacancy_view(rest)),
        successor.loc() == prior.chunk_value().successor_location(),
        successor.hist().is_max_timestamp(empty),
        successor.hist().get_value(empty) == Some(ptr::null_mut::<Chunk<u64>>()),
        successor.get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
        old(pointer).id() == core.head_chunk_id(), *old(pointer).value() == chunk,
        core.head_counter().loc() == old(right).word().loc(),
        old(cursor).current_for(*old(right)), old(cursor).at(head), !old(cursor).position().pending,
        old(cursor).position().logical() == start,
        sees_latest(old(right).word(), old(cview)@, old(right).tip()),
        old(returner).id() == ring.constant().tail_owner, !old(returner)@.pending,
        old(cview)@.contains(old(returner)@.view),
    ensures
        final(cursor).position().logical() == old(cursor).position().logical(),
)]
unsafe fn the_allocated_and_linked_chunk_is_advanced(
    core: &Core<u64>,
    chunk: *mut Chunk<u64>,
    head: i64,
) {
    proof_decl! {
        let tracked (marker, claim, entered) = register(own_entry, cview@, core.head_counter().loc(), 0);
        let tracked (shared, mut writer, mut reader) = share::<Chunk<u64>, u8>(
            slot.tag, SlotRight::<u64, TaggedSlot<u64>>::link_test(), Some(marker), 1,
        );
        let tracked cell = slot.cell;
        let tracked lease;
        let tracked vac;
    }
    let growth = core.growing();
    if growth.is_none() {
        return;
    }
    let growing = growth.unwrap();
    let next = {
        proof_with! { Tracked(ring), Tracked(&mut *take), Tracked(&mut *view), Tracked(&mut *tickets),
        Tracked(Some((&marker, &claim, credits.0))), Ghost(start) => (Tracked(lease), Tracked(vac)) }
        growing.allocate_chunk::<false>()
    };
    proof_decl! {
        let tracked (full, fresh_next, fresh_stamp, entry) = vac;
        assert(entry.word().loc() != prior.chunk_value().entry_location());
        let tracked ready = view.weaken(lease.initialized_at());
        let tracked mut successor = successor;
        let tracked mut entry = entry;
        lease.binds_pointer(next);
        let ghost before_link = view@;
        let tracked staged;
        let ghost published;
        let ghost written;
        successor.get_timestamp_monotonic(view@, before_link);
    }
    // SAFETY: The caller owns the vacant slot and `next` is the vacant chunk just acquired.
    unsafe {
        proof_with! { Tracked(&prior), Tracked(lease), Tracked(ready), Tracked(&mut successor), Tracked(&mut *view),
        Tracked(Some(&entry)), Tracked(Some((&marker, claim, credits.1))),
        Tracked(&shared), Tracked(&mut writer), Tracked(&cell), Ghost(empty), Ghost(vacant) =>
        (Tracked(staged), Ghost(published), Ghost(written)) }
        growing.link(chunk, next, head);
    }
    // SAFETY: The caller's lease matches the old chunk, which stays live through the advance.
    let old_chunk =
        verus_exec_expr! { unsafe { borrow_raw(chunk, Tracked(&prior), Tracked(&*cview)) } };
    // SAFETY: The sole consumer owns the slot at its head.
    let slot_word = unsafe { core.slot_at(old_chunk, head) };
    proof_decl! {
        let tracked observed;
        let ghost link_read;
        let ghost before_read = cview@;
    }
    let word = {
        proof_with! { Tracked(&shared), Tracked(&mut reader), Tracked(&mut *cview), Ghost(vacant) =>
        (Tracked(observed), Ghost(link_read)) }
        linked_handoff::acquire_boundary_link(slot_word)
    };
    if word == LINK {
        proof_decl! {
            let tracked (tag, publication, link, linked_claim) = observed.tracked_unwrap();
            assert(load_acquire(tag, before_read, cview@, word, link_read.timestamp, link_read.message_view));
            assert(link_read.timestamp == publication.receipt().timestamp);
            assert(cview@.contains(TaggedSlot::<u64>::vacancy_view(rest)));
            let ghost transfer;
            let tracked dropped;
            let tracked advanced;
            let tracked released_claim = acquire_claim(
                linked_claim.tracked_unwrap(), &marker, &publication, &link, *cview,
            );
            let tracked own_entry = retire(&marker, released_claim, entered, cview@, credits.2);
            agree(shared, &writer, &reader);
            assert(publication == published && tag == written);
            shared.constant().prior.covers_publication(
                tag, vacant, before_read, publication.marker(), link_read.timestamp,
                publication.receipt().message_view, cview@,
            );
        }
        // SAFETY: The sole consumer owns the cursor and the predecessor, whose slot at `head` acquired LINK.
        unsafe {
            proof_with! { Tracked(prior), Tracked(tag), Tracked(successor), Tracked(rest), Tracked(cell),
            Tracked(own_entry), Tracked(staged), Tracked(link), Tracked(&publication), Tracked(pointer),
            Tracked(right), Tracked(cursor), Tracked(&mut entry), Tracked(&mut *cview), Tracked(ring),
            Tracked(returner) => (Tracked(advanced), _, Ghost(transfer), Tracked(dropped)) }
            core.sc_advance_chunk(chunk, head);
        }
        proof_decl! {
            assert(advanced.binds(next));
            advanced.binds_pointer(*pointer.value());
            assert(*pointer.value() == next);
            assert(dropped.is_some() == transfer.is_none());
            assert(dropped matches Some(item) ==> item.value().installed_on(&prior.chunk_value()));
            assert(transfer matches Some((_, returned))
                ==> returned.lease.value().same_cells(&prior.chunk_value()));
        }
    } else {
        proof_decl! {
            written.get_timestamp_loc(shared.constant().prior, before_read);
            written.get_timestamp_loc(shared.constant().prior, cview@);
            assert(link_read.timestamp == vacant && link_read.timestamp < published.receipt().timestamp);
            assert(load_acquire(written, before_read, cview@, word, link_read.timestamp, link_read.message_view));
        }
    }
}
