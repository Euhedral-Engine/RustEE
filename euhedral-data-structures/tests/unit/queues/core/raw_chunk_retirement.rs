// verus: proven
use super::chunk::raw_owner::{ChunkLease, DetachedChunk};
use super::chunk::sealed::Sealed;
use super::chunk::successor::verus::{LinkHandoff, LinkPublication, StagedSuccessor};
use super::chunk::{Chunk, TaggedSlot};
use super::core::Core;
use super::core::assembly::HeadChunkPointsTo;
use super::sp_access::verus::{EntryRight, HeadCursor, HeadRight};
use super::verus::chunk_window::{RingInvariant, SideRight};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, load_relaxed, store_release};
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result => ensures result.slot_values().len() == len)]
fn the_matching_allocation_returns_to_the_box(len: usize) -> Box<Chunk<u64>> {
    proof_decl! {
        let tracked _entry;
        let tracked _seen;
        let tracked _slots;
        let tracked next;
        let tracked _next_view;
        let ghost _next_stamp;
        let tracked mut view;
        let tracked custody;
    }
    let boxed = {
        proof_with! { => (Tracked(_entry), Tracked(_seen), Tracked(_slots), Tracked(next), Tracked(_next_view), Ghost(_next_stamp)) }
        Chunk::<u64>::new(len)
    };
    let owner = {
        proof_with! { => Tracked(view) }
        DetachedChunk::from_box(boxed)
    };
    let pointer = {
        proof_with! { => Tracked(custody) }
        owner.into_raw_parts()
    };
    proof! { ThreadView::contains_refl(view@); }
    proof_decl! { let ghost read; }
    // SAFETY: No other owner has received the initial chunk.
    let (recovered, successor) = unsafe {
        proof_with! { Tracked(custody), Tracked(&next), Tracked(&mut view) => Ghost(read) }
        crate::queues::chunk::raw_owner::reclaim_chunk(pointer)
    };
    proof! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        assert(successor == ptr::null_mut::<Chunk<u64>>());
    }
    recovered
}

#[verus_verify]
#[verus_spec(
    with Tracked(predecessor): Tracked<ChunkLease<u64>>,
        Tracked(tag): Tracked<AtomicPointsTo<u8>>,
        Tracked(next): Tracked<AtomicPointsTo<*mut Chunk<u64>>>,
        Tracked(rest): Tracked<<TaggedSlot<u64> as Sealed>::Initialization>,
        Tracked(cell): Tracked<<TaggedSlot<u64> as Sealed>::LinkCell>,
        Tracked(own_entry): Tracked<EntryRight>,
        Tracked(staged): Tracked<StagedSuccessor<u64, TaggedSlot<u64>>>,
        Tracked(link): Tracked<LinkHandoff<Chunk<u64>>>,
        Tracked(publication): Tracked<&LinkPublication<Chunk<u64>, u8>>,
        Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<u64>>>,
        Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(entry): Tracked<&mut EntryRight>, Tracked(seen): Tracked<&mut ViewSeen>,
        Tracked(ring): Tracked<&RingInvariant<Chunk<u64>>>, Tracked(returner): Tracked<&mut SideRight>
    requires
        core.growing_handoff_ready(chunk, head, predecessor, tag, next, rest, cell, own_entry,
            staged, link, *publication, *old(pointer), *old(right), *old(cursor), *old(entry), old(seen)@, *ring, *old(returner)),
        core.growing_recycler().max_spec() == 1,
        old(returner)@.position == 0, old(returner)@.peer_position == 0,
        !old(entry).initial_entered(),
    ensures final(returner)@.position == 1,
)]
unsafe fn the_first_return_stages_the_predecessor_in_the_capacity_one_recycler(
    core: &Core<u64>,
    chunk: *mut Chunk<u64>,
    head: i64,
) {
    proof_decl! {
        let ghost original = predecessor.chunk_value();
        let ghost before = seen@;
        let ghost prior_entry = *entry;
        let ghost events;
        let ghost transfer;
        let tracked dropped;
    }
    // SAFETY: The caller supplies the sole consumer's predecessor and vacant remainder.
    unsafe {
        proof_with! { Tracked(predecessor), Tracked(tag), Tracked(next), Tracked(rest), Tracked(cell), Tracked(own_entry),
        Tracked(staged), Tracked(link),
        Tracked(publication), Tracked(pointer), Tracked(right), Tracked(cursor), Tracked(entry),
        Tracked(seen), Tracked(ring), Tracked(returner) => (_, Ghost(events), Ghost(transfer), Tracked(dropped)) }
        core.sc_advance_chunk(chunk, head);
    }
    proof_decl! {
        assert(dropped.is_none());
        assert(transfer matches Some((ticket, lease)) && ticket == 0
            && lease.lease.value().same_cells(&original) && lease.lease.value().recycle_ready() && lease.lease.pointer().addr() != 0
            && ring.constant().index(ticket) < ring.constant().cells.len()
            && lease.loc() == ring.constant().cells[ring.constant().index(ticket) as int]);
        assert(events.followed.before() == before);
        assert(events.entry.read.order == Ordering::Relaxed);
        assert(events.entry.read.timestamp == prior_entry.reset());
        assert(load_relaxed(prior_entry.word(), events.boundary.floor().seen, events.entry.after_read,
            false, events.entry.read.timestamp, events.entry.read.message_view));
        assert(entry.entry().unwrap().floor == events.boundary.floor());
        assert(events.entry.write matches Some(write) && write.timestamp == entry.latest()
            && write.order == Ordering::Release && write.timestamp > prior_entry.reset()
            && store_release(prior_entry.word(), entry.word(), events.entry.after_read, events.after_entry,
                true, write.timestamp, write.message_view));
        assert(seen@.contains(events.after_entry));
    }
}
