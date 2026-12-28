// verus: proven
//! The last owner recovers each remaining allocation from the consumer cursor.

use super::ConsumerState;
use crate::queues::chunk::raw_owner::reclaim_chunk;
use crate::queues::chunk::{Chunk, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::PointsTo;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::{_VERUS_VERIFIED_reclaim_chunk, ChunkLease};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl<T, S: SlotStorage<T>> ConsumerState<Chunk<T, S>> {
    pub(in crate::queues) open spec fn cursor_at(
        order: Seq<*mut Chunk<T, S>>, index: int,
    ) -> *mut Chunk<T, S> {
        if index < order.len() { order[index] } else { ptr::null_mut() }
    }

    pub(in crate::queues) open spec fn remaining_chain(
        order: Seq<*mut Chunk<T, S>>, index: int,
        links: Map<int, (ChunkLease<T, S>, AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>)>,
        seen: ThreadView,
    ) -> bool {
        &&& 0 <= index <= order.len()
        &&& forall |i: int| #[trigger] links.contains_key(i) <==> index <= i < order.len()
        &&& forall |i: int| index <= i < order.len() ==> {
            let (lease, next, stamp) = #[trigger] links[i];
            &&& lease.binds(order[i])
            &&& seen.contains(lease.initialized_at())
            &&& next.loc() == lease.chunk_value().successor_location()
            &&& next.hist().is_max_timestamp(stamp@)
            &&& next.hist().value(stamp@) == Self::cursor_at(order, i + 1)
            &&& next.get_timestamp(seen) matches Some(t) && stamp@ <= t
        }
    }

    /// Two recoveries cannot refer to the same allocation's successor cell.
    proof fn separate_successors(
        tracked word: &mut AtomicPointsTo<*mut Chunk<T, S>>,
        tracked rest: &Map<int, (ChunkLease<T, S>, AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>)>,
    )
        ensures
            *final(word) == *old(word),
            forall |i: int| rest.contains_key(i) ==> final(word).loc() != #[trigger] rest[i].1.loc(),
    {
        if exists |i: int| rest.contains_key(i) && word.loc() == #[trigger] rest[i].1.loc() {
            let i = choose |i: int| rest.contains_key(i) && word.loc() == #[trigger] rest[i].1.loc();
            word.disjoint(&rest.tracked_borrow(i).1);
            assert(false);
        }
    }

    proof fn cursor_is_live(
        order: Seq<*mut Chunk<T, S>>, index: int,
        links: Map<int, (ChunkLease<T, S>, AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>)>,
        seen: ThreadView,
    )
        requires Self::remaining_chain(order, index, links, seen),
        ensures (Self::cursor_at(order, index).addr() != 0) == (index < order.len()),
    {
        if index < order.len() {
            links[index].0.binds_pointer(order[index]);
        }
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> ConsumerState<Chunk<T, S>> {
    /// Recovers the remaining boxes in successor order.
    ///
    /// # Safety
    /// The last owner must hold the head cursor and every allocation in the remaining
    /// chain. All earlier users must have finished and their writes must be visible.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the verified traversal returns an erased record of its reads"
    )]
    #[verus_spec(
        with Tracked(head): Tracked<PointsTo<*mut Chunk<T, S>>>,
            Ghost(order): Ghost<Seq<*mut Chunk<T, S>>>,
            Tracked(owned): Tracked<Map<int, (ChunkLease<T, S>, AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>)>>,
            Tracked(packets): Tracked<Map<int, (S::Terminal, ViewSeen)>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> reads: Ghost<Seq<(*mut Chunk<T, S>, *mut Chunk<T, S>, LoadData, Chunk<T, S>, Chunk<T, S>)>>
        requires
            head.id() == self.head_chunk_id(),
            *head.value() == Self::cursor_at(order, 0),
            Self::remaining_chain(order, 0, owned, old(view)@),
            packets.dom() == owned.dom(),
            forall |i: int| 0 <= i < order.len() ==> {
                let recovered = #[trigger] owned[i].0.chunk_value();
                &&& recovered.terminal_empty()
                &&& recovered.slot_values().len() <= usize::MAX
                &&& old(view)@.contains(packets[i].1@)
                &&& S::suffix(recovered.slot_values(), packets[i].0, 0, packets[i].1@)
            },
        ensures
            final(view)@.contains(old(view)@),
            reads@.len() == order.len(),
            forall |i: int| 0 <= i < order.len() ==> {
                let (current, next, read, recovered, ready) = #[trigger] reads@[i];
                &&& current == order[i]
                &&& next == Self::cursor_at(order, i + 1)
                &&& read.timestamp == owned[i].2@
                &&& read.order == Ordering::Relaxed
                &&& recovered == owned[i].0.chunk_value()
                &&& ready.terminal_ready()
                &&& ready.terminal_items() == S::items(packets[i].0)
                &&& ready.slot_values() == recovered.slot_values()
                &&& ready.successor_location() == recovered.successor_location()
                &&& ready.entry_location() == recovered.entry_location()
                &&& forall |j: int| i < j < order.len() ==>
                    recovered.successor_location() != #[trigger] owned[j].0.chunk_value().successor_location()
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn reclaim_remaining(&self) {
        proof_decl! {
            let ghost mut reads = Seq::<(*mut Chunk<T, S>, *mut Chunk<T, S>, LoadData, Chunk<T, S>, Chunk<T, S>)>::empty();
            let ghost mut index = 0int;
            let tracked mut links = owned;
            let tracked mut uninstalled = packets;
            ThreadView::contains_refl(view@);
            Self::cursor_is_live(order, index, links, view@);
        }
        // SAFETY: The exclusive destructor owns the consumer cursor.
        let mut chunk = unsafe {
            proof_with! { Tracked(&head) }
            self.read_chunk()
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                Self::remaining_chain(order, index, links, view@),
                chunk == Self::cursor_at(order, index),
                (chunk.addr() != 0) == (index < order.len()),
                view@.contains(old(view)@),
                reads.len() == index,
                uninstalled.dom() == links.dom(),
                forall |i: int| index <= i < order.len() ==> {
                    let original = #[trigger] owned[i].0.chunk_value();
                    &&& original.terminal_empty()
                    &&& original.slot_values().len() <= usize::MAX
                    &&& old(view)@.contains(packets[i].1@)
                    &&& S::suffix(original.slot_values(), packets[i].0, 0, packets[i].1@)
                },
                forall |i: int| index <= i < order.len() ==> #[trigger] uninstalled[i] == packets[i],
                forall |i: int| index <= i < order.len() ==> #[trigger] links[i] == owned[i],
                forall |i: int| 0 <= i < index ==> {
                    let (current, next, read, recovered, ready) = #[trigger] reads[i];
                    &&& current == order[i]
                    &&& next == Self::cursor_at(order, i + 1)
                    &&& read.timestamp == owned[i].2@
                    &&& read.order == Ordering::Relaxed
                    &&& recovered == owned[i].0.chunk_value()
                    &&& ready.terminal_ready()
                    &&& ready.terminal_items() == S::items(packets[i].0)
                    &&& ready.slot_values() == recovered.slot_values()
                    &&& ready.successor_location() == recovered.successor_location()
                    &&& ready.entry_location() == recovered.entry_location()
                    &&& forall |j: int| i < j < order.len() ==>
                        recovered.successor_location() != #[trigger] owned[j].0.chunk_value().successor_location()
                },
            decreases order.len() - index
        ))]
        while chunk.addr() != 0 {
            proof_decl! {
                let ghost previous = links;
                let ghost before = view@;
                let ghost read;
                let tracked (lease, mut word, stamp) = links.tracked_remove(index);
                Self::separate_successors(&mut word, &links);
            }
            // SAFETY: The chain transfers this allocation exactly once, with no remaining borrowers.
            let (mut recovered, next) = unsafe {
                proof_with! { Tracked(lease), Tracked(&word), Tracked(&mut *view) => Ghost(read) }
                reclaim_chunk(chunk)
            };
            proof_decl! {
                broadcast use group_view_history;
                assert(word.hist().contains_timestamp(read.timestamp));
                assert(read.timestamp == stamp@);
                assert(next == Self::cursor_at(order, index + 1));
                assert forall |j: int| index < j < order.len() implies
                    recovered.successor_location() != #[trigger] owned[j].0.chunk_value().successor_location()
                by {
                    assert(links[j] == previous[j]);
                    assert(word.loc() != links[j].1.loc());
                };
                let ghost original = *recovered;
                assert(uninstalled[index] == packets[index]);
                let tracked (terminal, synchronized) = uninstalled.tracked_remove(index);
                assert(uninstalled.dom() =~= links.dom());
                assert(original == owned[index].0.chunk_value());
                ThreadView::contains_trans(view@, before, old(view)@);
                ThreadView::contains_trans(view@, old(view)@, synchronized@);
            }
            verus_exec_expr! { recovered.install_terminal(Tracked(terminal), Tracked(synchronized)) };
            proof_decl! {
                reads = reads.push((chunk, next, read, original, *recovered));
                index = index + 1;
                ThreadView::contains_trans(view@, before, old(view)@);
                assert forall |i: int| index <= i < order.len() implies {
                    let (rest, successor, latest) = #[trigger] links[i];
                    &&& view@.contains(rest.initialized_at())
                    &&& successor.get_timestamp(view@) matches Some(t) && latest@ <= t
                } by {
                    assert(links[i] == previous[i]);
                    ThreadView::contains_trans(view@, before, links[i].0.initialized_at());
                    links[i].1.get_timestamp_monotonic(view@, before);
                };
                Self::cursor_is_live(order, index, links, view@);
            }
            chunk = next;
        }
        proof_with! { |= Ghost(reads) }
        ()
    }
}
