// verus: proven
//! Assembly of owned chunks and their recycler.

mod indexing;
mod recycling;
mod retirement;
pub(in crate::queues) mod vacancy;

#[cfg(verus_keep_ghost)]
use self::vacancy::packet::{fresh_vacant_chunk, vacant_chunk};
use super::boxed_storage::VacantChunk;
use super::{ChunkEntry, ChunkNext, Ring, SlotStorage, TaggedSlot, ring_length};
use std::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use std::ptr;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryRight, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::capacity_fits;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{PayloadPredicate, PayloadView, RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

#[verus_verify]
pub(crate) struct Chunk<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(crate) slots: Box<[S]>,
    /// The chunk that continues this one; set before the `LINK` slot is published.
    pub(in crate::queues) next: ChunkNext<Chunk<T, S>>,
    /// False while a single-producer successor awaits consumer entry.
    pub(in crate::queues) consumer_entered: ChunkEntry,
    #[allow(dead_code, reason = "the exclusive terminal packet is erased")]
    terminal: Tracked<Option<(S::Terminal, ViewSeen)>>,
    #[allow(dead_code, reason = "the recycler's vacancy packet is erased")]
    recycled: Tracked<Option<ViewAt<VacantChunk<T, S>>>>,
    _marker: PhantomData<T>,
}

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(in crate::queues) closed spec fn slot_values(&self) -> Seq<S> { self.slots@ }

    /// The item of every publication left in the terminal packet, by ticket.
    pub(in crate::queues) closed spec fn terminal_items(&self) -> Map<int, S::Item> {
        match self.terminal@ {
            Some((state, view)) => S::items(state),
            None => Map::empty(),
        }
    }

    /// A boxed slice never holds more slots than a `usize` counts.
    #[inline(always)]
    pub(in crate::queues) fn slot_count_fits(&self)
        ensures self.slot_values().len() <= usize::MAX,
        opens_invariants none
        no_unwind
    {
        let _count = self.slots.len();
    }

    pub(in crate::queues) closed spec fn recycle_view(&self) -> Option<ThreadView> {
        match self.recycled@ {
            Some(sealed) => Some(sealed.thread_view()),
            None => None,
        }
    }

    pub(in crate::queues) closed spec fn terminal_empty(&self) -> bool {
        self.terminal@.is_none()
    }

    pub(in crate::queues) closed spec fn terminal_ready(&self) -> bool {
        &&& self.slot_values().len() <= usize::MAX
        &&& self.terminal@ matches Some((state, view)) && S::suffix(self.slot_values(), state, 0, view@)
    }


    pub(in crate::queues) closed spec fn successor_location(&self) -> CellId { self.next.loc() }

    pub(in crate::queues) closed spec fn entry_location(&self) -> CellId { self.consumer_entered.loc() }
}

impl<T> Chunk<T, TaggedSlot<T>> {
    pub(in crate::queues) closed spec fn physical_slot(&self, index: int) -> (CellId, CellId) {
        (self.slots@[index].value.id(), self.slots@[index].state.loc())
    }
}

}

#[verus_verify]
impl<T, S: SlotStorage<T>> Chunk<T, S> {
    #[inline(always)]
    #[verus_spec(result =>
        ensures result.loc() == self.successor_location(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn successor(&self) -> &ChunkNext<Self> {
        &self.next
    }

    #[inline(always)]
    #[verus_spec(marker =>
        ensures marker.loc() == self.entry_location(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn entry_marker(&self) -> &ChunkEntry {
        &self.consumer_entered
    }

    #[verus_spec(result =>
        with -> entered: (
            Tracked<EntryRight>, Tracked<ViewSeen>, Tracked<S::Initialization>,
            Tracked<AtomicPointsTo<*mut Self>>, Tracked<ViewSeen>, Ghost<nat>,
        )
        ensures
            (*result).slot_values().len() == len,
            result.terminal_empty(), result.recycle_view().is_none(),
            (*result).successor_location() == entered.3@.loc(),
            entered.3@.hist().is_singleton(entered.5@, (ptr::null_mut::<Self>(), entered.4@@)),
            entered.3@.get_timestamp(entered.4@@) == Some(entered.5@),
            S::slots_initialized((*result).slot_values(), entered.2@),
            (*result).entry_location() == entered.0@.word().loc(),
            entered.0@.valid(),
            entered.0@.start() == 0,
            entered.0@.owner().is_none(),
            entered.0@.entry().is_none(),
            entered.0@.initial_entered(),
            entered.0@.reset_seen() == entered.1@@,
    )]
    pub(in crate::queues) fn new(len: usize) -> Box<Self> {
        proof_decl! {
            let tracked mut tickets = None;
            let tracked next_points;
            let tracked next_view;
            let ghost next_stamp;
            let tracked entry;
            let tracked seen;
            let tracked initialization;
        }
        let slots = {
            proof_with! { => Tracked(initialization) }
            super::empty_slots::boxed_empty::<S>(len)
        };
        let first = {
            proof_with! { Tracked(&mut tickets), Ghost(0) => (Tracked(next_points), Tracked(next_view), Ghost(next_stamp), Tracked(entry), Tracked(seen)) }
            Self::assemble(slots, true)
        };
        proof_with! { |= (Tracked(entry), Tracked(seen), Tracked(initialization), Tracked(next_points), Tracked(next_view), Ghost(next_stamp)) }
        first
    }

    /// A fresh chunk whose entry marker starts entered or, with the producer's tickets, staged
    /// for the producer that owns `head`. Every slot is vacant at the returned view.
    #[verus_spec(result =>
        with Tracked(tickets): Tracked<&mut Option<ProducerTickets>>, Ghost(start): Ghost<int>
            -> fresh: (Tracked<VacantChunk<T, S>>, Tracked<ViewSeen>)
        requires if entered { old(tickets).is_none() } else {
            old(tickets).is_some() && old(tickets).unwrap().ready_to_stage(start)
        },
        ensures
            (*result).slot_values().len() == len,
            result.terminal_empty(), result.recycle_view().is_none(),
            vacant_chunk(*result, fresh.0@, fresh.1@@),
            fresh.0@.3.initial_entered() == entered,
            fresh.0@.3.start() == start,
            fresh.0@.3.entry().is_none(),
            if entered {
                &&& *final(tickets) == *old(tickets)
                &&& fresh.0@.3.owner().is_none()
            } else {
                &&& final(tickets).is_some()
                &&& final(tickets).unwrap().staged(old(tickets).unwrap(), fresh.0@.3.activation())
                &&& fresh.0@.3.owner() == Some(old(tickets).unwrap().positions().head)
            },
    )]
    // Keep fresh allocation out of the inline budget for pooled offers.
    #[inline(never)]
    pub(in crate::queues) fn with_consumer_entry(len: usize, entered: bool) -> Box<Self> {
        proof_decl! {
            let tracked initialization;
            let tracked next_points;
            let tracked next_view;
            let ghost next_stamp;
            let tracked entry;
            let tracked entry_view;
        }
        let slots = {
            proof_with! { => Tracked(initialization) }
            super::empty_slots::boxed_empty::<S>(len)
        };
        let chunk = {
            proof_with! { Tracked(tickets), Ghost(start) => (Tracked(next_points), Tracked(next_view), Ghost(next_stamp), Tracked(entry), Tracked(entry_view)) }
            Self::assemble(slots, entered)
        };
        proof_decl! {
            let tracked init_view = S::vacancy_seen(&initialization);
            let tracked view = init_view.join(next_view).join(entry_view);
            let tracked packet = (initialization, next_points, Ghost(next_stamp), entry);
            ThreadView::join_contains(init_view@, next_view@);
            ThreadView::join_contains(init_view@.join(next_view@), entry_view@);
            ThreadView::contains_trans(view@, init_view@.join(next_view@), init_view@);
            ThreadView::contains_trans(view@, init_view@.join(next_view@), next_view@);
            fresh_vacant_chunk(*chunk, packet, view@, next_view@);
        }
        proof_with! { |= (Tracked(packet), Tracked(view)) }
        chunk
    }

    #[verus_spec(result =>
        with Tracked(tickets): Tracked<&mut Option<ProducerTickets>>, Ghost(start): Ghost<int>
            -> initial: (
                Tracked<AtomicPointsTo<*mut Self>>, Tracked<ViewSeen>, Ghost<nat>,
                Tracked<EntryRight>, Tracked<ViewSeen>
            )
        requires if entered { old(tickets).is_none() } else {
            old(tickets).is_some() && old(tickets).unwrap().ready_to_stage(start)
        },
        ensures
            (*result).slot_values() == slots@,
            result.terminal_empty(), result.recycle_view().is_none(),
            (*result).successor_location() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (ptr::null_mut::<Self>(), initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
            (*result).entry_location() == initial.3@.word().loc(),
            initial.3@.valid(),
            initial.3@.initial_entered() == entered,
            initial.3@.start() == start,
            initial.3@.reset_seen() == initial.4@@,
            initial.3@.word().get_timestamp(initial.4@@) == Some(initial.3@.reset()),
            initial.3@.entry().is_none(),
            if entered {
                &&& *final(tickets) == *old(tickets)
                &&& initial.3@.owner().is_none()
            } else {
                &&& final(tickets).is_some()
                &&& final(tickets).unwrap().staged(old(tickets).unwrap(), initial.3@.activation())
                &&& initial.3@.owner() == Some(old(tickets).unwrap().positions().head)
            },
    )]
    pub(in crate::queues) fn assemble(slots: Box<[S]>, entered: bool) -> Box<Self> {
        proof_decl! {
            let tracked next_points;
            let tracked next_view;
            let ghost next_stamp;
            let tracked entry;
            let tracked entry_view;
        }
        let next = {
            proof_with! { => (Tracked(next_points), Tracked(next_view), Ghost(next_stamp)) }
            ChunkNext::new()
        };
        let consumer_entered = {
            proof_with! { Tracked(tickets), Ghost(start) => (Tracked(entry), Tracked(entry_view)) }
            ChunkEntry::new(entered)
        };
        proof_with! { |= (Tracked(next_points), Tracked(next_view), Ghost(next_stamp), Tracked(entry), Tracked(entry_view)) }
        Box::new(Self {
            slots,
            next,
            consumer_entered,
            terminal: verus_exec_expr! { Tracked(None) },
            recycled: verus_exec_expr! { Tracked(None) },
            _marker: PhantomData,
        })
    }
}

/// Retired chunks waiting to be reused: a wait-free single-producer single-consumer ring of chunk pointers
/// (`ChunkAllocator` upstream).
///
/// The consumer of the queue retires chunks into it ([`push`](Self::push)) and the producer that grows the queue takes
/// them out ([`pop`](Self::pop)); each side is one thread at a time (a multi-consumer queue serializes its consumers,
/// and a multi-producer queue lets one resizing producer at a time allocate), and the hand-over between threads
/// carries the ring's indexes with it. Neither side waits or takes a lock: a full ring frees the chunk, an empty one
/// allocates a fresh chunk.
///
/// The internal ring capacity is rounded up to a power of two so indexing uses a bitmask instead of
/// integer division, while `max` remains the logical occupancy cap.
#[verus_verify]
pub(crate) struct ChunkPool<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) max: usize,
    pub(super) ring_mask: usize,
    /// The ring, in an allocation of its own (as upstream's allocator is its own queue), so that its padded indexes
    /// do not widen the queue's shared block.
    pub(super) ring: Box<Ring<Chunk<T, S>>>,
}

verus! {

impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    pub(in crate::queues) closed spec fn ring_matches(&self, invariant: RingInvariant<Chunk<T, S>>) -> bool {
        self.ring.matches(invariant.constant(), self.max, self.ring_mask)
    }

    pub(super) proof fn ring_matches_parts(&self, invariant: RingInvariant<Chunk<T, S>>)
        ensures
            self.ring_matches(invariant) == self.ring.matches(invariant.constant(), self.max, self.ring_mask),
            self.max_spec() == self.max,
    {}

    pub(in crate::queues) closed spec fn max_spec(&self) -> usize { self.max }

    /// The most retired chunks the pool keeps.
    #[inline]
    pub(in crate::queues) fn max(&self) -> (max: usize)
        ensures max == self.max_spec(),
    {
        self.max
    }

    pub(in crate::queues) closed spec fn rounded_len(&self) -> nat { self.ring.cells@.len() }
}

}

#[verus_verify]
impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    #[verus_spec(pool =>
        with Ghost(accepts): Ghost<PayloadPredicate<Chunk<T, S>>>,
            Ghost(required_view): Ghost<PayloadView<Chunk<T, S>>>, Ghost(namespace): Ghost<int>
            -> initialized: Tracked<(RingInvariant<Chunk<T, S>>, SideRight, SideRight, ViewSeen)>
        requires capacity_fits(max),
        ensures
            pool.max_spec() == max,
            pool.ring_matches(initialized@.0),
            initialized@.0.constant().accepts == accepts,
            initialized@.0.constant().required_view == required_view,
            initialized@.0.namespace() == namespace,
            initialized@.0.constant().head_owner == initialized@.1.id(),
            initialized@.0.constant().tail_owner == initialized@.2.id(),
            initialized@.1.id() != initialized@.2.id(),
            initialized@.1@.allocating, !initialized@.2@.allocating,
            initialized@.1@.peer_position == 0,
            initialized@.1@.position == 0,
            initialized@.2@.position == 0,
            initialized@.2@.peer_position == 0,
            !initialized@.1@.pending,
            !initialized@.2@.pending,
            initialized@.1@.view == initialized@.3@,
            initialized@.2@.view == initialized@.3@,
            max == 0 ==> pool.rounded_len() == 0,
            max > 0 ==> max <= pool.rounded_len(),
    )]
    pub(in crate::queues) fn new(max: usize) -> Self {
        let ring_len = ring_length(max).expect("max pooled chunks exceeds power-of-two capacity");
        proof_decl! { let tracked initialized; }
        let ring = {
            proof_with! { Ghost(max), Ghost(accepts), Ghost(required_view), Ghost(namespace) => Tracked(initialized) }
            Ring::new(ring_len)
        };
        proof_with! { |= Tracked(initialized) }
        Self {
            max,
            ring_mask: ring_len.saturating_sub(1),
            ring: Box::new(ring),
        }
    }
}
