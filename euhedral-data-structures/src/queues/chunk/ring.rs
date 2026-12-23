// verus: proven
//! The single-returner, single-allocator reuse ring.

use super::boxed_storage::box_recycler_cells;
use super::reuse::{cell_index, has_room, observed_count};
use super::{Cell, Cursor};
use crate::atomics::padding::{CachePadded, padded_get};
use crate::box_lease;
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use crate::cleanup::drop_value;
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use crate::collections::vec_support::{vec_push_reserved, vec_with_capacity};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_history::CursorHistory;
#[cfg(verus_keep_ghost)]
use core::ptr;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
#[cfg(verus_keep_ghost)]
use crate::box_lease::BoxLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_history::{CountSamples, CursorObservation};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{counter, wrapping_distance, wrapping_successor};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{
    CellParts, IdleRights, PayloadPredicate, PayloadView, PhysicalCell, RingInvariant, RingKey,
    SampleFrom, SideRight, Window, initial_cells, open_empty_ring,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use group_thread_view_axioms;

pub(super) struct Ring<T> {
    /// The next cell the allocating side can take.
    pub(super) head: CachePadded<Cursor>,
    /// The next cell the returning side can stage.
    pub(super) tail: CachePadded<Cursor>,
    pub(super) cells: Box<[Cell<T>]>,
}

impl<T> Ring<T> {
    pub(super) closed spec fn matches(&self, key: RingKey<T>, max: usize, mask: usize) -> bool {
        &&& key.layout()
        &&& key.head == padded_inner(self.head).loc()
        &&& key.tail == padded_inner(self.tail).loc()
        &&& key.max == max
        &&& key.mask == mask
        &&& key.cells.len() == self.cells@.len()
        &&& forall|i: int| 0 <= i < self.cells@.len() ==> #[trigger] self.cells@[i].loc() == key.cells[i]
    }

    pub(super) proof fn matched_cell(&self, key: RingKey<T>, max: usize, mask: usize, ticket: int)
        requires self.matches(key, max, mask), key.index(ticket) < key.cells.len(),
        ensures
            key.mask == mask,
            key.index(ticket) < self.cells@.len(),
            self.cells@[key.index(ticket) as int].loc() == key.cells[key.index(ticket) as int],
    {}

}

spec fn initialized_cells<T>(cells: Seq<Cell<T>>, parts: Map<usize, CellParts<T>>, view: ThreadView) -> bool {
    &&& forall|index: usize| #[trigger] parts.contains_key(index) <==> index < cells.len()
    &&& forall|index: usize| index < cells.len() ==> {
        let (point, last) = #[trigger] parts[index];
        &&& point.loc() == cells[index as int].loc()
        &&& point.hist().is_singleton(last@.0, (ptr::null_mut::<T>(), last@.1))
        &&& point.get_timestamp(last@.1) == Some(last@.0)
        &&& view.contains(last@.1)
    }
}

}

#[verus_verify]
impl<T> Ring<T> {
    #[verus_spec(result =>
        with Ghost(max): Ghost<usize>, Ghost(accepts): Ghost<PayloadPredicate<T>>,
            Ghost(required_view): Ghost<PayloadView<T>>, Ghost(namespace): Ghost<int>
            -> ready: Tracked<(RingInvariant<T>, SideRight, SideRight, ViewSeen)>
        requires
            if max == 0 { length == 0 } else {
                &&& max <= length
                &&& exists|shift: nat| shift < usize::BITS && length == #[trigger] pow2(shift)
            },
        ensures
            result.matches(ready@.0.constant(), max, length.saturating_sub(1)),
            result.cells@.len() == length,
            ready@.0.constant().max == max,
            ready@.0.constant().mask == length.saturating_sub(1),
            ready@.0.namespace() == namespace,
            ready@.0.constant().accepts == accepts,
            ready@.0.constant().required_view == required_view,
            ready@.0.constant().head_owner == ready@.1.id(),
            ready@.0.constant().tail_owner == ready@.2.id(),
            ready@.1.id() != ready@.2.id(),
            ready@.1@.allocating, !ready@.2@.allocating,
            ready@.1@.position == 0, ready@.2@.position == 0,
            ready@.1@.peer_position == 0,
            ready@.2@.peer_position == 0,
            !ready@.1@.pending, !ready@.2@.pending,
            ready@.1@.view == ready@.3@, ready@.2@.view == ready@.3@,
    )]
    pub(super) fn new(length: usize) -> Self {
        proof_decl! {
            let tracked head_point;
            let tracked tail_point;
            let tracked head_view;
            let tracked tail_view;
            let ghost head_stamp;
            let ghost tail_stamp;
            let tracked allocated;
        }
        let head = {
            proof_with! { => (Tracked(head_point), Tracked(head_view), Ghost(head_stamp)) }
            Cursor::new(0)
        };
        let tail = {
            proof_with! { => (Tracked(tail_point), Tracked(tail_view), Ghost(tail_stamp)) }
            Cursor::new(0)
        };
        let cells = {
            proof_with! { => Tracked(allocated) }
            Self::allocate_cells(length)
        };
        let boxed = box_recycler_cells(cells);
        let ring = Self {
            head: CachePadded::new(head),
            tail: CachePadded::new(tail),
            cells: boxed,
        };
        proof_decl! {
            let tracked ready;
        }
        verus_exec_expr! { proof {
            let tracked (parts, cell_view) = allocated;
            let tracked h = CursorHistory::initial(head_point, head_stamp, head_view@);
            let tracked t = CursorHistory::initial(tail_point, tail_stamp, tail_view@);
            let tracked view = head_view.join(tail_view).join(cell_view);
            let shift = if max == 0 { 0nat } else { choose|s: nat| s < usize::BITS && length == pow2(s) };
            let key = RingKey {
                head: head.loc(), tail: tail.loc(), head_owner: arbitrary(), tail_owner: arbitrary(),
                cells: Seq::new(length as nat, |i: int| boxed@[i].loc()),
                max, mask: length.saturating_sub(1), shift, accepts, required_view,
            };
            assert(key.cells.len() == length);
            if max == 0 {
                assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
                assert(key.mask == 0);
            } else {
                assert(length == pow2(shift));
                assert(key.mask == length - 1);
            }
            assert(key.layout());
            assert forall|i: usize| i < key.cells.len() implies {
                let (point, last) = #[trigger] parts[i];
                &&& PhysicalCell { point, last }.valid(key.cells[i as int])
                &&& view@.contains(last@.1)
            } by {
                assert(cells@[i as int] == boxed@[i as int]);
                let (point, last) = parts[i];
                assert(point.hist().is_max_timestamp(last@.0));
            };
            assert(initial_cells(key, parts, view@));
            let tracked (invariant, taker, returner) = open_empty_ring(key, h, t, parts, view@, namespace);
            assert(ring.matches(invariant.constant(), max, length.saturating_sub(1)));
            ready = (invariant, taker, returner, view);
        } }
        proof_with! { |= Tracked(ready) }
        ring
    }

    #[verus_spec(result =>
        with -> parts: Tracked<(Map<usize, CellParts<T>>, ViewSeen)>
        ensures result@.len() == length, initialized_cells(result@, parts@.0, parts@.1@),
    )]
    fn allocate_cells(length: usize) -> Vec<Cell<T>> {
        let mut cells = vec_with_capacity(length);
        let mut index = 0;
        proof_decl! {
            let tracked mut parts = Map::tracked_empty();
            let tracked mut view = ViewSeen::new();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant index <= length, cells@.len() == index, allocated_capacity(cells) >= length,
                initialized_cells(cells@, parts, view@),
            decreases length - index
        ))]
        while index < length {
            proof_decl! {
                let ghost previous_cells = cells@;
                let ghost previous_parts = parts;
                let ghost previous_view = view@;
                let tracked point;
                let tracked ready;
                let ghost stamp;
            }
            let cell = {
                proof_with! { => (Tracked(point), Tracked(ready), Ghost(stamp)) }
                Cell::new()
            };
            vec_push_reserved(&mut cells, cell);
            verus_exec_expr! { proof {
                let ghost fresh = ready@;
                parts.tracked_insert(index, (point, Ghost((stamp, fresh))));
                view = view.join(ready);
                assert forall|i: usize| i < cells@.len() implies {
                    let (point, last) = #[trigger] parts[i];
                    &&& point.loc() == cells@[i as int].loc()
                    &&& point.hist().is_singleton(last@.0, (ptr::null_mut::<T>(), last@.1))
                    &&& point.get_timestamp(last@.1) == Some(last@.0)
                    &&& view@.contains(last@.1)
                } by {
                    if i != index {
                        assert(previous_parts[i] == parts[i]);
                        assert(previous_cells[i as int] == cells@[i as int]);
                        assert(previous_view.contains(parts[i].1@.1));
                    }
                };
            } }
            index += 1;
        }
        proof_with! { |= Tracked((parts, view)) }
        cells
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(idle): Tracked<IdleRights>, Ghost(mask): Ghost<usize> -> sampled: Ghost<CountSamples>
        requires
            self.matches(invariant.constant(), max, mask),
            (invariant.constant().observes_idle(idle, old(view)@)),
        ensures
            result <= max, result == sampled@.count(max),
            idle matches Some((head, tail)) ==> result == tail@.position - head@.position,
            sampled@.valid(max, invariant.constant().head, invariant.constant().tail),
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(super) fn len(&self, max: usize) -> usize {
        proof_decl! { let ghost first_tail; let ghost sampled; }
        let tail = {
            proof_with! { Tracked(invariant), Tracked(&mut *view), Ghost(false), Tracked(idle) => Ghost(first_tail) }
            padded_get(&self.tail).observe::<T>()
        };
        let count = {
            proof_with! { Tracked(invariant), Tracked(view), Tracked(idle), Ghost(mask), Ghost(first_tail) => Ghost(sampled) }
            self.len_from_tail_sample(max, tail)
        };
        proof_with! { |= Ghost(sampled) }
        count
    }

    #[inline]
    #[allow(
        clippy::manual_unwrap_or,
        clippy::manual_unwrap_or_default,
        reason = "the library specifications can open arbitrary invariants"
    )]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(idle): Tracked<IdleRights>, Ghost(mask): Ghost<usize>, Ghost(first_tail): Ghost<CursorObservation>
            -> sampled: Ghost<CountSamples>
        requires
            self.matches(invariant.constant(), max, mask),
            (invariant.constant().observes_idle(idle, old(view)@)),
            first_tail.location == invariant.constant().tail,
            first_tail.read.order == Ordering::Acquire,
            tail == counter(first_tail.position),
            idle matches Some((_, returner)) ==> first_tail.position == returner@.position,
        ensures
            result <= max, result == sampled@.count(max),
            idle matches Some((head, tail)) ==> result == tail@.position - head@.position,
            sampled@.first_tail == first_tail,
            sampled@.valid(max, invariant.constant().head, invariant.constant().tail),
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(super) fn len_from_tail_sample(&self, max: usize, tail: usize) -> usize {
        proof_decl! { let ghost head_sample; }
        let head = {
            proof_with! { Tracked(invariant), Tracked(&mut *view), Ghost(true), Tracked(idle) => Ghost(head_sample) }
            padded_get(&self.head).observe::<T>()
        };
        if let Some(count) = observed_count(max, tail, head) {
            verus_exec_expr! { proof {
                if let Some((taker, returner)) = idle {
                    wrapping_distance(taker@.position, returner@.position);
                }
            } }
            return {
                proof_with! { |= Ghost(CountSamples { first_tail, head: head_sample, retry_tail: None }) }
                count
            };
        }

        verus_exec_expr! { proof {
            if let Some((taker, returner)) = idle {
                wrapping_distance(taker@.position, returner@.position);
                assert(false);
            }
        } }
        // A pop can pass the first tail sample.
        proof_decl! { let ghost retry_tail; }
        let tail = {
            proof_with! { Tracked(invariant), Tracked(view), Ghost(false), Tracked(idle) => Ghost(retry_tail) }
            padded_get(&self.tail).observe::<T>()
        };
        let count = match observed_count(max, tail, head) {
            Some(count) => count,
            None => 0,
        };
        proof_with! { |= Ghost(CountSamples { first_tail, head: head_sample, retry_tail: Some(retry_tail) }) }
        count
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the staged occurrence"
    )]
    #[verus_spec(
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Ghost<Option<(int, CellLease<T>)>>, Tracked<Option<Dropped<Box<T>>>>)
        requires
            self.matches(invariant.constant(), max, mask),
            (invariant.constant().accepts)(*chunk),
            (invariant.constant().covers_payload(*chunk, old(view)@)),
            old(owner).id() == invariant.constant().tail_owner,
            !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position
                + if max > 0 && old(owner)@.position - final(owner)@.peer_position < max { 1int } else { 0int },
            out.0@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            old(owner)@.peer_position <= final(owner)@.peer_position,
            out.0@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& invariant.constant().index(ticket) < invariant.constant().cells.len()
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value() == *chunk
                &&& lease.lease.pointer().addr() != 0
            },
            out.1@.is_some() <==> out.0@.is_none(),
            out.1@ matches Some(item) ==> *item.value() == *chunk,
            final(view)@.contains(final(owner)@.view),
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(super) fn push(&self, max: usize, mask: usize, chunk: Box<T>) {
        proof_decl! { let ghost initial = view@; }
        if max == 0 {
            verus_exec_expr! { proof { ThreadView::contains_refl(view@); } }
            return {
                let _dropped = drop_value(chunk);
                proof_decl! { let tracked refused = Some(_dropped.get()); }
                proof_with! { |= (Ghost(None), Tracked(refused)) }
                ()
            };
        }
        let tail_cursor = padded_get(&self.tail);
        let tail = {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(SampleFrom::OwnTail) }
            tail_cursor.sample::<T>(Ordering::Relaxed)
        };
        let head = {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(SampleFrom::PeerHead) }
            padded_get(&self.head).sample::<T>(Ordering::Acquire)
        };
        if !has_room(max, tail, head) {
            verus_exec_expr! { proof { wrapping_distance(owner@.peer_position, owner@.position); } }
            return {
                let _dropped = drop_value(chunk);
                proof_decl! { let tracked refused = Some(_dropped.get()); }
                proof_with! { |= (Ghost(None), Tracked(refused)) }
                ()
            };
        }
        let index = cell_index(tail, mask);
        verus_exec_expr! { proof {
            wrapping_distance(owner@.peer_position, owner@.position);
            invariant.constant().index_in_range(owner@.position);
            assert(index == invariant.constant().index(owner@.position));
            assert(self.cells@[index as int].loc() == invariant.constant().cells[index as int]);
        } }
        let cell = &self.cells[index];
        proof_decl! { invariant.constant().keep_payload_view(*chunk, initial, view@); }
        let (raw, _lease, _ready) = box_lease::into_raw(chunk);
        proof_decl! { let ghost staged; let ghost ticket = owner@.position; }
        {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), _lease, _ready, Ghost(index) => Ghost(staged) }
            cell.stage(raw);
        }
        verus_exec_expr! { proof { wrapping_successor(owner@.position); } }
        {
            proof_with! { Tracked(invariant), Tracked(owner), Tracked(view), Ghost(false) }
            tail_cursor.publish::<T>(tail.wrapping_add(1));
        }
        proof_with! { |= (Ghost(Some((ticket, staged))), Tracked(None)) }
        ()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> transfer: Ghost<Option<(int, CellLease<T>)>>
        requires
            self.matches(invariant.constant(), max, mask),
            old(owner).id() == invariant.constant().head_owner,
            !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position + if result.is_some() { 1int } else { 0int },
            result.is_some() <==> max > 0 && old(owner)@.position < final(owner)@.peer_position,
            transfer@.is_some() == result.is_some(),
            result matches Some(chunk) ==> {
                &&& (invariant.constant().accepts)(*chunk)
                &&& invariant.constant().covers_payload(*chunk, final(view)@)
            },
            transfer@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& *result.unwrap() == lease.lease.value()
                &&& lease.lease.pointer().addr() != 0
            },
            final(view)@.contains(final(owner)@.view),
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(super) fn pop(&self, max: usize, mask: usize) -> Option<Box<T>> {
        if max == 0 {
            verus_exec_expr! { proof { ThreadView::contains_refl(view@); } }
            return {
                proof_with! { |= Ghost(None) }
                None
            };
        }
        let head_cursor = padded_get(&self.head);
        let head = {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(SampleFrom::OwnHead) }
            head_cursor.sample::<T>(Ordering::Relaxed)
        };
        let tail = {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(SampleFrom::PeerTail) }
            padded_get(&self.tail).sample::<T>(Ordering::Acquire)
        };
        if head == tail {
            verus_exec_expr! { proof { wrapping_distance(owner@.position, owner@.peer_position); } }
            return {
                proof_with! { |= Ghost(None) }
                None
            };
        }
        let index = cell_index(head, mask);
        verus_exec_expr! { proof {
            invariant.constant().index_in_range(owner@.position);
            assert(index == invariant.constant().index(owner@.position));
            assert(self.cells@[index as int].loc() == invariant.constant().cells[index as int]);
        } }
        proof_decl! { let tracked lease; let ghost removed; let ghost ticket = owner@.position; }
        let raw = {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(index) => (Tracked(lease), Ghost(removed)) }
            self.cells[index].read()
        };
        verus_exec_expr! { proof { wrapping_successor(owner@.position); } }
        {
            proof_with! { Tracked(invariant), Tracked(&mut *owner), Tracked(&mut *view), Ghost(true) }
            head_cursor.publish::<T>(head.wrapping_add(1));
        }
        proof_decl! { invariant.constant().keep_payload_view(lease.value(), removed.stored_at(), view@); }
        // SAFETY: the read transferred the lease for this exact raw pointer.
        let chunk = unsafe {
            proof_with! { Tracked(lease), Tracked(*view) }
            Cell::recover(raw)
        };
        proof_with! { |= Ghost(Some((ticket, removed))) }
        Some(chunk)
    }
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the exhausted lease map"
    )]
    #[verus_spec(
        with Tracked(invariant): Tracked<RingInvariant<T>>,
            Tracked(taker): Tracked<SideRight>, Tracked(returner): Tracked<SideRight>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Window<T>>, Tracked<Map<int, Dropped<Box<T>>>>, Ghost<Window<T>>)
        requires
            old(self).matches(invariant.constant(), invariant.constant().max, mask),
            taker.id() == invariant.constant().head_owner,
            returner.id() == invariant.constant().tail_owner,
            !taker@.pending, !returner@.pending,
            old(view)@.contains(taker@.view),
            old(view)@.contains(returner@.view),
        ensures
            *final(self) == *old(self), final(view)@.contains(old(view)@), out.0@.leased.is_empty(),
            out.2@.valid(invariant.constant()), out.0@.cells == out.2@.cells,
            out.2@.first() == taker@.position, out.2@.end() == returner@.position,
            forall|t: int| #[trigger] out.1@.contains_key(t)
                <==> taker@.position <= t < returner@.position,
            forall|t: int| #[trigger] out.1@.contains_key(t)
                ==> out.2@.leased.contains_key(t)
                    && *out.1@[t].value() == out.2@.leased[t].0.value().value(),
        opens_invariants any
    )]
    pub(super) fn destroy(&mut self, mask: usize) {
        proof_decl! {
            let ghost key = invariant.constant(); let tracked detached;
            let ghost taker_position = taker@.position; let ghost returner_position = returner@.position;
        }
        let (head, tail) = {
            proof_with! { Tracked(invariant), Tracked(taker), Tracked(returner), Tracked(&mut *view) => Tracked(detached) }
            self.prepare_teardown(mask)
        };
        proof_decl! {
            let tracked mut detached = detached;
            let ghost snapshot = detached;
            let ghost initial = view@;
            let ghost mut ticket = snapshot.first();
            let tracked mut receipts = Map::<int, Dropped<Box<T>>>::tracked_empty();
        }
        let mut at = head;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.matches(key, key.max, mask),
                snapshot.valid(key),
                snapshot.first() == snapshot.head.tip(),
                snapshot.end() == snapshot.tail.tip(),
                snapshot.first() <= ticket <= snapshot.end(),
                at == counter(ticket),
                tail == counter(snapshot.end()),
                view@.contains(initial),
                initial.contains(snapshot.returner@.view),
                detached.cells == snapshot.cells,
                forall|t: int| #[trigger] detached.leased.contains_key(t) <==> ticket <= t < snapshot.end(),
                forall|t: int| #[trigger] detached.leased.contains_key(t) ==> detached.leased[t] == snapshot.leased[t],
                forall|t: int| #[trigger] receipts.contains_key(t) <==> snapshot.first() <= t < ticket,
                forall|t: int| #[trigger] receipts.contains_key(t)
                    ==> snapshot.leased.contains_key(t)
                        && *receipts[t].value() == snapshot.leased[t].0.value().value(),
            decreases snapshot.end() - ticket
        ))]
        while at != tail {
            let index = cell_index(at, mask);
            verus_exec_expr! { proof {
                snapshot.live_cell(key, ticket);
                assert(detached.leased.contains_key(ticket));
                assert(detached.leased[ticket] == snapshot.leased[ticket]);
                self.matched_cell(key, key.max, mask, ticket);
                assert(index == key.index(ticket));
                snapshot.allocated_cell(key, index);
                let physical = detached.cell(index);
                let lease = snapshot.lease(ticket);
                assert(view@.contains(physical.last@.1));
                assert(view@.contains(lease.stored_at()));
                physical.point.get_timestamp_monotonic(view@, lease.stored_at());
            } }
            proof_decl! {
                let ghost entry = snapshot.leased[ticket];
                let ghost original_cell = snapshot.cell(index);
                let tracked (sealed, write) = detached.leased.tracked_remove(ticket);
                let tracked physical = detached.cells.tracked_borrow(index);
                let ghost recovered;
                let tracked receipt;
            }
            verus_exec_expr! { proof {
                assert((sealed, write) == entry);
                assert(physical.0 == original_cell.point);
                assert(original_cell.owns(snapshot.lease(ticket)));
                assert(write@.1 == snapshot.lease(ticket).stamp());
                assert(physical.0.hist().is_max_timestamp(write@.1));
            } }
            {
                proof_with! { Tracked(&physical.0), Tracked(&mut *view), Tracked(sealed), Ghost(write@.1) => (Ghost(recovered), Tracked(receipt)) }
                self.destroy_entry(index);
            }
            verus_exec_expr! { proof {
                assert(sealed == snapshot.leased[ticket].0);
                receipts.tracked_insert(ticket, receipt);
                assert(recovered == snapshot.lease(ticket).lease.pointer());
                wrapping_successor(ticket);
                ticket = ticket + 1;
            } }
            at = at.wrapping_add(1);
        }
        verus_exec_expr! { proof {
            wrapping_distance(ticket, snapshot.end());
            assert(ticket == snapshot.end());
        } }
        verus_exec_expr! { proof {
            assert(taker_position == snapshot.first());
            assert(returner_position == snapshot.end());
        } }
        proof_with! { |= (Tracked(detached), Tracked(receipts), Ghost(snapshot)) }
        ()
    }

    #[verus_spec(result =>
        with Tracked(invariant): Tracked<RingInvariant<T>>,
            Tracked(head_owner): Tracked<SideRight>, Tracked(tail_owner): Tracked<SideRight>,
            Tracked(view): Tracked<&mut ViewSeen> -> detached: Tracked<Window<T>>
        requires
            old(self).matches(invariant.constant(), invariant.constant().max, _mask),
            head_owner.id() == invariant.constant().head_owner,
            tail_owner.id() == invariant.constant().tail_owner,
            !head_owner@.pending, !tail_owner@.pending,
            old(view)@.contains(head_owner@.view),
            old(view)@.contains(tail_owner@.view),
        ensures
            *final(self) == *old(self),
            detached@.valid(invariant.constant()),
            detached@.first() == detached@.head.tip(),
            detached@.end() == detached@.tail.tip(),
            detached@.first() == head_owner@.position,
            detached@.end() == tail_owner@.position,
            result.0 == counter(detached@.first()),
            result.1 == counter(detached@.end()),
            result.1.wrapping_sub(result.0) == detached@.end() - detached@.first(),
            result.1.wrapping_sub(result.0) <= invariant.constant().max,
            final(view)@.contains(old(view)@),
            final(view)@.contains(detached@.returner@.view),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(super) fn prepare_teardown(&mut self, _mask: usize) -> (usize, usize) {
        proof_decl! {
            let ghost key = invariant.constant();
            let tracked window = Window::unpack(invariant.into_inner(), key);
            let ghost initial = view@;
            let ghost read_head;
            let ghost read_tail;
        }
        verus_exec_expr! { proof {
            window.taker.agree(&head_owner);
            window.returner.agree(&tail_owner);
            window.head.point.get_timestamp_monotonic(view@, head_owner@.view);
        } }
        let head = {
            proof_with! { Tracked(&mut *view), Tracked(&window.head.point) => Ghost(read_head) }
            padded_get(&self.head).load(Ordering::Relaxed)
        };
        verus_exec_expr! { proof {
            window.head.read_position(head, read_head, initial, view@, window.head.stamp());
            window.tail.point.get_timestamp_monotonic(view@, tail_owner@.view);
        } }
        proof_decl! { let ghost before_tail = view@; }
        let tail = {
            proof_with! { Tracked(&mut *view), Tracked(&window.tail.point) => Ghost(read_tail) }
            padded_get(&self.tail).load(Ordering::Relaxed)
        };
        verus_exec_expr! { proof {
            assert(read_head.order == Ordering::Relaxed);
            assert(read_tail.order == Ordering::Relaxed);
            window.tail.read_position(tail, read_tail, before_tail, view@, window.tail.stamp());
            wrapping_distance(window.first(), window.end());
        } }
        proof_with! { |= Tracked(window) }
        (head, tail)
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof records the recovered pointer"
    )]
    #[verus_spec(
        with Tracked(point): Tracked<&AtomicPointsTo<*mut T>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(sealed): Tracked<ViewAt<BoxLease<T>>>,
            Ghost(stamp): Ghost<nat>
            -> out: (Ghost<*mut T>, Tracked<Dropped<Box<T>>>)
        requires
            index < self.cells@.len(),
            self.cells@[index as int].loc() == point.loc(),
            point.hist().is_max_timestamp(stamp),
            point.hist().value(stamp) == sealed.value().pointer(),
            point.get_timestamp(old(view)@) matches Some(seen) && stamp <= seen,
            old(view)@.contains(sealed.thread_view()),
            old(view)@.contains(sealed.value().initialized_at()),
            sealed.value().pointer().addr() != 0,
        ensures
            out.0@ == sealed.value().pointer(), final(view)@.contains(old(view)@),
            *out.1@.value() == sealed.value().value(),
        opens_invariants any
    )]
    pub(super) fn destroy_entry(&self, index: usize) {
        proof_decl! { let tracked held; }
        let raw = {
            proof_with! { Tracked(point), Tracked(&mut *view), Tracked(sealed), Ghost(stamp) => Tracked(held) }
            self.cells[index].read_detached()
        };
        // SAFETY: exclusive teardown owns this cell's original boxed allocation.
        let _dropped = drop_value(unsafe {
            proof_with! { Tracked(held), Tracked(*view) }
            Cell::recover(raw)
        });
        proof_with! { |= (Ghost(raw), _dropped) }
        ()
    }
}
