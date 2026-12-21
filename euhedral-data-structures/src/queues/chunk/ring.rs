// verus: proven
//! The single-returner, single-allocator reuse ring.

use super::reuse::{cell_index, has_room, observed_count};
use super::{Cell, Cursor};
use crate::atomics::padding::{CachePadded, padded_get};
use crate::box_lease;
use crate::cleanup::drop_value;
use core::sync::atomic::Ordering;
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
    IdleRights, RingInvariant, RingKey, SampleFrom, SideRight, Window,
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

} // verus!

#[verus_verify]
impl<T> Ring<T> {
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
            -> transfer: Ghost<Option<(int, CellLease<T>)>>
        requires
            self.matches(invariant.constant(), max, mask),
            (invariant.constant().accepts)(*chunk),
            old(owner).id() == invariant.constant().tail_owner,
            !old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(), !final(owner)@.pending,
            final(owner)@.position == old(owner)@.position
                + if max > 0 && old(owner)@.position - final(owner)@.peer_position < max { 1int } else { 0int },
            transfer@.is_some() <==> final(owner)@.position == old(owner)@.position + 1,
            transfer@ matches Some((ticket, lease)) ==> {
                &&& ticket == old(owner)@.position
                &&& lease.loc() == invariant.constant().cells[invariant.constant().index(ticket) as int]
                &&& lease.lease.value() == *chunk
                &&& lease.lease.pointer().addr() != 0
            },
            final(view)@.contains(final(owner)@.view),
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(super) fn push(&self, max: usize, mask: usize, chunk: Box<T>) {
        if max == 0 {
            verus_exec_expr! { proof { ThreadView::contains_refl(view@); } }
            return {
                proof_with! { |= Ghost(None) }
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
                proof_with! { |= Ghost(None) }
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
        proof_with! { |= Ghost(Some((ticket, staged))) }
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
            result.is_some() ==> (invariant.constant().accepts)(*result.unwrap()),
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
            -> disposed: Tracked<Window<T>>
        requires
            old(self).matches(invariant.constant(), invariant.constant().max, mask),
            taker.id() == invariant.constant().head_owner,
            returner.id() == invariant.constant().tail_owner,
            !taker@.pending, !returner@.pending,
            old(view)@.contains(taker@.view),
            old(view)@.contains(returner@.view),
        ensures
            *final(self) == *old(self), final(view)@.contains(old(view)@), disposed@.leased.is_empty(),
        opens_invariants any
    )]
    pub(super) fn destroy(&mut self, mask: usize) {
        proof_decl! { let ghost key = invariant.constant(); let tracked detached; }
        let (head, tail) = {
            proof_with! { Tracked(invariant), Tracked(taker), Tracked(returner), Tracked(&mut *view) => Tracked(detached) }
            self.prepare_teardown(mask)
        };
        proof_decl! {
            let tracked mut detached = detached;
            let ghost snapshot = detached;
            let ghost initial = view@;
            let ghost mut ticket = snapshot.first();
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
            }
            verus_exec_expr! { proof {
                assert((sealed, write) == entry);
                assert(physical.0 == original_cell.point);
                assert(original_cell.owns(snapshot.lease(ticket)));
                assert(write@.1 == snapshot.lease(ticket).stamp());
                assert(physical.0.hist().is_max_timestamp(write@.1));
            } }
            {
                proof_with! { Tracked(&physical.0), Tracked(&mut *view), Tracked(sealed), Ghost(write@.1) => Ghost(recovered) }
                self.destroy_entry(index);
            }
            verus_exec_expr! { proof {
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
        proof_with! { |= Tracked(detached) }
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
            Ghost(stamp): Ghost<nat> -> recovered: Ghost<*mut T>
        requires
            index < self.cells@.len(),
            self.cells@[index as int].loc() == point.loc(),
            point.hist().is_max_timestamp(stamp),
            point.hist().value(stamp) == sealed.value().pointer(),
            point.get_timestamp(old(view)@) matches Some(seen) && stamp <= seen,
            old(view)@.contains(sealed.thread_view()),
            old(view)@.contains(sealed.value().initialized_at()),
            sealed.value().pointer().addr() != 0,
        ensures recovered@ == sealed.value().pointer(), final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(super) fn destroy_entry(&self, index: usize) {
        proof_decl! { let tracked held; }
        let raw = {
            proof_with! { Tracked(point), Tracked(&mut *view), Tracked(sealed), Ghost(stamp) => Tracked(held) }
            self.cells[index].read_detached()
        };
        // SAFETY: exclusive teardown owns this cell's original boxed allocation.
        drop_value(unsafe {
            proof_with! { Tracked(held), Tracked(*view) }
            Cell::recover(raw)
        });
        proof_with! { |= Ghost(raw) }
        ()
    }
}
