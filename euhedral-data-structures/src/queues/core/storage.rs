// verus: proven
//! The native head and tail cursor fields.

mod boundary;
mod entry;
mod mp_batch;
mod mp_publish;
mod mp_sample;
mod reclamation;

use super::{Config, QueueWord};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::ReleasedSuccessor;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, ProducerPositions, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::PAtomicWeakPtr;
use std::sync::atomic::Ordering;
use vstd::cell::pcell::PCell;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_relaxed, store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use vstd::cell::pcell::PointsTo;

verus! {

pub(in crate::queues) struct ConsumerState<C> {
    pub(super) head: QueueWord,
    head_chunk: PCell<*mut C>,
}

pub(in crate::queues) struct ProducerState<C> {
    pub(super) epoch: QueueWord,
    tail_chunk: PAtomicWeakPtr<C>,
    waiting_for_entry: PCell<bool>,
}

impl<C> ConsumerState<C> {
    pub(in crate::queues) closed spec fn head_word(&self) -> QueueWord { self.head }

    pub(in crate::queues) closed spec fn head_chunk_id(&self) -> CellId { self.head_chunk.id() }
}

impl<C> ProducerState<C> {
    pub(in crate::queues) closed spec fn epoch_word(&self) -> QueueWord { self.epoch }

    pub(in crate::queues) closed spec fn tail_chunk_loc(&self) -> CellId { self.tail_chunk.loc() }

    pub(in crate::queues) closed spec fn waiting_id(&self) -> CellId { self.waiting_for_entry.id() }
}

} // verus!

#[verus_verify]
impl<C> ConsumerState<C> {
    #[inline(always)]
    #[verus_spec(word =>
        ensures *word == self.head_word(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn head_word_ref(&self) -> &QueueWord {
        &self.head
    }

    #[inline(always)]
    #[verus_spec(state =>
        with -> pointer: Tracked<PointsTo<*mut C>>
        ensures
            state.head_word() == head,
            pointer@.id() == state.head_chunk_id(),
            *pointer@.value() == first,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn new(head: QueueWord, first: *mut C) -> Self {
        let (head_chunk, _pointer) = PCell::new(first);
        proof_with! { |= _pointer }
        Self { head, head_chunk }
    }

    /// # Safety
    /// The caller owns the consumer cursor and no concurrent access can mutate it.
    #[inline(always)]
    #[verus_spec(pointer =>
        with Tracked(permission): Tracked<&PointsTo<*mut C>>
        requires permission.id() == self.head_chunk_id(),
        ensures pointer == *permission.value(),
        opens_invariants none
        no_unwind
    )]
    pub(super) unsafe fn read_chunk(&self) -> *mut C {
        verus_exec_expr! { self.head_chunk.read(Tracked(permission)) }
    }

    /// # Safety
    /// The caller exclusively owns the consumer cursor.
    #[inline(always)]
    #[verus_spec(
        with Tracked(permission): Tracked<&mut PointsTo<*mut C>>
        requires old(permission).id() == self.head_chunk_id(),
        ensures
            final(permission).id() == self.head_chunk_id(),
            *final(permission).value() == pointer,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn write_chunk(&self, pointer: *mut C) {
        verus_exec_expr! { self.head_chunk.write(Tracked(permission), pointer) }
    }
}

#[verus_verify]
impl<C> ProducerState<C> {
    #[inline(always)]
    #[verus_spec(word =>
        ensures *word == self.epoch_word(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn epoch_word_ref(&self) -> &QueueWord {
        &self.epoch
    }

    #[inline(always)]
    #[verus_spec(state =>
        with -> initial: (
            Tracked<AtomicPointsTo<*mut C>>, Tracked<ViewSeen>, Ghost<nat>, Tracked<PointsTo<bool>>
        )
        ensures
            state.epoch_word() == epoch,
            initial.0@.loc() == state.tail_chunk_loc(),
            initial.0@.hist().is_singleton(initial.2@, (first, initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
            initial.3@.id() == state.waiting_id(),
            *initial.3@.value() == false,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn new(epoch: QueueWord, first: *mut C) -> Self {
        let (tail_chunk, _points, _view, _stamp) = PAtomicWeakPtr::new(first);
        let (waiting_for_entry, _waiting) = PCell::new(false);
        proof_with! { |= (_points, _view, _stamp, _waiting) }
        Self {
            epoch,
            tail_chunk,
            waiting_for_entry,
        }
    }

    #[inline(always)]
    #[verus_spec(pointer =>
        with Tracked(points): Tracked<&AtomicPointsTo<*mut C>>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires points.loc() == self.tail_chunk_loc(),
        ensures
            read@.order == Ordering::Relaxed,
            load_relaxed(*points, old(view)@, final(view)@, pointer, read@.timestamp, read@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn read_chunk(&self) -> *mut C {
        let (pointer, _read) = verus_exec_expr! { self.tail_chunk.load(Ordering::Relaxed, Tracked(view), Tracked(points)) };
        proof_with! { |= _read }
        pointer
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the tail pointer store receipt to the return"
    )]
    #[verus_spec(
        with Tracked(points): Tracked<&mut AtomicPointsTo<*mut C>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires old(points).loc() == self.tail_chunk_loc(),
        ensures
            write@.order == Ordering::Relaxed,
            store_relaxed(*old(points), *final(points), old(view)@, final(view)@, pointer, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn write_chunk(&self, pointer: *mut C) {
        let _write = verus_exec_expr! { self.tail_chunk.store(pointer, Ordering::Relaxed, Tracked(view), Tracked(points)) };
        proof_with! { |= _write }
        ()
    }

    /// Installs the published successor and grants its first window.
    ///
    /// # Safety
    ///
    /// The sole producer must own this cursor and credit word. Its prior chunk
    /// may already have been retired. The new pointer must be the live successor
    /// published by this growth, and the tail must be at its exhausted epoch.
    #[inline(always)]
    #[verus_spec(epoch =>
        with Tracked(points): Tracked<&mut AtomicPointsTo<*mut C>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(cache): Tracked<&EntryCache>,
            Tracked(linked): Tracked<ReleasedSuccessor<C>>, Ghost(previous): Ghost<nat>
                -> writes: (Ghost<StoreData>, Ghost<StoreData>, Ghost<ThreadView>)
        requires
            old(points).loc() == self.tail_chunk_loc(),
            *old(points) == linked.source().0,
            previous == linked.source().1,
            *old(tickets) == linked.source().2,
            config.ring_layout().slots() == linked.source().3,
            sees_latest(*old(points), old(view)@, previous),
            linked.successor().cell.lease.pointer() == next,
            linked.valid(),
            old(view)@.contains(linked.receipt().message_view),
            self.epoch_word().loc() == old(tickets).epoch_word().loc(),
            old(tickets).valid(), old(tickets).visible(old(view)@),
            !old(tickets).positions().bounded,
            config.credit_window() == old(tickets).positions().window,
            old(tickets).positions().epoch == old(tickets).positions().tail,
            old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == tail,
            old(tickets).positions().pending.is_some(),
            linked.successor().activation == old(tickets).positions().pending,
            cache.owner() == old(tickets).positions().head,
            cache.marker() == old(tickets).positions().pending,
            cache.floor().is_none(), cache.renewed().is_none(),
            cache.start() == old(tickets).positions().tail,
        ensures
            final(points).loc() == self.tail_chunk_loc(),
            previous < writes.0@.timestamp,
            final(view)@.contains(writes.2@), writes.2@.contains(old(view)@),
            final(view)@.contains(linked.receipt().message_view),
            final(view)@.contains(linked.successor().cell.stored_at()),
            sees_latest(*final(points), final(view)@, writes.0@.timestamp),
            writes.0@.order == Ordering::Relaxed, writes.1@.order == Ordering::Relaxed,
            store_relaxed(*old(points), *final(points), old(view)@, writes.2@,
                next, writes.0@.timestamp, writes.0@.message_view),
            store_relaxed(old(tickets).epoch_word(), final(tickets).epoch_word(), writes.2@, final(view)@,
                epoch, writes.1@.timestamp, writes.1@.message_view),
            old(tickets).positions().epoch_stamp < writes.1@.timestamp,
            final(tickets).valid(), final(tickets).visible(final(view)@),
            final(tickets).owns_tail() == old(tickets).owns_tail(),
            final(tickets).tail_word() == old(tickets).tail_word(),
            final(tickets).positions() == (ProducerPositions {
                epoch: old(tickets).positions().tail + config.credit_window(),
                current: linked.successor().activation,
                pending: None,
                epoch_stamp: writes.1@.timestamp,
                ..old(tickets).positions()
            }),
            cache.current_for(*final(tickets)),
            represents(epoch, cache.start() + config.credit_window()),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn advance_linked_chunk(
        &self,
        next: *mut C,
        tail: i64,
        config: &Config,
    ) -> i64 {
        proof_decl! {
            let ghost initial = *points;
            let ghost incoming = view@;
            let ghost cursor_write;
            let ghost epoch_write;
        }
        {
            proof_with! { Tracked(points), Tracked(view) => Ghost(cursor_write) }
            self.write_chunk(next);
        }
        proof_decl! {
            let ghost after_cursor = view@;
            ThreadView::contains_strict_contains(after_cursor, incoming);
            published_latest(initial, *points, incoming, after_cursor, next, previous, cursor_write);
            tickets.tail_word().get_timestamp_monotonic(after_cursor, incoming);
            tickets.epoch_word().get_timestamp_monotonic(after_cursor, incoming);
        }
        let epoch = {
            proof_with! { Tracked(tickets), Tracked(view), Tracked(cache) => Ghost(epoch_write) }
            self.epoch.grant_window(tail, config.window())
        };
        proof_decl! {
            ThreadView::contains_strict_contains(view@, after_cursor);
            ThreadView::contains_trans(view@, after_cursor, incoming);
            points.get_timestamp_monotonic(view@, after_cursor);
            ThreadView::contains_trans(
                view@, incoming, linked.receipt().message_view,
            );
            ThreadView::contains_trans(view@, linked.receipt().message_view, linked.successor().cell.stored_at());
        }
        proof_with! { |= (Ghost(cursor_write), Ghost(epoch_write), Ghost(after_cursor)) }
        epoch
    }

    /// # Safety
    /// The caller exclusively owns the producer entry cache for the entire borrow.
    #[inline(always)]
    #[allow(
        clippy::mut_from_ref,
        reason = "the caller holds the exclusive producer role for the borrow"
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the entry permission to the mutable borrow"
    )]
    #[verus_spec(waiting =>
        with Tracked(permission): Tracked<&'a mut PointsTo<bool>>
        requires old(permission).id() == self.waiting_id(),
        ensures
            &*waiting == old(permission).value(),
            &*final(waiting) == final(permission).value(),
            final(permission).id() == self.waiting_id(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn waiting<'a>(&'a self) -> &'a mut bool {
        verus_exec_expr! { self.waiting_for_entry.borrow_mut(Tracked(permission)) }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/queues/core/storage.rs"]
mod tests;
