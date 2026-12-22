// verus: proven
//! The native head and tail cursor fields.
use super::QueueWord;
use euhedral_weak_memory::atomic_weak::PAtomicWeakPtr;
use std::sync::atomic::Ordering;
use vstd::cell::pcell::PCell;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_relaxed, store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::cell::pcell::PointsTo;

verus! {

pub(in crate::queues) struct ConsumerState<C> {
    pub(super) head: QueueWord,
    head_chunk: PCell<*mut C>,
}

pub(super) struct ProducerState<C> {
    pub(super) epoch: QueueWord,
    tail_chunk: PAtomicWeakPtr<C>,
    waiting_for_entry: PCell<bool>,
}

impl<C> ConsumerState<C> {
    pub(in crate::queues) closed spec fn head_word(&self) -> QueueWord { self.head }

    pub(in crate::queues) closed spec fn head_chunk_id(&self) -> CellId { self.head_chunk.id() }
}

impl<C> ProducerState<C> {
    pub(super) closed spec fn epoch_word(&self) -> QueueWord { self.epoch }

    pub(super) closed spec fn tail_chunk_loc(&self) -> CellId { self.tail_chunk.loc() }

    pub(super) closed spec fn waiting_id(&self) -> CellId { self.waiting_for_entry.id() }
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
    pub(super) fn epoch_word_ref(&self) -> &QueueWord {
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
    pub(super) fn new(epoch: QueueWord, first: *mut C) -> Self {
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
    pub(super) fn read_chunk(&self) -> *mut C {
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
    pub(super) fn write_chunk(&self, pointer: *mut C) {
        let _write = verus_exec_expr! { self.tail_chunk.store(pointer, Ordering::Relaxed, Tracked(view), Tracked(points)) };
        proof_with! { |= _write }
        ()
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
    pub(super) unsafe fn waiting<'a>(&'a self) -> &'a mut bool {
        verus_exec_expr! { self.waiting_for_entry.borrow_mut(Tracked(permission)) }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/queues/core/storage.rs"]
mod tests;
