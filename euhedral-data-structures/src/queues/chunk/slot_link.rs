// verus: proven
//! Native slot tags and checked LINK receipt dispatch.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, PAtomicWeakU8};
use vstd::prelude::*;

use super::successor::native;
#[cfg(verus_keep_ghost)]
use super::{LINK, LINK_ADDRESS};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication, StagedSuccessor};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, PeekPublication, StoreData, load_acquire, load_relaxed,
    store_relaxed, store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {
#[repr(transparent)]
pub(super) struct ByteTag { atomic: PAtomicWeakU8 }
impl ByteTag {
    pub(super) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}
}

#[verus_verify]
impl ByteTag {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<AtomicPointsTo<u8>>, Ghost(tip): Ghost<nat>
        requires old(self).loc() == point.loc(), point.hist().is_max_timestamp(tip),
        ensures *result == point.hist().value(tip),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn word_for_drop(&mut self) -> &mut u8 {
        verus_exec_expr! { self.atomic.word_for_drop(Tracked(point), Ghost(tip)) }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<AtomicPointsTo<u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == init.0@.loc(),
            init.0@.hist().is_singleton(init.2@, (value, init.1@@)),
            init.0@.get_timestamp(init.1@@) == Some(init.2@),
    )]
    pub(super) fn new(value: u8) -> Self {
        let (native, _point, _view, _stamp) = PAtomicWeakU8::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic: native }
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            write@.order == order,
            if order == Ordering::Relaxed {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            } else {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the write receipt")]
    pub(super) fn store(&self, value: u8, order: Ordering) {
        let _write =
            verus_exec_expr! { self.atomic.store(value, order, Tracked(view), Tracked(point)) };
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<&StagedSuccessor<T>> -> published: Tracked<LinkPublication<T, u8>>
        requires
            self.loc() == old(point).loc(), self.loc() == staged.write().slot,
            old(view)@.contains(staged.write().cell.stored_at()),
        ensures
            published@.successor() == staged.write(), published@.marker() == LINK,
            published@.recorded_by(*final(point)), final(view)@.contains(old(view)@),
            store_release(*old(point), *final(point), old(view)@, final(view)@, LINK,
                published@.receipt().timestamp, published@.receipt().message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn publish_link<T>(&self) {
        proof_decl! { let tracked published; }
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged) => Tracked(published) }
            native::publish_byte_link::<T>(&self.atomic);
        }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(published): Tracked<Option<&LinkPublication<T, u8>>>
            -> observed: (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)
        requires
            self.loc() == point.loc(),
            published matches Some(release) ==> release.recorded_by(*point),
        ensures
            observed.1@.order == Ordering::Acquire,
            load_acquire(*point, old(view)@, final(view)@, result,
                observed.1@.timestamp, observed.1@.message_view),
            observed.0@.is_some() == (
                published matches Some(release) && observed.1@.timestamp == release.receipt().timestamp
            ),
            observed.0@ matches Some(handoff) ==> {
                &&& result == published.unwrap().marker()
                &&& handoff.receipt() == observed.1@
                &&& handoff.covers(published.unwrap().successor(), final(view)@)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn observe_link<T>(&self) -> u8 {
        proof_decl! { let tracked handoff; let ghost read; }
        let result = {
            proof_with! { Tracked(point), Tracked(view), Tracked(published) => (Tracked(handoff), Ghost(read)) }
            native::observe_byte_link::<T>(&self.atomic)
        };
        proof_with! { |= (Tracked(handoff), Ghost(read)) }
        result
    }
}

verus! {
#[repr(transparent)]
pub(super) struct PointerTag { atomic: PAtomicWeakPtr<u8> }
impl PointerTag {
    pub(super) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}
}

#[verus_verify]
impl PointerTag {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<AtomicPointsTo<*mut u8>>, Ghost(tip): Ghost<nat>
        requires old(self).loc() == point.loc(), point.hist().is_max_timestamp(tip),
        ensures *result == point.hist().value(tip),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn word_for_drop(&mut self) -> &mut *mut u8 {
        verus_exec_expr! { self.atomic.word_for_drop(Tracked(point), Ghost(tip)) }
    }

    /// # Safety
    ///
    /// Prior writes must happen before the borrow. Later writes must happen after it ends.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&'a AtomicPointsTo<*mut u8>>,
            Tracked(view): Tracked<&ViewSeen>, Tracked(publication): Tracked<&PeekPublication>
        requires
            self.loc() == point.loc(),
            publication.recorded_by(*point),
            point.hist().is_max_timestamp(publication.timestamp()),
            point.get_timestamp(view@) matches Some(seen) && publication.timestamp() <= seen,
            view@.contains(publication.message_view()),
        ensures *result == point.hist().value(publication.timestamp()),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the history borrow to the returned word"
    )]
    pub(super) unsafe fn borrow_word_for_peek<'a>(&'a self) -> &'a *mut u8 {
        // SAFETY: The consumer synchronized with the publication and keeps the word stable.
        verus_exec_expr! { unsafe { self.atomic.borrow_word_for_peek(Tracked(point), Tracked(view), Tracked(publication)) } }
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> publication: Tracked<PeekPublication>
        requires self.loc() == old(point).loc(),
        ensures
            publication@.recorded_by(*final(point)),
            publication@.value() == value,
            store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                publication@.timestamp(), publication@.message_view()),
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the publication")]
    pub(super) fn publish_value(&self, value: *mut u8) {
        let _publication =
            verus_exec_expr! { self.atomic.store_for_peek(value, Tracked(point), Tracked(view)) };
        proof_with! { |= _publication }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<AtomicPointsTo<*mut u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == init.0@.loc(),
            init.0@.hist().is_singleton(init.2@, (value, init.1@@)),
            init.0@.get_timestamp(init.1@@) == Some(init.2@),
    )]
    pub(super) fn new(value: *mut u8) -> Self {
        let (native, _point, _view, _stamp) = PAtomicWeakPtr::<u8>::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic: native }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires self.loc() == point.loc(), order == Ordering::Relaxed,
        ensures
            read@.order == order,
            load_relaxed(*point, old(view)@, final(view)@, result, read@.timestamp, read@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn load(&self, order: Ordering) -> *mut u8 {
        let (value, _read) =
            verus_exec_expr! { self.atomic.load(order, Tracked(view), Tracked(point)) };
        proof_with! { |= _read }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            write@.order == order,
            if order == Ordering::Relaxed {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            } else {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the write receipt")]
    pub(super) fn store(&self, value: *mut u8, order: Ordering) {
        let _write =
            verus_exec_expr! { self.atomic.store(value, order, Tracked(view), Tracked(point)) };
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<&StagedSuccessor<T>> -> published: Tracked<LinkPublication<T, *mut u8>>
        requires
            self.loc() == old(point).loc(), self.loc() == staged.write().slot,
            marker.addr() == LINK_ADDRESS,
            old(view)@.contains(staged.write().cell.stored_at()),
        ensures
            published@.successor() == staged.write(), published@.marker() == marker,
            published@.recorded_by(*final(point)), final(view)@.contains(old(view)@),
            store_release(*old(point), *final(point), old(view)@, final(view)@, marker,
                published@.receipt().timestamp, published@.receipt().message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn publish_link<T>(&self, marker: *mut u8) {
        proof_decl! { let tracked published; }
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged) => Tracked(published) }
            native::publish_pointer_link::<T>(&self.atomic, marker);
        }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(published): Tracked<Option<&LinkPublication<T, *mut u8>>>
            -> observed: (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)
        requires
            self.loc() == point.loc(),
            published matches Some(release) ==> release.recorded_by(*point),
        ensures
            observed.1@.order == Ordering::Acquire,
            load_acquire(*point, old(view)@, final(view)@, result,
                observed.1@.timestamp, observed.1@.message_view),
            observed.0@.is_some() == (
                published matches Some(release) && observed.1@.timestamp == release.receipt().timestamp
            ),
            observed.0@ matches Some(handoff) ==> {
                &&& result == published.unwrap().marker()
                &&& handoff.receipt() == observed.1@
                &&& handoff.covers(published.unwrap().successor(), final(view)@)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn observe_link<T>(&self) -> *mut u8 {
        proof_decl! { let tracked handoff; let ghost read; }
        let result = {
            proof_with! { Tracked(point), Tracked(view), Tracked(published) => (Tracked(handoff), Ghost(read)) }
            native::observe_pointer_link::<T>(&self.atomic)
        };
        proof_with! { |= (Tracked(handoff), Ghost(read)) }
        result
    }
}
