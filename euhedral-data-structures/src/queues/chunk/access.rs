// verus: proven
//! The native chunk reuse counters and cells.

use crate::box_lease;
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, PAtomicWeakUsize};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::box_lease::BoxLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_acquire, load_relaxed, store_insert_history,
    store_relaxed, store_release, store_timestamp_in_view,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;

verus! {

broadcast use {
    euhedral_weak_memory::atomic_weak::group_view_history,
    euhedral_weak_memory::thread_view::group_thread_view_axioms,
};

#[repr(transparent)]
pub(super) struct Cursor {
    atomic: PAtomicWeakUsize,
}

impl Cursor {
    pub(super) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

#[repr(transparent)]
pub(super) struct Cell<T> {
    atomic: PAtomicWeakPtr<T>,
}

impl<T> Cell<T> {
    pub(super) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

} // verus!

#[verus_verify]
impl Cursor {
    #[verus_spec(result =>
        with -> initial: (Tracked<AtomicPointsTo<usize>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (value, initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
    )]
    pub(super) fn new(value: usize) -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakUsize::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&AtomicPointsTo<usize>>
            -> observation: Ghost<LoadData>
        requires self.loc() == point.loc(), order == Ordering::Relaxed || order == Ordering::Acquire,
        ensures
            observation@.order == order,
            if order == Ordering::Relaxed {
                load_relaxed(*point, old(view)@, final(view)@, result, observation@.timestamp, observation@.message_view)
            } else {
                load_acquire(*point, old(view)@, final(view)@, result, observation@.timestamp, observation@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    pub(super) fn load(&self, order: Ordering) -> usize {
        let (value, _observation) = verus_exec_expr! {
            self.atomic.load(order, Tracked(view), Tracked(point))
        };
        proof_with! { |= _observation }
        value
    }

    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the write receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&mut AtomicPointsTo<usize>>
            -> publication: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            publication@.order == order,
            if order == Ordering::Release {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    publication@.timestamp, publication@.message_view)
            } else {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    publication@.timestamp, publication@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    pub(super) fn store(&self, value: usize, order: Ordering) {
        let _publication = verus_exec_expr! {
            self.atomic.store(value, order, Tracked(view), Tracked(point))
        };
        proof_with! { |= _publication }
        ()
    }
}

#[verus_verify]
impl<T> Cell<T> {
    #[verus_spec(result =>
        with -> initial: (Tracked<AtomicPointsTo<*mut T>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (ptr::null_mut::<T>(), initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
    )]
    pub(super) fn new() -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakPtr::new(ptr::null_mut());
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }

    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged box lease")]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(tip): Ghost<nat>,
            Tracked(lease): Tracked<BoxLease<T>>, Tracked(ready): Tracked<ViewSeen>
            -> staged: (Tracked<CellLease<T>>, Ghost<StoreData>)
        requires
            raw == lease.pointer(),
            raw.addr() != 0,
            ready@ == lease.initialized_at(),
            self.loc() == old(point).loc(),
            old(point).hist().is_max_timestamp(tip),
            old(point).get_timestamp(old(view)@).is_some(),
            tip <= old(point).get_timestamp(old(view)@).unwrap(),
        ensures
            staged.0@.matches(*final(point)),
            staged.0@.lease == lease,
            staged.0@.lease.pointer() == raw,
            staged.0@.loc() == self.loc(),
            staged.0@.stamp() == staged.1@.timestamp,
            staged.0@.stored_at() == final(view)@,
            staged.1@.order == Ordering::Relaxed,
            old(point).loc() == final(point).loc(),
            tip < staged.1@.timestamp,
            final(view)@.contains(old(view)@),
            final(view)@.contains(ready@),
            store_relaxed(*old(point), *final(point), old(view)@.join(ready@), final(view)@,
                raw, staged.1@.timestamp, staged.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn stage(&self, raw: *mut T) {
        proof_decl! { let tracked staged; let ghost receipt; }
        verus_exec_expr! {{
            proof {
                let before = view@;
                *view = view.join(ready);
                point.get_timestamp_monotonic(view@, before);
            }
            let ghost prior = *point;
            let ghost before = view@;
            let Ghost(write) = self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(store_timestamp_in_view(prior, *point, before, view@, write.message_view, write.timestamp));
                assert(store_insert_history(prior, *point, raw, write.timestamp, write.message_view));
                assert(tip < write.timestamp);
                assert(point.hist().is_max_timestamp(write.timestamp)) by {
                    assert forall |t: nat| #[trigger] point.hist().contains_timestamp(t) implies t <= write.timestamp by {
                        if t != write.timestamp {
                            assert(prior.hist().contains_timestamp(t));
                        }
                    }
                };
            }
            proof {
                staged = CellLease { lease, write: Ghost((self.atomic.loc(), write.timestamp, view@)) };
                receipt = write;
            }
        }};
        proof_with! { |= (Tracked(staged), Ghost(receipt)) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<CellLease<T>> -> recovered: (Tracked<BoxLease<T>>, Ghost<LoadData>)
        requires self.loc() == point.loc(), staged.matches(*point), old(view)@.contains(staged.stored_at()),
        ensures
            recovered.0@ == staged.lease,
            result == recovered.0@.pointer(),
            result == staged.lease.pointer(),
            result.addr() != 0,
            recovered.1@.order == Ordering::Relaxed,
            recovered.1@.timestamp == staged.stamp(),
            final(view)@.contains(old(view)@),
            final(view)@.contains(recovered.0@.initialized_at()),
            load_relaxed(*point, old(view)@, final(view)@, result, recovered.1@.timestamp, recovered.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn read(&self) -> *mut T {
        proof_decl! { let tracked lease; let ghost receipt; }
        let raw = verus_exec_expr! {{
            let ghost prior = view@;
            proof { point.get_timestamp_monotonic(prior, staged.stored_at()); }
            let (raw, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(load_relaxed(*point, prior, view@, raw, read.timestamp, read.message_view));
                assert(staged.stamp() <= read.timestamp);
                assert(read.timestamp == staged.stamp());
                ThreadView::contains_trans(prior, staged.stored_at(), staged.lease.initialized_at());
            }
            proof {
                lease = staged.lease;
                receipt = read;
            }
            raw
        }};
        proof_with! { |= (Tracked(lease), Ghost(receipt)) }
        raw
    }

    /// The raw pointer must own the original boxed chunk and be visible on this thread.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(lease): Tracked<BoxLease<T>>, Tracked(view): Tracked<ViewSeen>
        requires raw == lease.pointer(), raw.addr() != 0, view@.contains(lease.initialized_at()),
        ensures *result == lease.value(),
        opens_invariants none
        no_unwind
    )]
    pub(super) unsafe fn recover(raw: *mut T) -> Box<T> {
        // SAFETY: the caller transfers the original pointer with exclusive custody.
        verus_exec_expr! { unsafe { box_lease::into_box(raw, Tracked(lease), Tracked(view)) } }
    }
}
