// verus: trusted
//! Native pointer atomics with history and event receipts.

use core::sync::atomic::{AtomicPtr, Ordering};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::thread::IsThread;
#[cfg(verus_keep_ghost)]
use vstd::thread::ghost_thread_id;

use super::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use super::full_fence::{EventKind, records};
use super::{AtomicPointsTo, LoadData, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use super::{
    load_acquire, load_relaxed, store_relaxed, store_release, update_fail, update_success,
};
use crate::thread_view::ViewSeen;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
#[repr(transparent)]
pub struct PAtomicWeakPtr<T> {
    atomic: AtomicPtr<T>,
}

impl<T> PAtomicWeakPtr<T> {
    pub uninterp spec fn loc(&self) -> CellId;

    #[inline(always)]
    #[verifier::external_body]
    pub const fn new(value: *mut T)
        -> ((atomic, point, view, initial): (Self, Tracked<AtomicPointsTo<*mut T>>, Tracked<ViewSeen>, Ghost<nat>))
        ensures
            atomic.loc() == point@.loc(),
            point@.hist().is_singleton(initial@, (value, view@@)),
            point@.get_timestamp(view@@) == Some(initial@),
        opens_invariants none
        no_unwind
    {
        (Self { atomic: AtomicPtr::new(value) }, Tracked::assume_new(), Tracked::assume_new(), Ghost::assume_new())
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn load(
        &self,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&AtomicPointsTo<*mut T>>,
    ) -> ((value, read): (*mut T, Ghost<LoadData>))
        requires
            self.loc() == point.loc(),
            order == Ordering::Acquire || order == Ordering::Relaxed || order == Ordering::SeqCst,
        ensures
            read@.order == order,
            if order == Ordering::Relaxed {
                load_relaxed(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view)
            } else {
                load_acquire(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view)
            },
        opens_invariants none
        no_unwind
    {
        (self.atomic.load(order), Ghost::assume_new())
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn store(
        &self,
        value: *mut T,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> (write: Ghost<StoreData>)
        requires
            self.loc() == old(point).loc(),
            order == Ordering::Release || order == Ordering::Relaxed,
        ensures
            write@.order == order,
            if order == Ordering::Relaxed {
                store_relaxed(
                    *old(point), *final(point), old(view)@, final(view)@,
                    value, write@.timestamp, write@.message_view,
                )
            } else {
                store_release(
                    *old(point), *final(point), old(view)@, final(view)@,
                    value, write@.timestamp, write@.message_view,
                )
            },
        opens_invariants none
        no_unwind
    {
        self.atomic.store(value, order);
        Ghost::assume_new()
    }

    /// Returns the pointer actually read. A successful comparison establishes equality of addresses.
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn compare_exchange_weak(
        &self,
        expected: *mut T,
        value: *mut T,
        success: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((result, update): (Result<*mut T, *mut T>, Ghost<UpdateData>))
        requires
            self.loc() == old(point).loc(),
            success == Ordering::Release || success == Ordering::AcqRel,
        ensures
            update@.success_order == success,
            update@.failure_order == Some(Ordering::Acquire),
            update@.weak == Some(true),
            match result {
                Ok(previous) => {
                    &&& previous.addr() == expected.addr()
                    &&& update_success(
                        *old(point), *final(point), old(view)@, final(view)@, previous, value, success, update@,
                    )
                }
                Err(previous) => update_fail(
                    *old(point), *final(point), old(view)@, final(view)@, previous, Ordering::Acquire, update@,
                ),
            },
        opens_invariants none
        no_unwind
    {
        (self.atomic.compare_exchange_weak(expected, value, success, Ordering::Acquire), Ghost::assume_new())
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn swap(
        &self,
        value: *mut T,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((previous, update): (*mut T, Ghost<UpdateData>))
        requires
            self.loc() == old(point).loc(),
            order == Ordering::AcqRel || order == Ordering::SeqCst,
        ensures
            update@.success_order == order,
            update@.failure_order.is_none(),
            update@.weak.is_none(),
            update_success(*old(point), *final(point), old(view)@, final(view)@, previous, value, order, update@),
        opens_invariants none
        no_unwind
    {
        (self.atomic.swap(value, order), Ghost::assume_new())
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn swap_sc_event(
        &self,
        value: *mut T,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((previous, update, event, thread): (*mut T, Ghost<UpdateData>, Ghost<Event>, Tracked<IsThread>))
        requires self.loc() == old(point).loc(),
        ensures
            update@.success_order == Ordering::SeqCst,
            update@.failure_order.is_none(),
            update@.weak.is_none(),
            update_success(
                *old(point), *final(point), old(view)@, final(view)@, previous, value, Ordering::SeqCst, update@,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
            }),
        opens_invariants none
        no_unwind
    {
        let (previous, update) = self.swap(value, Ordering::SeqCst, Tracked(view), Tracked(point));
        let tracked thread = ghost_thread_id();
        (previous, update, Ghost::assume_new(), Tracked(thread))
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn load_sc_event(
        &self,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&AtomicPointsTo<*mut T>>,
    ) -> ((value, read, event, thread): (*mut T, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>))
        requires self.loc() == point.loc(),
        ensures
            read@.order == Ordering::SeqCst,
            load_acquire(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: read@.timestamp }),
        opens_invariants none
        no_unwind
    {
        let (value, read) = self.load(Ordering::SeqCst, Tracked(view), Tracked(point));
        let tracked thread = ghost_thread_id();
        (value, read, Ghost::assume_new(), Tracked(thread))
    }
}

} // verus!
