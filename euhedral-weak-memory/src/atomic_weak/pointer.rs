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

#[path = "pointer/peek.rs"]
mod peek;
pub use peek::PeekPublication;

verus! {

type OrderedPointerResult<T, Data> = (*mut T, Ghost<Data>, Ghost<Option<Event>>, Tracked<Option<IsThread>>);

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

    /// Reads the last value during exclusive teardown and consumes this location's history authority.
    #[inline(always)]
    #[verifier::external_body]
    pub fn read_for_drop(
        &mut self,
        Tracked(point): Tracked<AtomicPointsTo<*mut T>>,
        Ghost(tip): Ghost<nat>,
    ) -> ((value, seen): (*mut T, Tracked<ViewSeen>))
        requires
            old(self).loc() == point.loc(),
            point.hist().is_max_timestamp(tip),
        ensures
            value == point.hist().value(tip),
            seen@@.contains(point.hist().thread_view(tip)),
        opens_invariants none
        no_unwind
    {
        // The exclusive borrow reaches the owner after all previous accesses to this cell.
        (*self.atomic.get_mut(), Tracked::assume_new())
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

    /// Selects one Acquire or SeqCst load. Only the SeqCst arm records an SC event.
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn load_ordered<const SC: bool>(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&AtomicPointsTo<*mut T>>,
    ) -> ((value, read, event, thread): OrderedPointerResult<T, LoadData>)
        requires self.loc() == point.loc(),
        ensures
            read@.order == (if SC { Ordering::SeqCst } else { Ordering::Acquire }),
            load_acquire(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            SC == event@.is_some(),
            SC == thread@.is_some(),
            SC ==> {
                &&& records(*old(local), *final(local), thread@.unwrap(), event@.unwrap())
                &&& event@.unwrap().kind() == (EventKind::Load { location: self.loc(), source: read@.timestamp })
            },
            !SC ==> *final(local) == *old(local),
        opens_invariants none
        no_unwind
    {
        if SC {
            let (value, read, Ghost(event), Tracked(thread)) = self.load_sc_event(local, Tracked(view), Tracked(point));
            (value, read, Ghost(Some(event)), Tracked(Some(thread)))
        } else {
            let (value, read) = self.load(Ordering::Acquire, Tracked(view), Tracked(point));
            (value, read, Ghost(None), Tracked(None))
        }
    }

    /// Selects one AcqRel or SeqCst swap. Only the SeqCst arm records an SC event.
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn swap_ordered<const SC: bool>(
        &self,
        value: *mut T,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((previous, update, event, thread): OrderedPointerResult<T, UpdateData>)
        requires self.loc() == old(point).loc(),
        ensures
            update@.success_order == (if SC { Ordering::SeqCst } else { Ordering::AcqRel }),
            update@.failure_order.is_none(),
            update@.weak.is_none(),
            update_success(*old(point), *final(point), old(view)@, final(view)@, previous, value, update@.success_order, update@),
            SC == event@.is_some(),
            SC == thread@.is_some(),
            SC ==> {
                &&& records(*old(local), *final(local), thread@.unwrap(), event@.unwrap())
                &&& event@.unwrap().kind() == (EventKind::Write {
                    location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
                })
            },
            !SC ==> *final(local) == *old(local),
        opens_invariants none
        no_unwind
    {
        if SC {
            let (previous, update, Ghost(event), Tracked(thread)) =
                self.swap_sc_event(value, local, Tracked(view), Tracked(point));
            (previous, update, Ghost(Some(event)), Tracked(Some(thread)))
        } else {
            let (previous, update) = self.swap(value, Ordering::AcqRel, Tracked(view), Tracked(point));
            (previous, update, Ghost(None), Tracked(None))
        }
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

    /// Returns the pointer actually read. A successful comparison establishes equality of addresses.
    /// Success uses AcqRel. Failure is Relaxed and does not acquire the observed publication.
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn compare_exchange(
        &self,
        expected: *mut T,
        value: *mut T,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((result, update): (Result<*mut T, *mut T>, Ghost<UpdateData>))
        requires
            self.loc() == old(point).loc(),
        ensures
            update@.success_order == Ordering::AcqRel,
            update@.failure_order == Some(Ordering::Relaxed),
            update@.weak == Some(false),
            match result {
                Ok(previous) => {
                    &&& previous.addr() == expected.addr()
                    &&& update_success(
                        *old(point), *final(point), old(view)@, final(view)@, previous, value, Ordering::AcqRel, update@,
                    )
                }
                Err(previous) => {
                    &&& previous.addr() != expected.addr()
                    &&& update_fail(
                        *old(point), *final(point), old(view)@, final(view)@, previous, Ordering::Relaxed, update@,
                    )
                },
            },
        opens_invariants none
        no_unwind
    {
        (self.atomic.compare_exchange(expected, value, Ordering::AcqRel, Ordering::Relaxed), Ghost::assume_new())
    }

    /// A strong SeqCst comparison records the actual pointer read and its SC event.
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn compare_exchange_sc_event(
        &self,
        expected: *mut T,
        value: *mut T,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>,
    ) -> ((result, update, event, thread): (
        Result<*mut T, *mut T>, Ghost<UpdateData>, Ghost<Event>, Tracked<IsThread>,
    ))
        requires self.loc() == old(point).loc(),
        ensures
            update@.success_order == Ordering::SeqCst,
            update@.failure_order == Some(Ordering::SeqCst),
            update@.weak == Some(false),
            records(*old(_local), *final(_local), thread@, event@),
            match result {
                Ok(previous) => {
                    &&& previous.addr() == expected.addr()
                    &&& update_success(
                        *old(point), *final(point), old(view)@, final(view)@,
                        previous, value, Ordering::SeqCst, update@,
                    )
                    &&& event@.kind() == (EventKind::Write {
                        location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
                    })
                },
                Err(previous) => {
                    &&& previous.addr() != expected.addr()
                    &&& update_fail(
                        *old(point), *final(point), old(view)@, final(view)@,
                        previous, Ordering::SeqCst, update@,
                    )
                    &&& event@.kind() == (EventKind::FailedCas {
                        location: self.loc(), source: update@.load_timestamp,
                    })
                },
            },
        opens_invariants none
        no_unwind
    {
        let result = self.atomic.compare_exchange(expected, value, Ordering::SeqCst, Ordering::SeqCst);
        let tracked thread = ghost_thread_id();
        (result, Ghost::assume_new(), Ghost::assume_new(), Tracked(thread))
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
            order == Ordering::Acquire || order == Ordering::AcqRel || order == Ordering::SeqCst,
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

impl PAtomicWeakPtr<u8> {
    /// Borrows the pointer word while a compact slot's consumer peeks at it.
    ///
    /// # Safety
    /// Prior writes to the pointer word must happen before the borrow. Later writes must
    /// happen after the borrow ends.
    #[inline(always)]
    #[verifier::external_body]
    pub unsafe fn borrow_word_for_peek<'a>(
        &'a self, Tracked(point): Tracked<&'a AtomicPointsTo<*mut u8>>,
        Tracked(view): Tracked<&ViewSeen>, Tracked(publication): Tracked<&PeekPublication>,
    ) -> (word: &'a *mut u8)
        requires
            self.loc() == point.loc(),
            publication.recorded_by(*point),
            point.hist().is_max_timestamp(publication.timestamp()),
            point.covers_writes(publication.timestamp(), view@),
            point.get_timestamp(view@) matches Some(seen) && publication.timestamp() <= seen,
            view@.contains(publication.message_view()),
        ensures *word == point.hist().value(publication.timestamp()),
        opens_invariants none
        no_unwind
    {
        // SAFETY: The caller synchronizes with the last write and holds the word stable.
        unsafe { &*self.atomic.as_ptr() }
    }

    /// Borrows the pointer word for exclusive destruction and consumes its history authority.
    #[inline(always)]
    #[verifier::external_body]
    pub fn word_for_drop<'a>(
        &'a mut self, Tracked(point): Tracked<AtomicPointsTo<*mut u8>>, Ghost(tip): Ghost<nat>,
    ) -> (word: &'a mut *mut u8)
        requires old(self).loc() == point.loc(), point.hist().is_max_timestamp(tip),
        ensures *word == point.hist().value(tip),
        opens_invariants none
        no_unwind
    {
        self.atomic.get_mut()
    }
}

} // verus!
