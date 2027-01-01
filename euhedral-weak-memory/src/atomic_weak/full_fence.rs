// verus: trusted
//! Event receipts for atomic publication and rechecks.

use core::marker::PhantomData;
use core::sync::atomic::{Ordering, fence};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::thread::IsThread;
#[cfg(verus_keep_ghost)]
use vstd::thread::{ThreadId, ghost_thread_id};
#[cfg(verus_keep_ghost)]
use vstd::wrapping::u64_specs;

use super::{
    AtomicPointsTo, LoadData, PAtomicWeakBool, PAtomicWeakU8, PAtomicWeakU64, StoreData, UpdateData,
};
#[cfg(verus_keep_ghost)]
use super::{load_acquire, store_release, update_fail, update_success};
use crate::thread_view::ViewSeen;

#[cfg(verus_keep_ghost)]
#[path = "full_fence/verus/proofs.rs"]
mod proofs;

#[cfg(verus_keep_ghost)]
pub use proofs::*;

verus! {

#[verifier::external_body]
pub ghost struct ExecutionId;

#[verifier::external_body]
pub ghost struct Event;

pub ghost enum EventKind {
    Write { location: CellId, timestamp: nat, seq_cst: bool },
    FailedCas { location: CellId, source: nat },
    Load { location: CellId, source: nat },
    Fence,
}

impl Event {
    pub uninterp spec fn occurred(self) -> bool;
    pub uninterp spec fn execution(self) -> ExecutionId;
    pub uninterp spec fn thread(self) -> ThreadId;
    pub uninterp spec fn kind(self) -> EventKind;

    /// This load participates in the sequentially consistent order.
    pub uninterp spec fn is_sc_load(self) -> bool;
}

pub uninterp spec fn execution() -> ExecutionId;

pub uninterp spec fn sequenced_before(first: Event, second: Event) -> bool;

/// A local, zero-sized handle that cannot be moved into tracked storage.
pub struct LocalOrder {
    last: Ghost<Option<Event>>,
    _thread_local: PhantomData<IsThread>,
}

impl LocalOrder {
    pub closed spec fn last(&self) -> Option<Event> {
        self.last@
    }

    #[inline(always)]
    pub fn begin() -> (order: Self)
        ensures
            order.last().is_none(),
    {
        LocalOrder { last: Ghost(None), _thread_local: PhantomData }
    }
}

impl PAtomicWeakBool {
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn store_event(
        &self,
        value: bool,
        order: Ordering,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&mut AtomicPointsTo<bool>>,
    ) -> ((store, event, thread): (Ghost<StoreData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == old(points_to).loc(),
            order == Ordering::Release || order == Ordering::SeqCst,
        ensures
            store@.order == order,
            store_release(
                *old(points_to), *final(points_to), old(view)@, final(view)@,
                value, store@.timestamp, store@.message_view,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: store@.timestamp, seq_cst: order == Ordering::SeqCst,
            }),
        opens_invariants none
        no_unwind
    {
        let store = self.store(value, order, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (store, Ghost::assume_new(), Tracked(thread))
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn compare_exchange_sc_event(
        &self,
        expected: bool,
        value: bool,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&mut AtomicPointsTo<bool>>,
    ) -> ((result, update, event, thread): (
        Result<bool, bool>, Ghost<UpdateData>, Ghost<Event>, Tracked<IsThread>,
    ))
        requires
            self.loc() == old(points_to).loc(),
        ensures
            update@.success_order == Ordering::SeqCst,
            update@.failure_order == Some(Ordering::SeqCst),
            update@.weak == Some(false),
            records(*old(_local), *final(_local), thread@, event@),
            match result {
                Ok(previous) => {
                    &&& previous == expected
                    &&& update_success(
                        *old(points_to), *final(points_to), old(view)@, final(view)@,
                        expected, value, Ordering::SeqCst, update@,
                    )
                    &&& event@.kind() == (EventKind::Write {
                        location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
                    })
                },
                Err(previous) => {
                    &&& previous != expected
                    &&& update_fail(
                        *old(points_to), *final(points_to), old(view)@, final(view)@,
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
        let (result, update) = self.compare_exchange(
            expected, value, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(points_to),
        );
        let tracked thread = ghost_thread_id();
        (result, update, Ghost::assume_new(), Tracked(thread))
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn swap_sc_event(
        &self,
        value: bool,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&mut AtomicPointsTo<bool>>,
    ) -> ((previous, update, event, thread): (bool, Ghost<UpdateData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == old(points_to).loc(),
        ensures
            update@.success_order == Ordering::SeqCst,
            update@.failure_order.is_none(),
            update@.weak.is_none(),
            update_success(
                *old(points_to), *final(points_to), old(view)@, final(view)@,
                previous, value, Ordering::SeqCst, update@,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
            }),
        opens_invariants none
        no_unwind
    {
        let (previous, update) = self.swap(value, Ordering::SeqCst, Tracked(view), Tracked(points_to));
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
        Tracked(points_to): Tracked<&AtomicPointsTo<bool>>,
    ) -> ((value, load, event, thread): (bool, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == points_to.loc(),
        ensures
            load@.order == Ordering::SeqCst,
            event@.is_sc_load(),
            load_acquire(
                *points_to, old(view)@, final(view)@, value, load@.timestamp, load@.message_view,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: load@.timestamp }),
        opens_invariants none
        no_unwind
    {
        let (value, load) = self.load(Ordering::SeqCst, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (value, load, Ghost::assume_new(), Tracked(thread))
    }
}

impl PAtomicWeakU64 {
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn fetch_add_sc_event(
        &self,
        increment: u64,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&mut AtomicPointsTo<u64>>,
    ) -> ((previous, update, event, thread): (u64, Ghost<UpdateData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == old(points_to).loc(),
        ensures
            update@.success_order == Ordering::SeqCst,
            update@.failure_order.is_none(),
            update@.weak.is_none(),
            update_success(
                *old(points_to), *final(points_to), old(view)@, final(view)@,
                previous, u64_specs::wrapping_add(previous, increment), Ordering::SeqCst, update@,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: update@.load_timestamp + 1, seq_cst: true,
            }),
        opens_invariants none
        no_unwind
    {
        let (previous, update) = self.fetch_add_wrapping(increment, Ordering::SeqCst, Tracked(view), Tracked(points_to));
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
        Tracked(points_to): Tracked<&AtomicPointsTo<u64>>,
    ) -> ((value, load, event, thread): (u64, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == points_to.loc(),
        ensures
            load@.order == Ordering::SeqCst,
            event@.is_sc_load(),
            load_acquire(
                *points_to, old(view)@, final(view)@, value, load@.timestamp, load@.message_view,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: load@.timestamp }),
        opens_invariants none
        no_unwind
    {
        let (value, load) = self.load(Ordering::SeqCst, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (value, load, Ghost::assume_new(), Tracked(thread))
    }
}

impl PAtomicWeakU8 {
    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn store_sc_event(
        &self,
        value: u8,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&mut AtomicPointsTo<u8>>,
    ) -> ((store, event, thread): (Ghost<StoreData>, Ghost<Event>, Tracked<IsThread>))
        requires self.loc() == old(points_to).loc(),
        ensures
            store@.order == Ordering::SeqCst,
            store_release(
                *old(points_to), *final(points_to), old(view)@, final(view)@,
                value, store@.timestamp, store@.message_view,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: store@.timestamp, seq_cst: true,
            }),
        opens_invariants none
        no_unwind
    {
        let store = self.store(value, Ordering::SeqCst, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (store, Ghost::assume_new(), Tracked(thread))
    }

    #[inline(always)]
    #[verifier::external_body]
    #[verifier::atomic]
    pub fn load_acquire_event(
        &self,
        _local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&AtomicPointsTo<u8>>,
    ) -> ((value, load, event, thread): (u8, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>))
        requires self.loc() == points_to.loc(),
        ensures
            load@.order == Ordering::Acquire,
            load_acquire(
                *points_to, old(view)@, final(view)@, value, load@.timestamp, load@.message_view,
            ),
            records(*old(_local), *final(_local), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: load@.timestamp }),
        opens_invariants none
        no_unwind
    {
        let (value, load) = self.load(Ordering::Acquire, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (value, load, Ghost::assume_new(), Tracked(thread))
    }
}

#[inline(always)]
#[verifier::external_body]
#[verifier::atomic]
pub fn fence_sc(
    _local: &mut LocalOrder,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> ((event, thread): (Ghost<Event>, Tracked<IsThread>))
    ensures
        final(view)@.contains(old(view)@),
        records(*old(_local), *final(_local), thread@, event@),
        event@.kind() == EventKind::Fence,
    opens_invariants none
    no_unwind
{
    fence(Ordering::SeqCst);
    let tracked thread = ghost_thread_id();
    (Ghost::assume_new(), Tracked(thread))
}

} // verus!
