// verus: trusted
//! Event receipts for the Boolean publication and recheck protocol.

use core::marker::PhantomData;
use core::sync::atomic::{Ordering, fence};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::thread::{IsThread, ThreadId, ghost_thread_id};

use super::{
    AtomicPointsTo, LoadData, PAtomicWeakBool, StoreData, UpdateData, load_acquire, store_release,
    update_fail, update_success,
};
use crate::thread_view::ViewSeen;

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
}

pub uninterp spec fn execution() -> ExecutionId;

pub uninterp spec fn sequenced_before(first: Event, second: Event) -> bool;

pub axiom fn sequenced_before_transitive(first: Event, middle: Event, last: Event)
    requires
        sequenced_before(first, middle),
        sequenced_before(middle, last),
    ensures
        sequenced_before(first, last),
;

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
    pub fn new() -> (order: Self)
        ensures
            order.last().is_none(),
    {
        LocalOrder { last: Ghost(None), _thread_local: PhantomData }
    }
}

pub open spec fn records(
    before: LocalOrder,
    after: LocalOrder,
    actual_thread: IsThread,
    event: Event,
) -> bool {
    &&& event.occurred()
    &&& event.execution() == execution()
    &&& event.thread() == actual_thread@
    &&& after.last() == Some(event)
    &&& match before.last() {
        Some(prior) if prior.thread() == event.thread() => sequenced_before(prior, event),
        _ => true,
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
        local: &mut LocalOrder,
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
            records(*old(local), *final(local), thread@, event@),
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
        local: &mut LocalOrder,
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
            records(*old(local), *final(local), thread@, event@),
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
    pub fn load_sc_event(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points_to): Tracked<&AtomicPointsTo<bool>>,
    ) -> ((value, load, event, thread): (bool, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>))
        requires
            self.loc() == points_to.loc(),
        ensures
            load@.order == Ordering::SeqCst,
            load_acquire(
                *points_to, old(view)@, final(view)@, value, load@.timestamp, load@.message_view,
            ),
            records(*old(local), *final(local), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: load@.timestamp }),
        opens_invariants none
        no_unwind
    {
        let (value, load) = self.load(Ordering::SeqCst, Tracked(view), Tracked(points_to));
        let tracked thread = ghost_thread_id();
        (value, load, Ghost::assume_new(), Tracked(thread))
    }
}

#[inline(always)]
#[verifier::external_body]
#[verifier::atomic]
pub fn fence_sc(
    local: &mut LocalOrder,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> ((event, thread): (Ghost<Event>, Tracked<IsThread>))
    ensures
        final(view)@.contains(old(view)@),
        records(*old(local), *final(local), thread@, event@),
        event@.kind() == EventKind::Fence,
    opens_invariants none
    no_unwind
{
    fence(Ordering::SeqCst);
    let tracked thread = ghost_thread_id();
    (Ghost::assume_new(), Tracked(thread))
}

pub axiom fn recheck_after_publication(
    publication: Event,
    failure: Event,
    unlock: Event,
    fence: Event,
    recheck: Event,
    published_location: CellId,
    claim_location: CellId,
    publication_time: nat,
    failed_source: nat,
    unlock_time: nat,
    recheck_source: nat,
)
    requires
        publication.occurred(),
        failure.occurred(),
        unlock.occurred(),
        fence.occurred(),
        recheck.occurred(),
        publication.execution() == failure.execution(),
        publication.execution() == unlock.execution(),
        publication.execution() == fence.execution(),
        publication.execution() == recheck.execution(),
        publication.kind() == (EventKind::Write {
            location: published_location, timestamp: publication_time, seq_cst: true,
        }),
        failure.kind() == (EventKind::FailedCas { location: claim_location, source: failed_source }),
        unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence,
        recheck.kind() == (EventKind::Load { location: published_location, source: recheck_source }),
        sequenced_before(publication, failure),
        sequenced_before(unlock, fence),
        sequenced_before(fence, recheck),
        failed_source < unlock_time,
    ensures
        publication_time <= recheck_source,
;

pub axiom fn retry_after_fence(
    unlock: Event,
    fence: Event,
    retry: Event,
    claim_location: CellId,
    unlock_time: nat,
    retry_source: nat,
)
    requires
        unlock.occurred(),
        fence.occurred(),
        retry.occurred(),
        unlock.execution() == fence.execution(),
        unlock.execution() == retry.execution(),
        unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence,
        retry.kind() == (EventKind::FailedCas { location: claim_location, source: retry_source }),
        sequenced_before(unlock, fence),
        sequenced_before(fence, retry),
    ensures
        unlock_time <= retry_source,
;

} // verus!
