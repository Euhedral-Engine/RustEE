// verus: proven
//! Custody of reuse cells and chunk successors.

use crate::box_lease::BoxLease;
use crate::queues::queue_utils::LINK;
use crate::queues::sp_access::verus::EntryRight;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_insert_history,
    store_release, store_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) tracked struct CellLease<T> {
    pub(in crate::queues) lease: BoxLease<T>,
    pub(in crate::queues) write: Ghost<(CellId, nat, ThreadView)>,
}

impl<T> CellLease<T> {
    pub(in crate::queues) open spec fn loc(&self) -> CellId { self.write@.0 }

    pub(in crate::queues) open spec fn stamp(&self) -> nat { self.write@.1 }

    pub(in crate::queues) open spec fn stored_at(&self) -> ThreadView { self.write@.2 }

    pub(in crate::queues) open spec fn matches(&self, point: AtomicPointsTo<*mut T>) -> bool {
        &&& self.loc() == point.loc()
        &&& point.hist().is_max_timestamp(self.stamp())
        &&& point.hist().value(self.stamp()) == self.lease.pointer()
        &&& point.get_timestamp(self.stored_at()).is_some()
        &&& self.stamp() <= point.get_timestamp(self.stored_at()).unwrap()
        &&& self.stored_at().contains(self.lease.initialized_at())
        &&& self.lease.pointer().addr() != 0
    }
}

pub(in crate::queues) type EntryMarker<T> = spec_fn(T) -> CellId;

pub(in crate::queues) open spec fn successor_activation(entry: Option<&EntryRight>) -> Option<(CellId, nat)> {
    match entry { Some(right) => Some(right.activation()), None => None }
}

pub(in crate::queues) ghost struct SuccessorWrite<T> {
    pub(in crate::queues) cell: CellLease<T>,
    pub(in crate::queues) slot: CellId,
    pub(in crate::queues) activation: Option<(CellId, nat)>,
}

pub(in crate::queues) tracked struct StagedSuccessor<T> {
    pub(in crate::queues) lease: ViewAt<BoxLease<T>>,
    pub(in crate::queues) write: Ghost<SuccessorWrite<T>>,
}

impl<T> StagedSuccessor<T> {
    pub(in crate::queues) open spec fn matches(&self, point: AtomicPointsTo<*mut T>) -> bool {
        &&& self.write@.cell.matches(point)
        &&& self.lease.value() == self.write@.cell.lease
        &&& self.write@.cell.stored_at().contains(self.lease.thread_view())
    }
}

pub(in crate::queues) ghost struct LinkHandoff {
    pub(in crate::queues) before_release: AtomicPointsTo<u8>,
    pub(in crate::queues) after_release: AtomicPointsTo<u8>,
    pub(in crate::queues) at_acquire: AtomicPointsTo<u8>,
    pub(in crate::queues) publisher: ThreadView,
    pub(in crate::queues) reader_before: ThreadView,
    pub(in crate::queues) reader_after: ThreadView,
    pub(in crate::queues) release: StoreData,
    pub(in crate::queues) acquire: LoadData,
}

impl LinkHandoff {
    pub(in crate::queues) open spec fn covers(self, slot: CellId, staged: ThreadView, view: ThreadView) -> bool {
        &&& self.after_release.loc() == slot && self.at_acquire.loc() == slot
        &&& self.release.order == Ordering::Release && self.acquire.order == Ordering::Acquire
        &&& self.release.timestamp == self.acquire.timestamp
        &&& self.release.message_view == self.acquire.message_view
        &&& store_release(self.before_release, self.after_release, self.publisher, self.release.message_view, LINK,
            self.release.timestamp, self.release.message_view)
        &&& load_acquire(self.at_acquire, self.reader_before, self.reader_after, LINK,
            self.acquire.timestamp, self.acquire.message_view)
        &&& self.release.message_view.contains(staged)
        &&& view.contains(self.reader_after)
    }
}

pub(in crate::queues) ghost struct SuccessorRead<T> {
    pub(in crate::queues) write: SuccessorWrite<T>,
    pub(in crate::queues) read: LoadData,
    pub(in crate::queues) before: ThreadView,
    pub(in crate::queues) after: ThreadView,
}

impl<T> SuccessorRead<T> {
    pub(in crate::queues) open spec fn matches(self, point: AtomicPointsTo<*mut T>) -> bool {
        &&& self.write.cell.matches(point)
        &&& self.read.order == Ordering::Acquire
        &&& self.read.timestamp == self.write.cell.stamp()
        &&& load_acquire(point, self.before, self.after, self.write.cell.lease.pointer(),
            self.read.timestamp, self.read.message_view)
    }
}

pub(in crate::queues) proof fn successor_store_is_latest<T>(
    prior: AtomicPointsTo<*mut T>, point: AtomicPointsTo<*mut T>, previous: nat, pointer: *mut T,
    before: ThreadView, after: ThreadView, write: StoreData,
)
    requires
        prior.hist().is_max_timestamp(previous),
        prior.get_timestamp(before) matches Some(seen) && previous <= seen,
        store_timestamp_in_view(prior, point, before, after, write.message_view, write.timestamp),
        store_insert_history(prior, point, pointer, write.timestamp, write.message_view),
    ensures
        previous < write.timestamp,
        point.hist().is_max_timestamp(write.timestamp),
        point.hist().get_value(write.timestamp) == Some(pointer),
{
    assert forall|stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
        implies stamp <= write.timestamp by {
        if stamp != write.timestamp {
            assert(prior.hist().contains_timestamp(stamp));
        }
    };
}

} // verus!
