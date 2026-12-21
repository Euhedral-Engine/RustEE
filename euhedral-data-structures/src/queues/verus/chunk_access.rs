// verus: proven
//! Custody of reuse cells and chunk successors.

use crate::box_lease::BoxLease;
use crate::queues::sp_access::verus::EntryRight;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_insert_history, store_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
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
