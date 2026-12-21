// verus: proven
//! Exclusive custody for a published reuse cell.

use crate::box_lease::BoxLease;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

pub(in crate::queues) tracked struct CellLease<T> {
    pub(in crate::queues) lease: BoxLease<T>,
    pub(in crate::queues) write: Ghost<(CellId, nat, ThreadView)>,
}

impl<T> CellLease<T> {
    pub(in crate::queues) open spec fn loc(&self) -> CellId { self.write@.0 }

    pub(in crate::queues) open spec fn stamp(&self) -> nat { self.write@.1 }

    pub(in crate::queues) open spec fn stored_at(&self) -> ThreadView { self.write@.2 }

    pub(in crate::queues) open spec fn value(&self) -> T { self.lease.value() }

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

} // verus!
