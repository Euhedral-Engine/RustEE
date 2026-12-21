// verus: proven
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use crate::queues::verus::sp_credit::represents;

verus! {

broadcast use group_view_history;

/// The sole writer's logical positions, keyed by actual head writes.
pub(in crate::queues) tracked struct HeadRight {
    pub point: AtomicPointsTo<i64>,
    pub logical: Ghost<Map<nat, int>>,
    pub tip: Ghost<nat>,
}

impl HeadRight {
    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.point.hist().is_max_timestamp(self.tip@)
        &&& self.logical@.dom() == self.point.hist().dom()
        &&& forall|stamp: nat| #[trigger] self.logical@.contains_key(stamp) ==>
            represents(self.point.hist().value(stamp), self.logical@[stamp])
        &&& forall|older: nat, newer: nat|
            #![trigger self.logical@[older], self.logical@[newer]]
            0 <= older <= newer && self.logical@.contains_key(older)
            && self.logical@.contains_key(newer) ==>
                self.logical@[older] <= self.logical@[newer]
    }
}

/// Evidence that a thread has seen a particular head publication or sample.
pub(in crate::queues) ghost struct HeadFloor {
    pub head: CellId,
    pub stamp: nat,
    pub position: int,
    pub seen: ThreadView,
}

impl HeadFloor {
    pub(in crate::queues) open spec fn matches(self, right: HeadRight) -> bool {
        &&& right.point.loc() == self.head
        &&& right.logical@.contains_key(self.stamp)
        &&& right.logical@[self.stamp] == self.position
        &&& right.point.get_timestamp(self.seen).is_some()
        &&& self.stamp <= right.point.get_timestamp(self.seen).unwrap()
    }
}

/// The consumer's boundary receipt for the exact activation it entered.
pub(in crate::queues) tracked struct BoundaryHead {
    ghost marker: CellId,
    ghost reset: nat,
    ghost floor: HeadFloor,
}

impl BoundaryHead {
    pub(in crate::queues) closed spec fn activation(self) -> (CellId, nat) {
        (self.marker, self.reset)
    }

    pub(in crate::queues) closed spec fn floor(self) -> HeadFloor {
        self.floor
    }

    pub(super) proof fn new(activation: (CellId, nat), floor: HeadFloor) -> (tracked boundary: Self)
        ensures boundary.activation() == activation, boundary.floor() == floor,
    {
        Self { marker: activation.0, reset: activation.1, floor }
    }
}

/// The head floor published by this activation's single entry write.
pub(in crate::queues) ghost struct EntryWrite {
    pub stamp: nat,
    pub floor: HeadFloor,
}

/// Custody of the marker and its current activation.
pub(in crate::queues) tracked struct EntryRight {
    pub point: AtomicPointsTo<bool>,
    pub reset: Ghost<nat>,
    pub reset_seen: Ghost<ThreadView>,
    pub initial_entered: Ghost<bool>,
    pub start: Ghost<int>,
    pub entry: Ghost<Option<EntryWrite>>,
}

impl EntryRight {
    pub(in crate::queues) open spec fn latest(self) -> nat {
        match self.entry@ {
            Some(write) => write.stamp,
            None => self.reset@,
        }
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.point.hist().get_value(self.reset@) == Some(self.initial_entered@)
        &&& self.point.hist().is_max_timestamp(self.latest())
        &&& self.point.get_timestamp(self.reset_seen@).is_some()
        &&& self.reset@ <= self.point.get_timestamp(self.reset_seen@).unwrap()
        &&& forall|stamp: nat| #[trigger] self.point.hist().contains_timestamp(stamp)
            && self.reset@ < stamp ==> stamp == self.latest()
        &&& match self.entry@ {
            Some(write) => {
                &&& !self.initial_entered@
                &&& self.reset@ < write.stamp
                &&& write.floor.position == self.start@
                &&& self.point.hist().get_value(write.stamp) == Some(true)
                &&& self.point.hist().thread_view(write.stamp).contains(write.floor.seen)
            }
            None => true,
        }
    }
}

/// The sole producer's credit origin and cached entry for its current activation.
pub(in crate::queues) tracked struct EntryCache {
    pub ghost marker: Option<(CellId, nat)>,
    pub ghost start: int,
    pub ghost floor: Option<HeadFloor>,
    pub ghost renewed: Option<HeadFloor>,
}

impl EntryCache {
    pub(in crate::queues) open spec fn matches(self, entry: EntryRight, waiting: bool) -> bool {
        &&& self.marker == Some((entry.point.loc(), entry.reset@))
        &&& self.start == entry.start@
        &&& !entry.initial_entered@
        &&& waiting == self.floor.is_none()
        &&& self.floor.is_some() ==> {
            &&& entry.entry@.is_some()
            &&& self.floor.unwrap() == entry.entry@.unwrap().floor
        }
    }

    pub(in crate::queues) open spec fn origin(self) -> HeadFloor {
        match self.renewed {
            Some(renewal) => renewal,
            None => self.floor.unwrap(),
        }
    }

    pub(in crate::queues) open spec fn entered(self, head: HeadRight) -> bool {
        &&& self.floor.is_some()
        &&& self.floor.unwrap().position == self.start
        &&& self.floor.unwrap().matches(head)
        &&& self.origin().matches(head)
        &&& self.start <= self.origin().position
    }
}

} // verus!
