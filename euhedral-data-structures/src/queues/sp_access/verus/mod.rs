// verus: proven
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, StoreData, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use crate::queues::verus::sp_credit::represents;

verus! {

broadcast use group_view_history;

/// The sole writer's logical positions, keyed by actual head writes.
pub(in crate::queues) tracked struct HeadRight {
    pub(super) point: AtomicPointsTo<i64>,
    pub(super) logical: Ghost<Map<nat, int>>,
    pub(super) tip: Ghost<nat>,
}

impl HeadRight {
    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<i64> {
        self.point
    }

    pub(in crate::queues) closed spec fn positions(self) -> Map<nat, int> {
        self.logical@
    }

    pub(in crate::queues) closed spec fn tip(self) -> nat {
        self.tip@
    }

    /// Releases the word right when the caller uses this word as an epoch.
    pub(in crate::queues) proof fn into_epoch(tracked self) -> (tracked word: AtomicPointsTo<i64>)
        ensures word == self.word(),
    {
        self.point
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.word().hist().is_max_timestamp(self.tip())
        &&& self.positions().dom() == self.word().hist().dom()
        &&& forall|stamp: nat| #[trigger] self.positions().contains_key(stamp) ==>
            represents(self.word().hist().value(stamp), self.positions()[stamp])
        &&& forall|older: nat, newer: nat|
            #![trigger self.positions()[older], self.positions()[newer]]
            0 <= older <= newer && self.positions().contains_key(older)
            && self.positions().contains_key(newer) ==>
                self.positions()[older] <= self.positions()[newer]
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
        &&& right.word().loc() == self.head
        &&& right.positions().contains_key(self.stamp)
        &&& right.positions()[self.stamp] == self.position
        &&& right.word().get_timestamp(self.seen).is_some()
        &&& self.stamp <= right.word().get_timestamp(self.seen).unwrap()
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

pub(in crate::queues) ghost struct EntryPublication {
    pub read: LoadData,
    pub after_read: ThreadView,
    pub write: Option<StoreData>,
}

pub(in crate::queues) ghost struct CreditRenewal {
    pub sampled: i64,
    pub read: LoadData,
    pub floor: HeadFloor,
    pub epoch_write: Option<StoreData>,
}

/// The head floor published by this activation's single entry write.
pub(in crate::queues) ghost struct EntryWrite {
    pub stamp: nat,
    pub floor: HeadFloor,
}

/// Custody of the marker and its current activation.
pub(in crate::queues) tracked struct EntryRight {
    pub(super) point: AtomicPointsTo<bool>,
    pub(super) reset: Ghost<nat>,
    pub(super) reset_seen: Ghost<ThreadView>,
    pub(super) initial_entered: Ghost<bool>,
    pub(super) start: Ghost<int>,
    pub(super) entry: Ghost<Option<EntryWrite>>,
}

impl EntryRight {
    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<bool> {
        self.point
    }

    pub(in crate::queues) closed spec fn reset(self) -> nat {
        self.reset@
    }

    pub(in crate::queues) closed spec fn reset_seen(self) -> ThreadView {
        self.reset_seen@
    }

    pub(in crate::queues) closed spec fn initial_entered(self) -> bool {
        self.initial_entered@
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start@
    }

    pub(in crate::queues) closed spec fn entry(self) -> Option<EntryWrite> {
        self.entry@
    }

    pub(in crate::queues) open spec fn activation(self) -> (CellId, nat) {
        (self.word().loc(), self.reset())
    }

    pub(in crate::queues) open spec fn latest(self) -> nat {
        match self.entry() {
            Some(write) => write.stamp,
            None => self.reset(),
        }
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.word().hist().get_value(self.reset()) == Some(self.initial_entered())
        &&& self.word().hist().is_max_timestamp(self.latest())
        &&& self.word().get_timestamp(self.reset_seen()).is_some()
        &&& self.reset() <= self.word().get_timestamp(self.reset_seen()).unwrap()
        &&& forall|stamp: nat| #[trigger] self.word().hist().contains_timestamp(stamp)
            && self.reset() < stamp ==> stamp == self.latest()
        &&& match self.entry() {
            Some(write) => {
                &&& !self.initial_entered()
                &&& self.reset() < write.stamp
                &&& write.floor.position == self.start()
                &&& self.word().hist().get_value(write.stamp) == Some(true)
                &&& self.word().hist().thread_view(write.stamp).contains(write.floor.seen)
            }
            None => true,
        }
    }
}

/// The sole producer's credit origin and cached entry for its current activation.
pub(in crate::queues) tracked struct EntryCache {
    pub(super) ghost marker: Option<(CellId, nat)>,
    pub(super) ghost start: int,
    pub(super) ghost floor: Option<HeadFloor>,
    pub(super) ghost renewed: Option<HeadFloor>,
}

impl EntryCache {
    pub(in crate::queues) closed spec fn marker(self) -> Option<(CellId, nat)> {
        self.marker
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start
    }

    pub(in crate::queues) closed spec fn floor(self) -> Option<HeadFloor> {
        self.floor
    }

    pub(in crate::queues) closed spec fn renewed(self) -> Option<HeadFloor> {
        self.renewed
    }

    pub(in crate::queues) open spec fn matches(self, entry: EntryRight, waiting: bool) -> bool {
        &&& self.marker() == Some(entry.activation())
        &&& self.start() == entry.start()
        &&& !entry.initial_entered()
        &&& waiting == self.floor().is_none()
        &&& self.floor().is_some() ==> {
            &&& entry.entry().is_some()
            &&& self.floor().unwrap() == entry.entry().unwrap().floor
        }
    }

    pub(in crate::queues) open spec fn origin(self) -> HeadFloor {
        match self.renewed() {
            Some(renewal) => renewal,
            None => self.floor().unwrap(),
        }
    }

    pub(in crate::queues) open spec fn entered(self, head: HeadRight, entry: Option<&EntryRight>) -> bool {
        &&& match entry {
            Some(right) => right.valid() && self.matches(*right, false),
            None => self.marker().is_none(),
        }
        &&& self.floor().is_some()
        &&& self.floor().unwrap().position == self.start()
        &&& self.floor().unwrap().matches(head)
        &&& self.origin().matches(head)
        &&& self.start() <= self.origin().position
    }
}

pub(super) broadcast proof fn head_fields(value: HeadRight)
    ensures
        #![trigger value.word()]
        #![trigger value.positions()]
        #![trigger value.tip()]
        value.word() == value.point,
        value.positions() == value.logical@,
        value.tip() == value.tip@,
{
}

pub(super) broadcast proof fn marker_fields(value: EntryRight)
    ensures
        #![trigger value.word()]
        #![trigger value.reset()]
        #![trigger value.reset_seen()]
        #![trigger value.initial_entered()]
        #![trigger value.start()]
        #![trigger value.entry()]
        value.word() == value.point,
        value.reset() == value.reset@,
        value.reset_seen() == value.reset_seen@,
        value.initial_entered() == value.initial_entered@,
        value.start() == value.start@,
        value.entry() == value.entry@,
{
}

pub(super) broadcast proof fn cache_fields(value: EntryCache)
    ensures
        #![trigger value.marker()]
        #![trigger value.start()]
        #![trigger value.floor()]
        #![trigger value.renewed()]
        value.marker() == value.marker,
        value.start() == value.start,
        value.floor() == value.floor,
        value.renewed() == value.renewed,
{
}

pub(super) broadcast group group_access_fields {
    head_fields,
    marker_fields,
    cache_fields,
}

} // verus!
