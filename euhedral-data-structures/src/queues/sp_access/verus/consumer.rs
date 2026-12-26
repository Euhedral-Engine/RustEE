// verus: proven
//! Consumer head receipts and progress across batch operations.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_relaxed, store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use crate::queues::verus::sp_credit::{published_latest, represents, sees_latest};

verus! {

broadcast use group_view_history;

/// The sole writer's logical positions, keyed by actual head writes.
pub(in crate::queues) tracked struct HeadRight {
    pub(in crate::queues::sp_access) point: AtomicPointsTo<i64>,
    pub(in crate::queues::sp_access) logical: Ghost<Map<nat, int>>,
    pub(in crate::queues::sp_access) tip: Ghost<nat>,
}

pub(in crate::queues) type HeadParts = (AtomicPointsTo<i64>, (Ghost<Map<nat, int>>, Ghost<nat>));

impl HeadRight {
    pub(in crate::queues) closed spec fn from_parts(parts: HeadParts) -> Self {
        Self { point: parts.0, logical: parts.1.0, tip: parts.1.1 }
    }

    pub(in crate::queues) proof fn original_word(parts: HeadParts)
        ensures Self::from_parts(parts).word() == parts.0,
    {}

    pub(in crate::queues) proof fn unpack(tracked parts: HeadParts) -> (tracked right: Self)
        ensures right == Self::from_parts(parts),
    {
        let tracked (point, (logical, tip)) = parts;
        Self { point, logical, tip }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: HeadParts)
        ensures Self::from_parts(parts) == self,
    {
        (self.point, (self.logical, self.tip))
    }

    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<i64> {
        self.point
    }

    pub(in crate::queues) proof fn borrow_word(tracked &self) -> (tracked point: &AtomicPointsTo<i64>)
        ensures *point == self.word(),
    {
        &self.point
    }

    pub(in crate::queues::sp_access) proof fn expose_word(&self)
        ensures self.word() == self.point,
    {}

    pub(in crate::queues::sp_access) proof fn record_head_release(
        tracked &mut self, prior: Self, value: i64, position: int,
        before: ThreadView, after: ThreadView, write: StoreData,
    )
        requires
            prior.valid(),
            prior.positions()[prior.tip()] <= position,
            represents(value, position), position % 2 == 0,
            sees_latest(prior.word(), before, prior.tip()),
            write.order == Ordering::Release,
            store_release(prior.word(), old(self).word(), before, after,
                value, write.timestamp, write.message_view),
        ensures
            final(self).valid(),
            final(self).word() == old(self).word(),
            final(self).positions() == prior.positions().insert(write.timestamp, position),
            final(self).tip() == write.timestamp,
            prior.tip() < write.timestamp,
            sees_latest(final(self).word(), after, write.timestamp),
    {
        published_latest(prior.point, self.point, before, after, value, prior.tip(), write);
        assert(prior.tip@ < write.timestamp);
        self.logical = Ghost(prior.logical@.insert(write.timestamp, position));
        self.tip = Ghost(write.timestamp);
        assert forall|stamp: nat| #[trigger] self.point.hist().contains_timestamp(stamp)
            implies stamp <= write.timestamp by {
            if stamp != write.timestamp {
                assert(prior.point.hist().contains_timestamp(stamp));
            }
        }
        assert(self.logical@.dom() =~= self.point.hist().dom());
        assert forall|stamp: nat| #[trigger] self.logical@.contains_key(stamp) implies {
            &&& represents(self.point.hist().value(stamp), self.logical@[stamp])
            &&& self.logical@[stamp] % 2 == 0
        } by {
            if stamp != write.timestamp {
                assert(prior.logical@.contains_key(stamp));
            }
        }
        assert forall|older: nat, newer: nat|
            #![trigger self.logical@[older], self.logical@[newer]]
            older <= newer && self.logical@.contains_key(older)
            && self.logical@.contains_key(newer) implies
                self.logical@[older] <= self.logical@[newer] by {
            if older != write.timestamp {
                if newer == write.timestamp {
                    assert(prior.logical@.contains_key(older));
                    assert(prior.point.hist().contains_timestamp(older));
                    assert(older <= prior.tip@);
                    assert(prior.logical@[older] <= prior.logical@[prior.tip@]);
                } else {
                    assert(prior.logical@.contains_key(older));
                    assert(prior.logical@.contains_key(newer));
                    assert(prior.logical@[older] <= prior.logical@[newer]);
                }
            } else {
                assert(self.point.hist().contains_timestamp(newer));
                assert(newer <= write.timestamp);
                assert(newer == write.timestamp);
            }
        }
    }

    pub(in crate::queues) closed spec fn positions(self) -> Map<nat, int> {
        self.logical@
    }

    pub(in crate::queues) closed spec fn tip(self) -> nat {
        self.tip@
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.word().hist().is_max_timestamp(self.tip())
        &&& self.positions().dom() == self.word().hist().dom()
        &&& forall|stamp: nat| #[trigger] self.positions().contains_key(stamp) ==> {
            &&& represents(self.word().hist().value(stamp), self.positions()[stamp])
            &&& self.positions()[stamp] % 2 == 0
        }
        &&& forall|older: nat, newer: nat|
            #![trigger self.positions()[older], self.positions()[newer]]
            0 <= older <= newer && self.positions().contains_key(older)
            && self.positions().contains_key(newer) ==>
                self.positions()[older] <= self.positions()[newer]
    }
}

/// The exact word and view read from the bounded consumer head.
pub(in crate::queues) ghost struct HeadSample {
    pub head: HeadRight,
    pub word: i64,
    pub ticket: int,
    pub before: ThreadView,
    pub after: ThreadView,
    pub read: LoadData,
}

impl HeadSample {
    pub(in crate::queues) open spec fn at(
        self, cell: CellId, ticket: int, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.head.valid()
        &&& self.head.word().loc() == cell
        &&& self.ticket == ticket
        &&& self.before == before &&& self.after == after
        &&& self.read.order == Ordering::Relaxed
        &&& self.read.timestamp == self.head.tip()
        &&& self.head.positions()[self.read.timestamp] == 2 * ticket
        &&& self.head.word().hist().get(self.read.timestamp) == Some((self.word, self.read.message_view))
        &&& load_relaxed(self.head.word(), before, after, self.word, self.read.timestamp, self.read.message_view)
    }
}

/// Logical progress between the consumer's initial load and its last Release.
pub(in crate::queues) ghost struct ConsumerPosition {
    pub word: CellId,
    pub first: int,
    pub published_stamp: nat,
    pub limit: u64,
    pub completed: u64,
    pub pending: bool,
}

impl ConsumerPosition {
    pub(in crate::queues) open spec fn logical(self) -> int {
        self.first + 2 * (self.completed as int + if self.pending { 1int } else { 0int })
    }
}

/// Private cursor state. A pending transfer must be accepted or restored before
/// normal publication.
pub(in crate::queues) tracked struct HeadCursor {
    pub(in crate::queues::sp_access) ghost position: ConsumerPosition,
}

impl HeadCursor {
    pub(in crate::queues) closed spec fn position(self) -> ConsumerPosition {
        self.position
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        let pos = self.position();
        &&& pos.first % 2 == 0
        &&& pos.completed <= pos.limit
        &&& pos.pending ==> pos.completed < pos.limit
    }

    pub(in crate::queues) open spec fn at(self, ticket: i64) -> bool {
        self.valid() && represents(ticket, self.position().logical())
    }

    pub(in crate::queues) open spec fn current_for(self, right: HeadRight) -> bool {
        let pos = self.position();
        &&& right.valid()
        &&& pos.word == right.word().loc()
        &&& pos.published_stamp == right.tip()
        &&& right.positions()[right.tip()] <= pos.logical()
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

    pub(in crate::queues::sp_access) proof fn new(activation: (CellId, nat), floor: HeadFloor) -> (tracked boundary: Self)
        ensures boundary.activation() == activation, boundary.floor() == floor,
    {
        Self { marker: activation.0, reset: activation.1, floor }
    }
}

pub(in crate::queues::sp_access) broadcast proof fn head_fields(value: HeadRight)
    ensures
        #![trigger value.word()]
        #![trigger value.positions()]
        #![trigger value.tip()]
        value.word() == value.point,
        value.positions() == value.logical@,
        value.tip() == value.tip@,
{
}

pub(in crate::queues::sp_access) broadcast proof fn consumer_fields(cursor: HeadCursor)
    ensures #[trigger] cursor.position() == cursor.position,
{
}

} // verus!
