// verus: proven
//! Logical ring positions in the modification order of one native cursor.

use super::chunk_reuse::counter;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct CursorObservation {
    pub(in crate::queues) location: CellId,
    pub(in crate::queues) position: int,
    pub(in crate::queues) read: LoadData,
}

pub(in crate::queues) ghost struct CountSamples {
    pub(in crate::queues) first_tail: CursorObservation,
    pub(in crate::queues) head: CursorObservation,
    pub(in crate::queues) retry_tail: Option<CursorObservation>,
}

impl CountSamples {
    pub(in crate::queues) open spec fn valid(self, max: usize, head: CellId, tail: CellId) -> bool {
        &&& self.first_tail.location == tail && self.head.location == head
        &&& self.first_tail.read.order == Ordering::Acquire && self.head.read.order == Ordering::Acquire
        &&& self.retry_tail.is_some() == (counter(self.first_tail.position).wrapping_sub(counter(self.head.position)) > max)
        &&& self.retry_tail matches Some(retry) ==> retry.location == tail && retry.read.order == Ordering::Acquire
    }

    pub(in crate::queues) open spec fn count(self, max: usize) -> usize {
        let first = counter(self.first_tail.position).wrapping_sub(counter(self.head.position));
        if first <= max {
            first
        } else if let Some(retry) = self.retry_tail {
            let second = counter(retry.position).wrapping_sub(counter(self.head.position));
            if second <= max { second } else { 0 }
        } else {
            0
        }
    }
}

pub(in crate::queues) tracked struct CursorHistory {
    pub(in crate::queues) point: AtomicPointsTo<usize>,
    pub(in crate::queues) positions: Ghost<Map<nat, int>>,
    pub(in crate::queues) latest: Ghost<nat>,
}

impl CursorHistory {
    pub(in crate::queues) open spec fn loc(&self) -> CellId { self.point.loc() }

    pub(in crate::queues) open spec fn stamp(&self) -> nat { self.latest@ }

    pub(in crate::queues) open spec fn position(&self, stamp: nat) -> int {
        self.positions@[stamp]
    }

    pub(in crate::queues) open spec fn tip(&self) -> int {
        self.position(self.stamp())
    }

    pub(in crate::queues) open spec fn has(&self, stamp: nat) -> bool {
        self.positions@.contains_key(stamp)
    }

    pub(in crate::queues) open spec fn message(&self, stamp: nat) -> ThreadView {
        self.point.hist().thread_view(stamp)
    }

    pub(in crate::queues) open spec fn seen(&self, view: ThreadView, stamp: nat) -> bool {
        self.point.get_timestamp(view) matches Some(visible) && stamp <= visible
    }

    pub(in crate::queues) open spec fn valid(&self) -> bool {
        let history = self.point.hist();
        &&& history.is_max_timestamp(self.stamp())
        &&& self.seen(self.message(self.stamp()), self.stamp())
        &&& self.positions@.dom() =~= history.dom()
        &&& forall|stamp: nat| #[trigger] self.has(stamp) ==>
            0 <= self.position(stamp)
                && history.get_value(stamp) == Some(counter(self.position(stamp)))
        &&& forall|a: nat, b: nat| #![trigger self.has(a), self.has(b)]
            self.has(a) && self.has(b) && a < b ==> self.position(a) < self.position(b)
    }

    pub(in crate::queues) proof fn position_at_most_tip(&self, stamp: nat)
        requires self.valid(), self.has(stamp),
        ensures stamp <= self.stamp(), self.position(stamp) <= self.tip(),
    {
        assert(self.has(self.stamp()));
        assert(self.point.hist().contains_timestamp(stamp));
    }

    pub(in crate::queues) proof fn initial(
        tracked point: AtomicPointsTo<usize>, stamp: nat, view: ThreadView,
    ) -> (tracked cursor: Self)
        requires
            point.hist().is_singleton(stamp, (0, view)),
            point.get_timestamp(view) == Some(stamp),
        ensures
            cursor.valid(), cursor.point == point, cursor.stamp() == stamp,
            cursor.tip() == 0, cursor.message(stamp) == view,
    {
        let tracked cursor = Self {
            point,
            positions: Ghost(Map::empty().insert(stamp, 0int)),
            latest: Ghost(stamp),
        };
        assert forall |at: nat| #[trigger] cursor.has(at)
            implies 0 <= cursor.position(at)
                && point.hist().get_value(at) == Some(counter(cursor.position(at))) by {
            assert(at == stamp);
            assert(counter(0) == 0);
        };
        cursor
    }

    pub(in crate::queues) proof fn read_position(
        &self, found: usize, observation: LoadData, before: ThreadView, after: ThreadView,
        floor: nat,
    )
        requires
            self.valid(), self.has(floor), self.seen(before, floor),
            if observation.order == Ordering::Acquire {
                load_acquire(self.point, before, after, found, observation.timestamp, observation.message_view)
            } else {
                load_relaxed(self.point, before, after, found, observation.timestamp, observation.message_view)
            },
        ensures
            self.has(observation.timestamp),
            floor <= observation.timestamp <= self.stamp(),
            self.position(floor) <= self.position(observation.timestamp) <= self.tip(),
            found == counter(self.position(observation.timestamp)),
            self.seen(after, observation.timestamp),
            floor == self.stamp() ==> observation.timestamp == self.stamp(),
            observation.order == Ordering::Acquire ==> after.contains(self.message(observation.timestamp)),
    {
        let at = observation.timestamp;
        assert(self.point.hist().contains_timestamp(at));
        assert(self.has(at));
        assert(self.has(self.stamp()));
        assert(self.point.hist().get_value(at) == Some(found));
    }

    pub(in crate::queues) open spec fn next_after(&self, prior: Self, published: ThreadView) -> bool {
        &&& self.valid()
        &&& self.loc() == prior.loc()
        &&& prior.stamp() < self.stamp()
        &&& self.tip() == prior.tip() + 1
        &&& self.message(self.stamp()) == published
        &&& forall|stamp: nat| #[trigger] self.has(stamp) <==> (prior.has(stamp) || stamp == self.stamp())
        &&& forall|stamp: nat| #[trigger] prior.has(stamp) ==>
            self.position(stamp) == prior.position(stamp)
                && self.message(stamp) == prior.message(stamp)
    }

    pub(in crate::queues) proof fn advance(
        prior: Self, tracked next: AtomicPointsTo<usize>, value: usize,
        before: ThreadView, after: ThreadView, receipt: StoreData,
    ) -> (tracked updated: Self)
        requires
            prior.valid(), prior.seen(before, prior.stamp()),
            value == counter(prior.tip() + 1),
            receipt.order == Ordering::Release,
            store_release(prior.point, next, before, after, value, receipt.timestamp, receipt.message_view),
        ensures
            updated.next_after(prior, after),
            updated.point == next,
            updated.stamp() == receipt.timestamp,
    {
        let stamp = receipt.timestamp;
        assert(prior.stamp() < stamp);
        let tracked updated = Self {
            point: next,
            positions: Ghost(prior.positions@.insert(stamp, prior.tip() + 1)),
            latest: Ghost(stamp),
        };
        assert(prior.has(prior.stamp()));
        assert(next.hist().is_max_timestamp(stamp)) by {
            assert forall |at: nat| #[trigger] next.hist().contains_timestamp(at) implies at <= stamp by {
                if at != stamp {
                    assert(prior.point.hist().contains_timestamp(at));
                }
            };
        };
        assert forall |at: nat| #[trigger] updated.has(at) implies 0 <= updated.position(at)
            && next.hist().get_value(at) == Some(counter(updated.position(at))) by {
            if at != stamp {
                assert(prior.has(at));
                assert(next.hist().get(at) == prior.point.hist().get(at));
            }
        };
        assert forall |a: nat, b: nat| #![trigger updated.has(a), updated.has(b)]
            updated.has(a) && updated.has(b) && a < b implies updated.position(a) < updated.position(b) by {
            assert(b <= stamp);
            if b != stamp {
                assert(prior.has(a) && prior.has(b));
            } else {
                assert(prior.has(a));
                assert(a <= prior.stamp());
            }
        };
        updated
    }
}

} // verus!
