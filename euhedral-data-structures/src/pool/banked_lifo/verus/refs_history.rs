// verus: proven
//! History regions for private reference counts that can be reused.

use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::store_insert_history;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub ghost struct RefRegion {
    pub first: nat,
    pub last: nat,
}

impl RefRegion {
    pub open spec fn covers(self, history: AtomicHistory<u64>) -> bool {
        &&& self.first <= self.last
        &&& history.is_max_timestamp(self.last)
        &&& forall|time: nat| self.first <= time <= self.last ==> #[trigger] history.contains_timestamp(time)
        &&& forall|time: nat| self.first <= time <= self.last ==> (#[trigger] history.value(time) == 0
            <==> history.value(self.last) == 0)
        &&& forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < self.last && history.value(time) != 0 ==> history.contains_timestamp(time + 1)
    }
}

pub proof fn initial_ref_region(point: AtomicPointsTo<u64>, at: nat, view: ThreadView)
    requires point.hist().is_singleton(at, (0, view)),
    ensures (RefRegion { first: at, last: at }).covers(point.hist()),
{
    assert forall|time: nat| #[trigger] point.hist().contains_timestamp(time) implies time == at by {}
}

/// A writer that observes the previous final zero starts a new region at its release store.
pub proof fn publish_region(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, old: RefRegion,
    count: u64, at: nat, view: ThreadView, message: ThreadView,
) -> (new: RefRegion)
    requires
        old.covers(before.hist()), before.hist().value(old.last) == 0, count != 0,
        before.get_timestamp(view).is_some(),
        old.first <= before.get_timestamp(view).unwrap() < at,
        store_insert_history(before, after, count, at, message),
    ensures new.covers(after.hist()), new.first == at, new.last == at,
{
    if at <= old.last {
        assert(before.hist().contains_timestamp(at));
    }
    assert(at > old.last);
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= at by {
        if time != at {
            assert(before.hist().contains_timestamp(time));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time)
        && time < at && after.hist().value(time) != 0 implies after.hist().contains_timestamp(time + 1) by {
        assert(before.hist().contains_timestamp(time));
        assert(before.hist().value(time) == after.hist().value(time));
        assert(time < old.last);
        assert(before.hist().contains_timestamp(time + 1));
    }
    RefRegion { first: at, last: at }
}

/// A positive RMW observes the current count. A zero no-op may instead fill a historical gap.
pub proof fn apply_ref_update(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, old: RefRegion,
    value: u64, next: u64, event: UpdateData,
) -> (new: RefRegion)
    requires
        old.covers(before.hist()),
        before.hist().contains_timestamp(event.load_timestamp),
        before.hist().value(event.load_timestamp) == value,
        value == 0 ==> next == 0,
        store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
    ensures
        new.covers(after.hist()),
        value != 0 ==> event.load_timestamp == old.last,
        event.load_timestamp != old.last ==> value == 0 && new == old,
        event.load_timestamp == old.last ==> {
            &&& new.last == old.last + 1
            &&& next == 0 && value != 0 ==> new.first == old.last + 1
            &&& next != 0 || value == 0 ==> new.first == old.first
        },
{
    let read = event.load_timestamp;
    let at = read + 1;
    let old_history = before.hist();
    let history = after.hist();
    assert(read <= old.last);
    assert(!old_history.contains_timestamp(at));
    if read < old.last {
        if old.first <= read {
            assert(old_history.contains_timestamp(at));
        }
        if value != 0 {
            assert(old_history.contains_timestamp(at));
        }
        assert(at < old.first) by {
            if at == old.first {
                assert(old_history.contains_timestamp(at));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time) implies time <= old.last by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < old.last && history.value(time) != 0 implies history.contains_timestamp(time + 1) by {
            assert(time != at);
            assert(old_history.contains_timestamp(time));
            assert(old_history.value(time) == history.value(time));
            assert(old_history.contains_timestamp(time + 1));
        }
        assert(history.value(old.last) == old_history.value(old.last));
        assert forall|time: nat| old.first <= time <= old.last implies #[trigger] history.contains_timestamp(time) by {
            assert(old_history.contains_timestamp(time));
        }
        assert forall|time: nat| old.first <= time <= old.last implies
            (#[trigger] history.value(time) == 0 <==> history.value(old.last) == 0) by {
            assert(old_history.contains_timestamp(time));
            assert(history.value(time) == old_history.value(time));
        }
        assert(old.covers(history));
        old
    } else {
        assert forall|time: nat| #[trigger] history.contains_timestamp(time) implies time <= at by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < at && history.value(time) != 0 implies history.contains_timestamp(time + 1) by {
            if time != old.last {
                assert(old_history.contains_timestamp(time));
                assert(old_history.value(time) == history.value(time));
                assert(old_history.contains_timestamp(time + 1));
            }
        }
        let first = if next == 0 && value != 0 { at } else { old.first };
        assert forall|time: nat| first <= time <= at implies
            (#[trigger] history.value(time) == 0 <==> next == 0) by {
            if time != at {
                assert(old_history.contains_timestamp(time));
                assert(old_history.value(time) == history.value(time));
            }
        }
        assert forall|time: nat| first <= time <= at implies #[trigger] history.contains_timestamp(time) by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        let new = RefRegion { first, last: at };
        assert(new.covers(history));
        new
    }
}

} // verus!
