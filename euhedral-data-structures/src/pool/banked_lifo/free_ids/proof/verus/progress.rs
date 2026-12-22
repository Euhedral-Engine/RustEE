// verus: proven
//! Physical value changes that drive retries on one bitmap word.

use crate::pool::banked_lifo::trusted::id_model::word_ids;
use crate::pool::trusted::history::contiguous;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, group_view_history, load_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) tracked struct ObservedWord {
    pub tracked sample: word_ids::samples,
    pub ghost point: AtomicPointsTo<u64>,
    pub ghost view: ThreadView,
}

impl ObservedWord {
    pub(in crate::pool::banked_lifo) open spec fn at(self) -> nat { self.sample.element().0 }

    pub(in crate::pool::banked_lifo) open spec fn bits(self) -> u64 { self.sample.element().1 }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(self, word: InstanceId, loc: CellId) -> bool {
        &&& self.sample.instance_id() == word
        &&& self.point.loc() == loc
        &&& self.point.hist().get_value(self.at()) == Some(self.bits())
        &&& self.point.get_timestamp(self.view).is_some()
        &&& self.at() <= self.point.get_timestamp(self.view).unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn changed_since(
        tracked &self, tracked previous: &Self, entered: ThreadView, first: nat, last: nat,
    ) -> (conflict: WordConflict)
        requires
            self.witnessed(self.sample.instance_id(), previous.point.loc()),
            previous.witnessed(self.sample.instance_id(), previous.point.loc()),
            entered.contains(previous.view), previous.bits() != self.bits(),
            load_timestamp_in_view(self.point, entered, self.view, self.at()),
            self.point.hist().get_value(previous.at()) == Some(previous.bits()),
            contiguous(self.point.hist(), first, last),
        ensures
            conflict.point == self.point,
            previous.at() < conflict.at <= self.at(),
            conflict.changed(),
    {
        previous.point.get_timestamp_monotonic(entered, previous.view);
        previous.point.get_timestamp_loc(self.point, entered);
        assert(previous.at() < self.at());
        let at = changing_write(self.point.hist(), first, last, previous.at(), self.at());
        WordConflict { point: self.point, at }
    }
}

pub(in crate::pool::banked_lifo) ghost struct WordConflict {
    pub point: AtomicPointsTo<u64>,
    pub at: nat,
}

impl WordConflict {
    pub(in crate::pool::banked_lifo) open spec fn changed(self) -> bool {
        let h = self.point.hist();
        let previous = (self.at - 1) as nat;
        &&& 0 < self.at
        &&& h.contains_timestamp(previous) && h.contains_timestamp(self.at)
        &&& h.value(previous) != h.value(self.at)
    }

    pub(in crate::pool::banked_lifo) open spec fn bounds_prefix(
        self, initial: nat, retries: nat,
    ) -> bool {
        forall|cutoff: nat| #[trigger] unchanged_after(self.point.hist(), cutoff) ==>
            initial + retries <= cutoff
    }

    pub(in crate::pool::banked_lifo) proof fn bound_prefix(self, initial: nat, retries: nat)
        requires self.changed(), initial + retries <= self.at,
        ensures self.bounds_prefix(initial, retries),
    {
        assert forall|cutoff: nat| #[trigger] unchanged_after(self.point.hist(), cutoff)
            implies initial + retries <= cutoff by {
            self.within_unchanging_suffix(initial, retries, cutoff);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn within_unchanging_suffix(
        self, initial: nat, retries: nat, cutoff: nat,
    )
        requires
            self.changed(), initial + retries <= self.at,
            unchanged_after(self.point.hist(), cutoff),
        ensures initial + retries <= cutoff,
    {
        if cutoff < self.at {
            assert(self.point.hist().value(self.at) ==
                self.point.hist().value((self.at - 1) as nat));
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn unchanged_after(history: AtomicHistory<u64>, cutoff: nat) -> bool {
    forall|at: nat| 0 < at && cutoff < at && history.contains_timestamp((at - 1) as nat)
        && history.contains_timestamp(at) ==> #[trigger] history.value(at) == history.value((at - 1) as nat)
}

proof fn changing_write(history: AtomicHistory<u64>, first: nat, last: nat, before: nat, after: nat) -> (at: nat)
    requires
        contiguous(history, first, last), first <= before < after <= last,
        history.value(before) != history.value(after),
    ensures before < at <= after, history.contains_timestamp(at) && history.contains_timestamp((at - 1) as nat),
        history.value(at) != history.value((at - 1) as nat),
    decreases after - before,
{
    let prior = (after - 1) as nat;
    if history.value(prior) != history.value(after) {
        after
    } else {
        changing_write(history, first, last, before, prior)
    }
}

} // verus!
