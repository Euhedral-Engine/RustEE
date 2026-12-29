// verus: proven
//! Physical value changes that drive retries on one bitmap word.

use crate::pool::banked_lifo::trusted::Inventory;
use crate::pool::banked_lifo::trusted::id_model::{changes, word_ids};
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::slot_actors::{
    BitmapFunding, SlotActorCatalog, TransferCounts, claim_limit,
};
use crate::pool::trusted::history::contiguous;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, group_view_history, load_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) tracked struct ObservedWord {
    pub tracked sample: word_ids::samples,
    pub ghost point: AtomicPointsTo<u64>,
    pub ghost view: ThreadView,
    pub tracked snapshot: Option<bitmap_inventory::samples>,
}

impl ObservedWord {
    pub(in crate::pool::banked_lifo) open spec fn at(self) -> nat { self.sample.element().0 }

    pub(in crate::pool::banked_lifo) open spec fn bits(self) -> u64 { self.sample.element().1 }

    pub(in crate::pool::banked_lifo) open spec fn count(self) -> nat { self.sample.element().2 }

    pub(in crate::pool::banked_lifo) open spec fn measured(self, inventory: InstanceId) -> bool {
        let observed = self.snapshot.unwrap();
        &&& self.snapshot.is_some() && observed.instance_id() == inventory
        &&& observed.value().counted() && observed.key() == observed.value().revision
        &&& self.count() <= observed.key()
    }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(self, word: InstanceId, loc: CellId) -> bool {
        &&& self.sample.instance_id() == word
        &&& self.count() == changes(self.point.hist(), self.at()).len()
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
            previous.count() == changes(self.point.hist(), previous.at()).len(),
            self.snapshot.is_some(),
            contiguous(self.point.hist(), first, last),
        ensures
            conflict.point == self.point, previous.count() < self.count(),
            conflict.limit == self.count(), conflict.observed == self.snapshot.unwrap(),
            previous.at() < conflict.at <= self.at(),
            conflict.changed(),
    {
        previous.point.get_timestamp_monotonic(entered, previous.view);
        previous.point.get_timestamp_loc(self.point, entered);
        assert(previous.at() < self.at());
        let at = changing_write(self.point.hist(), first, last, previous.at(), self.at());
        reveal(changes);
        let old = changes(self.point.hist(), previous.at());
        let new = changes(self.point.hist(), self.at());
        assert(new.contains(at) && !old.contains(at));
        assert(old.insert(at).subset_of(new));
        crate::pool::banked_lifo::trusted::lemma_len_subset(old.insert(at), new);
        WordConflict { point: self.point, at, limit: self.count(), observed: self.snapshot.unwrap() }
    }
}

pub(in crate::pool::banked_lifo) ghost struct WordConflict {
    pub point: AtomicPointsTo<u64>,
    pub at: nat,
    pub limit: nat,
    pub observed: bitmap_inventory::samples,
}

impl WordConflict {
    /// Claims and releases change exactly one inventory bit. Aggregate
    /// claims pay for all changes, including releases of earlier claims.
    pub(in crate::pool::banked_lifo) open spec fn charged(self, id: InstanceId, retries: nat) -> bool {
        let snapshot = self.observed.value();
        &&& self.observed.instance_id() == id && snapshot.counted()
        &&& self.observed.key() == snapshot.revision
        &&& retries <= self.limit <= snapshot.revision <= 2 * snapshot.births.len()
    }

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

    pub(in crate::pool::banked_lifo) open spec fn funded(
        self, sponsor: BitmapFunding, observed: Option<TransferCounts>, retries: nat,
    ) -> bool {
        &&& observed.is_some()
        &&& observed.is_some() ==> {
            let calls = observed.unwrap();
            let n = calls.unfinished + calls.returned;
            &&& calls.bounded()
            &&& retries <= self.observed.key() <= 2 * n * claim_limit(sponsor.2.capacity(), n)
        }
    }

    /// Check each failed iteration before the next read. All losses
    /// in this worker's prefix occupy disjoint physical intervals.
    pub(in crate::pool::banked_lifo) proof fn bound_worker(
        self, tracked measured: &ObservedWord, tracked inventory: &Inventory,
        tracked catalog: &SlotActorCatalog, retries: nat, tracked credit: OpenInvariantCredit,
    ) -> (counts: TransferCounts)
        requires
            inventory.valid(), inventory.claim_catalog() == catalog.id(),
            measured.snapshot == Some(self.observed), self.charged(inventory.id(), retries), retries > 0,
        ensures
            counts.bounded(),
            retries <= self.observed.key() <= 2 * counts.entered * claim_limit(catalog.capacity(), counts.entered),
            retries <= 2 * (counts.unfinished + counts.returned) * claim_limit(catalog.capacity(), counts.entered),
        opens_invariants [inventory.namespace()]
    {
        let tracked prior = catalog.inspect().1.get();
        let tracked (Ghost(latest), _) = inventory.funded_sample(credit, measured.snapshot.tracked_borrow(), catalog, &prior);
        latest.rank(catalog.capacity(), retries);
        latest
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
