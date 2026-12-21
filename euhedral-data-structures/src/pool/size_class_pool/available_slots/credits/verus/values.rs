// verus: proven
//! Exact latest-write ownership for the pool's physical value words.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, PAtomicWeakU64, StoreData, load_relaxed, store_relaxed,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::super::super::SlotLease;

verus! {

pub(in crate::pool::size_class_pool) tracked struct ValueOwner {
    pub tracked point: AtomicPointsTo<u64>,
    pub ghost at: nat,
    pub ghost value: u64,
}

impl ValueOwner {
    pub(in crate::pool::size_class_pool) open spec fn valid(self, location: CellId) -> bool {
        &&& self.point.loc() == location
        &&& self.point.hist().is_max_timestamp(self.at)
        &&& self.point.hist().value(self.at) == self.value
    }

    pub(in crate::pool::size_class_pool) open spec fn seen(self, view: ThreadView) -> bool {
        self.point.get_timestamp(view).is_some() && self.at <= self.point.get_timestamp(view).unwrap()
    }

    pub(in crate::pool::size_class_pool) proof fn seen_after(self, before: ThreadView, after: ThreadView)
        requires self.seen(before), after.contains(before),
        ensures self.seen(after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }

    pub(in crate::pool::size_class_pool) proof fn record_store(
        prior: ValueOwner,
        tracked point: AtomicPointsTo<u64>,
        before: ThreadView,
        after: ThreadView,
        value: u64,
        write: StoreData,
    ) -> (tracked owner: ValueOwner)
        requires
            prior.valid(prior.point.loc()),
            prior.seen(before),
            store_relaxed(prior.point, point, before, after, value, write.timestamp, write.message_view),
        ensures
            owner.valid(prior.point.loc()),
            owner.seen(after),
            owner.value == value,
    {
        assert(prior.at < write.timestamp);
        assert(point.hist().contains_timestamp(write.timestamp));
        assert forall|at: nat| #[trigger] point.hist().contains_timestamp(at) implies at <= write.timestamp by {
            if at != write.timestamp {
                assert(prior.point.hist().contains_timestamp(at));
                assert(at <= prior.at);
            }
        }
        Self { point, at: write.timestamp, value }
    }

    pub(in crate::pool::size_class_pool) proof fn exact_load(self, before: ThreadView, after: ThreadView, read: u64, at: nat, message: ThreadView)
        requires
            self.valid(self.point.loc()),
            self.seen(before),
            load_relaxed(self.point, before, after, read, at, message),
        ensures read == self.value,
    {
        assert(self.point.hist().contains_timestamp(at));
        assert(at <= self.at);
        assert(self.at <= at);
    }
}

pub(in crate::pool::size_class_pool) open spec fn locations(values: Seq<PAtomicWeakU64>) -> Seq<CellId> {
    Seq::new(values.len(), |idx: int| values[idx].loc())
}

pub(in crate::pool::size_class_pool) open spec fn initial_values(
    values: Seq<PAtomicWeakU64>, owners: Map<nat, ValueOwner>, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> idx < values.len()
    &&& forall|idx: nat| idx < values.len() ==> {
        let owner = #[trigger] owners[idx];
        &&& owner.valid(values[idx as int].loc())
        &&& owner.value == 0
        &&& owner.seen(view)
    }
}

pub(in crate::pool::size_class_pool) open spec fn pending_values(
    locations: Seq<CellId>, owners: Map<nat, ValueOwner>, word: nat, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> 64 * word <= idx < locations.len()
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx)
        ==> owners[idx].valid(locations[idx as int]) && owners[idx].seen(view)
}

pub(in crate::pool::size_class_pool) proof fn extract_values(
    locations: Seq<CellId>,
    tracked owners: &mut Map<nat, ValueOwner>,
    word: nat,
    view: ThreadView,
) -> (tracked local: Map<nat, ValueOwner>)
    requires pending_values(locations, *old(owners), word, view),
    ensures
        pending_values(locations, *final(owners), word + 1, view),
        forall|idx: nat| #[trigger] local.dom().contains(idx) <==> idx < locations.len() && idx / 64 == word,
        forall|idx: nat| #[trigger] local.dom().contains(idx)
            ==> local[idx].valid(locations[idx as int]) && local[idx].seen(view),
{
    let ghost before = *owners;
    let extracted = before.dom().filter(|idx: nat| idx / 64 == word);
    assert(extracted.subset_of(before.dom())) by {
        assert forall|idx: nat| #[trigger] extracted.contains(idx) implies before.dom().contains(idx) by {}
    }
    let tracked local = owners.tracked_remove_keys(extracted);
    assert forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> 64 * (word + 1) <= idx < locations.len() by {}
    assert forall|idx: nat| #[trigger] owners.dom().contains(idx) implies
        owners[idx].valid(locations[idx as int]) && owners[idx].seen(view) by {
        assert(owners[idx] == before[idx]);
    }
    local
}

pub(in crate::pool::size_class_pool) tracked struct PublishedValue {
    pub tracked lease: SlotLease,
    pub ghost view: ThreadView,
}

} // verus!

use verus_state_machines_macros::tokenized_state_machine;

euhedral_weak_memory::objective_tokens!(value_storage { Instance, ready });

tokenized_state_machine! {
    value_storage {
        fields {
            #[sharding(variable)]
            pub ready: Map<nat, ValueOwner>,
            #[sharding(storage_map)]
            pub stored: Map<nat, ValueOwner>,
        }

        #[invariant]
        pub fn exactly_ready(&self) -> bool {
            self.ready == self.stored
        }

        init! {
            initialize(owners: Map<nat, ValueOwner>) {
                init ready = owners;
                init stored = owners;
            }
        }

        transition! {
            take(idx: nat) {
                require(pre.ready.dom().contains(idx));
                withdraw stored -= [idx => pre.ready[idx]];
                update ready = pre.ready.remove(idx);
            }
        }

        transition! {
            put(idx: nat, owner: ValueOwner) {
                require(!pre.ready.dom().contains(idx));
                deposit stored += [idx => owner];
                update ready = pre.ready.insert(idx, owner);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, owners: Map<nat, ValueOwner>) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, idx: nat) {
            assert(post.ready =~= post.stored);
        }

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, idx: nat, owner: ValueOwner) {
            assert(post.ready =~= post.stored);
        }
    }
}
