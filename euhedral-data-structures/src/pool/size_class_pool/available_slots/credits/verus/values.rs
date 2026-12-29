// verus: proven
//! Exact latest-write ownership for the pool's physical value words.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, PAtomicWeakU64, StoreData, load_relaxed, store_relaxed,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::super::{SlotActors, SlotLease};
use crate::pool::banked_lifo::trusted::{
    ActorPhase, LinkDirectory, LinkOwner, SlotActorPermits, owns_write,
};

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

pub(in crate::pool::size_class_pool) tracked struct SlotCustody {
    pub tracked word: ValueOwner,
    pub tracked link: LinkOwner,
    pub tracked actors: SlotActors,
}

impl SlotCustody {
    pub(in crate::pool::size_class_pool) open spec fn ready(
        self, location: CellId, directory: LinkDirectory, catalog: InstanceId, index: nat, view: ThreadView,
    ) -> bool {
        &&& self.word.valid(location)
        &&& self.word.seen(view)
        &&& owns_write(directory, index, self.link, view)
        &&& self.link.payload.is_none()
        &&& self.actors.matches(catalog, ActorPhase::Outside(index as u32))
    }

    pub(in crate::pool::size_class_pool) proof fn seen_after(
        self, location: CellId, directory: LinkDirectory, catalog: InstanceId, index: nat,
        before: ThreadView, after: ThreadView,
    )
        requires self.ready(location, directory, catalog, index, before), after.contains(before),
        ensures self.ready(location, directory, catalog, index, after),
    {
        self.word.seen_after(before, after);
        self.link.point.get_timestamp_monotonic(after, before);
    }
}

pub(in crate::pool::size_class_pool) open spec fn pending_links(
    directory: LinkDirectory, owners: Map<nat, LinkOwner>, from: nat, capacity: nat, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> from <= idx < capacity
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx)
        ==> owns_write(directory, idx, owners[idx], view)
            && owners[idx].payload.is_none()
}

pub(in crate::pool::size_class_pool) open spec fn pending_actors(
    permits: SlotActorPermits, catalog: InstanceId, from: nat, capacity: nat,
) -> bool {
    &&& permits.0.instance_id() == catalog
    &&& permits.1.instance_id() == catalog
    &&& forall|idx: nat| #[trigger] permits.0.dom().contains(idx) <==> from <= idx < capacity
    &&& forall|idx: nat| #[trigger] permits.1.dom().contains(idx) <==> from <= idx < capacity
    &&& forall|idx: nat| #[trigger] permits.0.dom().contains(idx)
        ==> permits.0.map()[idx] == ActorPhase::Outside(idx as u32)
    &&& forall|idx: nat| #[trigger] permits.1.dom().contains(idx)
        ==> permits.1.map()[idx].is_none()
}

pub(in crate::pool::size_class_pool) open spec fn locations(values: Seq<PAtomicWeakU64>) -> Seq<CellId> {
    Seq::new(values.len(), |idx: int| values[idx].loc())
}

pub(in crate::pool::size_class_pool) open spec fn initial_slots(
    values: Seq<PAtomicWeakU64>, directory: LinkDirectory, catalog: InstanceId, owners: Map<nat, SlotCustody>, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> idx < values.len()
    &&& forall|idx: nat| idx < values.len() ==> {
        let owner = #[trigger] owners[idx];
        &&& owner.ready(values[idx as int].loc(), directory, catalog, idx, view)
        &&& owner.word.value == 0
        &&& owner.actors.actor.key() == idx
    }
}

pub(in crate::pool::size_class_pool) open spec fn pending_slots(
    locations: Seq<CellId>, directory: LinkDirectory, catalog: InstanceId, owners: Map<nat, SlotCustody>, word: nat, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> 64 * word <= idx < locations.len()
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx)
        ==> owners[idx].ready(locations[idx as int], directory, catalog, idx, view)
}

pub(in crate::pool::size_class_pool) proof fn extract_slots(
    locations: Seq<CellId>,
    directory: LinkDirectory,
    catalog: InstanceId,
    tracked owners: &mut Map<nat, SlotCustody>,
    word: nat,
    view: ThreadView,
) -> (tracked local: Map<nat, SlotCustody>)
    requires pending_slots(locations, directory, catalog, *old(owners), word, view),
    ensures
        pending_slots(locations, directory, catalog, *final(owners), word + 1, view),
        forall|idx: nat| #[trigger] local.dom().contains(idx) <==> idx < locations.len() && idx / 64 == word,
        forall|idx: nat| #[trigger] local.dom().contains(idx)
            ==> local[idx].ready(locations[idx as int], directory, catalog, idx, view),
{
    let ghost before = *owners;
    let extracted = before.dom().filter(|idx: nat| idx / 64 == word);
    assert(extracted.subset_of(before.dom())) by {
        assert forall|idx: nat| #[trigger] extracted.contains(idx) implies before.dom().contains(idx) by {}
    }
    let tracked local = owners.tracked_remove_keys(extracted);
    assert forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> 64 * (word + 1) <= idx < locations.len() by {}
    assert forall|idx: nat| #[trigger] owners.dom().contains(idx) implies
        owners[idx].ready(locations[idx as int], directory, catalog, idx, view) by {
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

euhedral_weak_memory::objective_tokens!(slot_storage { Instance, ready });

tokenized_state_machine! {
    slot_storage {
        fields {
            #[sharding(variable)]
            pub ready: Map<nat, SlotCustody>,
            #[sharding(storage_map)]
            pub stored: Map<nat, SlotCustody>,
        }

        #[invariant]
        pub fn exactly_ready(&self) -> bool {
            self.ready == self.stored
        }

        init! {
            initialize(owners: Map<nat, SlotCustody>) {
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
            put(idx: nat, owner: SlotCustody) {
                require(!pre.ready.dom().contains(idx));
                deposit stored += [idx => owner];
                update ready = pre.ready.insert(idx, owner);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, owners: Map<nat, SlotCustody>) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, idx: nat) {
            assert(post.ready =~= post.stored);
        }

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, idx: nat, owner: SlotCustody) {
            assert(post.ready =~= post.stored);
        }
    }
}
