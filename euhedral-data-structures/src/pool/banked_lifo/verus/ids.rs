// verus: proven
//! Exclusive storage IDs and release publications for one bitmap word.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::trusted::history::contiguous;

use super::epoch_anchors::EpochAnchorLease;
use super::inventory::bitmap_inventory;

euhedral_weak_memory::objective_tokens!(word_ids {
    Instance,
    free,
    leased,
    samples,
    stamps,
    writes
});

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// A same-word RMW publishes a timestamp without changing availability.
#[verifier::opaque]
pub open spec fn changes(h: AtomicHistory<u64>, through: nat) -> Set<nat> {
    h.dom().filter(|at: nat| 0 < at <= through && h.contains_timestamp((at - 1) as nat)
        && h.value(at) != h.value((at - 1) as nat))
}

pub(in crate::pool::banked_lifo) proof fn first_word(h: AtomicHistory<u64>, first: nat)
    requires h.dom() == set![first],
    ensures changes(h, first).len() == 0,
{
    reveal(changes);
    assert(changes(h, first) =~= Set::empty());
}

pub(in crate::pool::banked_lifo) proof fn contained(
    h: AtomicHistory<u64>, observed: nat, latest: nat,
)
    requires observed <= latest,
    ensures changes(h, observed).len() <= changes(h, latest).len(),
{
    reveal(changes);
    assert(changes(h, observed).subset_of(changes(h, latest)));
    super::lemma_len_subset(changes(h, observed), changes(h, latest));
}

proof fn same_prefix(h: AtomicHistory<u64>, at: nat, bits: u64, view: ThreadView, through: nat)
    requires through < at,
    ensures changes(h.insert(at, bits, view), through) == changes(h, through),
{
    reveal(changes);
    assert(changes(h.insert(at, bits, view), through) =~= changes(h, through)) by {
        assert forall|i: nat| 0 < i <= through implies
            #[trigger] h.get(i) == h.insert(at, bits, view).get(i)
            && h.get((i - 1) as nat) == h.insert(at, bits, view).get((i - 1) as nat) by {}
    }
}

pub(in crate::pool::banked_lifo) proof fn extend_word(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, first: nat, last: nat,
)
    requires
        contiguous(before.hist(), first, last),
        euhedral_weak_memory::atomic_weak::store_insert_history(
            before, after, after.hist().value(last + 1), last + 1, after.hist().thread_view(last + 1)),
    ensures
        changes(after.hist(), last + 1).len() == changes(before.hist(), last).len()
            + if before.hist().value(last) == after.hist().value(last + 1) { 0nat } else { 1nat },
{
    same_prefix(before.hist(), last + 1, after.hist().value(last + 1), after.hist().thread_view(last + 1), last);
    assert(changes(after.hist(), last) == changes(before.hist(), last));
    reveal(changes);
    let prev = changes(after.hist(), last);
    let next = changes(after.hist(), last + 1);
    assert(before.hist().contains_timestamp(last));
    assert(after.hist().value(last) == before.hist().value(last));
    if before.hist().value(last) != after.hist().value(last + 1) {
        assert(!prev.contains(last + 1));
        assert(next =~= prev.insert(last + 1));
    } else {
        assert(next =~= prev);
    }
}

pub open spec fn has_bit(bits: u64, at: u32) -> bool {
    (bits >> at as u64) & 1 == 1
}

pub open spec fn toggle(bits: u64, at: u32, present: bool) -> u64 {
    if present { bits | (1u64 << at as u64) } else { bits & !(1u64 << at as u64) }
}

pub(in crate::pool::banked_lifo) proof fn toggle_bit(bits: u64, at: u32, present: bool)
    requires at < 64,
    ensures
        has_bit(toggle(bits, at, present), at) == present,
        forall|other: u32| other < 64 && other != at ==>
            #[trigger] has_bit(toggle(bits, at, present), other) == has_bit(bits, other),
{
    assert(has_bit(toggle(bits, at, present), at) == present) by (bit_vector)
        requires at < 64,;
    assert forall|other: u32| other < 64 && other != at implies
        #[trigger] has_bit(toggle(bits, at, present), other) == has_bit(bits, other) by {
        assert(has_bit(toggle(bits, at, present), other) == has_bit(bits, other)) by (bit_vector)
            requires at < 64, other < 64, other != at,;
    }
}

pub type IdStamps = Seq<nat>;

pub(in crate::pool::banked_lifo) open spec fn valid_stamps(
    point: AtomicPointsTo<u64>, first: nat, last: nat, bits: u64, stamps: IdStamps,
) -> bool {
    &&& contiguous(point.hist(), first, last)
    &&& point.hist().value(last) == bits
    &&& stamps.len() == 64
    &&& forall|bit: u32| bit < 64 && #[trigger] has_bit(bits, bit) ==> {
        let at = stamps[bit as int];
        &&& first <= at <= last
        &&& has_bit(point.hist().value(at), bit)
        &&& at != first ==> !has_bit(point.hist().value((at - 1) as nat), bit)
        &&& forall|time: nat| point.hist().contains_timestamp(time) && at <= time <= last
            ==> #[trigger] has_bit(point.hist().value(time), bit)
        &&& point.hist().thread_view(last).contains(point.hist().thread_view(at))
    }
}

pub ghost struct OccupationId {
    pub inventory: InstanceId,
    pub index: nat,
    pub birth: nat,
}

pub ghost struct IdRelease {
    pub occupation: OccupationId,
    pub instance: InstanceId,
    pub bit: u32,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub prior: u64,
}

impl IdRelease {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, loc: CellId, instance: InstanceId, bit: u32, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.instance == instance && self.bit == bit
        &&& self.before.loc() == loc && self.after.loc() == loc
        &&& bit < 64 && !has_bit(self.prior, bit)
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& update_success(self.before, self.after, invoked, returned, self.prior,
            toggle(self.prior, bit, true), Ordering::Release, self.event)
    }
}

pub tracked struct IdLease {
    pub(in crate::pool::banked_lifo) tracked occupation: bitmap_inventory::occupations,
    pub(in crate::pool::banked_lifo) tracked census: bitmap_inventory::census,
    pub(in crate::pool::banked_lifo) tracked anchor: Option<EpochAnchorLease>,
    pub(in crate::pool::banked_lifo) tracked token: word_ids::leased,
    pub(in crate::pool::banked_lifo) ghost released_at: nat,
    pub(in crate::pool::banked_lifo) ghost release_view: ThreadView,
}

pub(in crate::pool::banked_lifo) open spec fn registered_anchor(
    occupation: OccupationId, anchor: Option<(InstanceId, nat, nat)>, registration: Option<(InstanceId, int, InstanceId)>,
) -> bool {
    &&& anchor.is_some() == registration.is_some()
    &&& anchor.is_some() ==> anchor.unwrap() == (registration.unwrap().2, occupation.index, occupation.birth)
}

impl IdLease {
    pub(in crate::pool::banked_lifo) open spec fn anchor_id(self) -> Option<(InstanceId, nat, nat)> {
        if self.anchor.is_some() {
            let anchor = self.anchor.unwrap();
            Some((anchor.instance_id(), anchor.key(), anchor.value()))
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn occupation_id(self) -> OccupationId {
        OccupationId {
            inventory: self.occupation.instance_id(), index: self.occupation.key(), birth: self.occupation.value(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn census_matches(self) -> bool {
        &&& self.census.instance_id() == self.occupation_id().inventory
        &&& self.census.key() == self.occupation_id().index
        &&& self.census.value() == self.occupation_id().birth
    }

    pub(in crate::pool::banked_lifo) open spec fn instance_id(self) -> InstanceId {
        self.token.instance_id()
    }

    pub(in crate::pool::banked_lifo) open spec fn bit(self) -> u32 {
        self.token.element()
    }
}

} // verus!

tokenized_state_machine! {
    word_ids {
        fields {
            #[sharding(constant)]
            pub allowed: u64,
            #[sharding(variable)]
            pub free: u64,
            #[sharding(set)]
            pub leased: Set<u32>,
            #[sharding(variable)]
            pub stamps: IdStamps,
            #[sharding(persistent_set)]
            pub samples: Set<(nat, u64, nat)>,
            #[sharding(variable)]
            pub writes: AtomicHistory<u64>,
        }

        #[invariant]
        pub fn partition(&self) -> bool {
            &&& forall|bit: u32| #[trigger] self.leased.contains(bit) ==>
                bit < 64 && has_bit(self.allowed, bit)
            &&& forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(self.free, bit)
                <==> has_bit(self.allowed, bit) && !self.leased.contains(bit))
        }

        #[invariant]
        pub fn samples_match_history(&self) -> bool {
            forall|sample: (nat, u64, nat)| #[trigger] self.samples.contains(sample) ==>
                self.writes.get_value(sample.0) == Some(sample.1)
                && changes(self.writes, sample.0).len() == sample.2
        }

        init! {
            new(bits: u64, first: nat, view: ThreadView) {
                init allowed = bits;
                init free = bits;
                init leased = Set::empty();
                init stamps = Seq::new(64, |_: int| first);
                init samples = Set::empty();
                init writes = AtomicHistory(Map::empty().insert(first, (bits, view)));
            }
        }

        transition! {
            claim(bit: u32) {
                require(bit < 64 && has_bit(pre.free, bit));
                add leased += set { bit };
                update free = toggle(pre.free, bit, false);
            }
        }

        transition! {
            give_back(bit: u32, at: nat) {
                remove leased -= set { bit };
                update free = toggle(pre.free, bit, true);
                update stamps = pre.stamps.update(bit as int, at);
            }
        }

        transition! {
            record_write(at: nat, bits: u64, view: ThreadView) {
                require(!pre.writes.contains_timestamp(at));
                require(forall|t: nat| #[trigger] pre.writes.contains_timestamp(t) ==> t < at);
                update writes = pre.writes.insert(at, bits, view);
            }
        }

        transition! {
            record_sample(at: nat, bits: u64) {
                require(pre.writes.get_value(at) == Some(bits));
                add samples (union)= set { (at, bits, changes(pre.writes, at).len()) };
            }
        }

        property! {
            can_return(bit: u32) {
                have leased >= set { bit };
                assert(bit < 64 && has_bit(pre.allowed, bit) && !has_bit(pre.free, bit));
            }
        }

        property! {
            sample_in_history(observation: (nat, u64, nat)) {
                have samples >= set { observation };
                assert(pre.writes.get_value(observation.0) == Some(observation.1));
                assert(changes(pre.writes, observation.0).len() == observation.2);
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, bits: u64, first: nat, view: ThreadView) {}

        #[inductive(claim)]
        fn claim_inductive(pre: Self, post: Self, bit: u32) {
            toggle_bit(pre.free, bit, false);
        }

        #[inductive(give_back)]
        fn give_back_inductive(pre: Self, post: Self, bit: u32, at: nat) {
            assert(bit < 64 && has_bit(pre.allowed, bit));
            toggle_bit(pre.free, bit, true);
        }

        #[inductive(record_write)]
        fn record_write_inductive(pre: Self, post: Self, at: nat, bits: u64, view: ThreadView) {
            assert forall|sample: (nat, u64, nat)| #[trigger] post.samples.contains(sample)
                implies changes(post.writes, sample.0).len() == sample.2 by {
                assert(pre.writes.contains_timestamp(sample.0));
                same_prefix(pre.writes, at, bits, view, sample.0);
            }
        }

        #[inductive(record_sample)]
        fn record_sample_inductive(pre: Self, post: Self, at: nat, bits: u64) {}
    }
}

verus! {

pub(in crate::pool::banked_lifo) proof fn advance_stamps(
    before: AtomicPointsTo<u64>,
    after: AtomicPointsTo<u64>,
    first: nat,
    last: nat,
    current: u64,
    next: u64,
    stamps: IdStamps,
    changed: Option<(u32, bool)>,
) -> (new: IdStamps)
    requires
        valid_stamps(before, first, last, current, stamps),
        contiguous(after.hist(), first, last + 1),
        after.hist() == before.hist().insert(last + 1, next, after.hist().thread_view(last + 1)),
        after.hist().value(last + 1) == next,
        after.hist().thread_view(last + 1).contains(before.hist().thread_view(last)),
        changed.is_none() ==> current == next,
        changed.is_some() ==> {
            let (bit, set) = changed.unwrap();
            bit < 64 && has_bit(current, bit) != set && next == toggle(current, bit, set)
        },
    ensures
        valid_stamps(after, first, last + 1, next, new),
        new == if changed.is_some() {
            let (bit, set) = changed.unwrap();
            if set { stamps.update(bit as int, last + 1) } else { stamps }
        } else { stamps },
{
    let new = if changed.is_some() {
        let (bit, set) = changed.unwrap();
        toggle_bit(current, bit, set);
        if set { stamps.update(bit as int, last + 1) } else { stamps }
    } else { stamps };
    assert forall|bit: u32| bit < 64 && #[trigger] has_bit(next, bit) implies {
        let at = new[bit as int];
        &&& first <= at <= last + 1
        &&& has_bit(after.hist().value(at), bit)
        &&& at != first ==> !has_bit(after.hist().value((at - 1) as nat), bit)
        &&& forall|time: nat| after.hist().contains_timestamp(time) && at <= time <= last + 1
            ==> #[trigger] has_bit(after.hist().value(time), bit)
        &&& after.hist().thread_view(last + 1).contains(after.hist().thread_view(at))
    } by {
        let at = new[bit as int];
        assert(has_bit(next, bit));
        if at == last + 1 {
            assert(changed == Some((bit, true)));
            assert(after.hist().value(last) == current);
        } else {
            assert(has_bit(current, bit));
            assert(stamps[bit as int] == at);
            assert(after.hist().thread_view(at) == before.hist().thread_view(at));
            assert(before.hist().thread_view(last).contains(before.hist().thread_view(at)));
            assert(after.hist().value(at) == before.hist().value(at));
            if at != first {
                assert(after.hist().value((at - 1) as nat) == before.hist().value((at - 1) as nat));
            }
        }
        assert forall|time: nat| after.hist().contains_timestamp(time) && at <= time <= last + 1
            implies #[trigger] has_bit(after.hist().value(time), bit) by {
            if time != last + 1 {
                assert(stamps[bit as int] == at);
                assert(after.hist().value(time) == before.hist().value(time));
            }
        }
    }
    new
}

} // verus!
