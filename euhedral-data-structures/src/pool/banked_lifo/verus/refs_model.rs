// verus: proven
//! Exclusive zero ownership and live reference units for a recycled record.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::references::ReferenceCount;
use super::lemma_multiset_empty_len;
use super::refs_history::RefRegion;

euhedral_weak_memory::objective_tokens!(ref_model {
    Instance,
    state,
    refs,
    zero
});

verus! {

broadcast use {group_multiset_axioms, group_view_history, group_thread_view_axioms};

pub ghost struct RefState {
    pub region: RefRegion,
    pub count: nat,
    pub start_view: ThreadView,
}

pub open spec fn units(birth: nat, n: nat) -> Multiset<nat>
    decreases n,
{
    if n == 0 { Multiset::empty() } else { units(birth, (n - 1) as nat).insert(birth) }
}

pub(in crate::pool::banked_lifo) proof fn units_weight(birth: nat, n: nat)
    ensures
        units(birth, n).len() == n,
        forall|generation: nat| #[trigger] units(birth, n).count(generation)
            == if generation == birth { n } else { 0 },
    decreases n,
{
    if n != 0 {
        units_weight(birth, (n - 1) as nat);
        assert(units(birth, n) == units(birth, (n - 1) as nat).insert(birth));
    }
}

proof fn independent_bundle(old: Multiset<nat>, taken: Multiset<nat>, birth: nat)
    requires
        taken.subset_of(old),
        forall|generation: nat| #[trigger] old.count(generation) > 0 ==> generation == birth,
    ensures
        taken.len() <= old.len(),
        forall|generation: nat| #[trigger] taken.count(generation) > 0 ==> generation == birth,
{
    assert(taken.add(old.sub(taken)) =~= old);
}

} // verus!

tokenized_state_machine! {
    ref_model {
        fields {
            #[sharding(variable)]
            pub state: RefState,
            #[sharding(option)]
            pub zero: Option<(nat, ThreadView)>,
            #[sharding(multiset)]
            pub refs: Multiset<nat>,
        }

        #[invariant]
        pub fn count_refs(&self) -> bool {
            self.state.count == self.refs.len()
        }

        #[invariant]
        pub fn only_current_refs(&self) -> bool {
            forall|generation: nat| #[trigger] self.refs.count(generation) > 0
                ==> generation == self.state.region.first
        }

        #[invariant]
        pub fn zero_ownership(&self) -> bool {
            &&& self.zero.is_some() == (self.state.count == 0)
            &&& self.zero.is_some() ==> self.zero.unwrap() == (self.state.region.first, self.state.start_view)
        }

        init! {
            start(first: nat, view: ThreadView) {
                init state = RefState { region: RefRegion { first, last: first }, count: 0, start_view: view };
                init zero = Some((first, view));
                init refs = Multiset::empty();
            }
        }

        transition! {
            publish(previous: (nat, ThreadView), at: nat, count: nat, message: ThreadView) {
                require(count != 0);
                remove zero -= Some(previous);
                add refs += (units(at, count));
                update state = RefState { region: RefRegion { first: at, last: at }, count, start_view: message };
            }
        }

        transition! {
            sample(region: RefRegion) {
                require(region.first == pre.state.region.first);
                update state = RefState { region, ..pre.state };
            }
        }

        transition! {
            take(region: RefRegion) {
                require(pre.state.count != 0 && region.first == pre.state.region.first);
                add refs += { region.first };
                update state = RefState { region, count: pre.state.count + 1, ..pre.state };
            }
        }

        transition! {
            release_some(held: Multiset<nat>, region: RefRegion) {
                require(0 < held.len() < pre.state.count);
                require(region.first == pre.state.region.first);
                remove refs -= (held);
                update state = RefState { region, count: (pre.state.count - held.len()) as nat, ..pre.state };
            }
        }

        transition! {
            release_last(held: Multiset<nat>, region: RefRegion, message: ThreadView) {
                require(0 < held.len() == pre.state.count);
                remove refs -= (held);
                add zero += Some((region.first, message));
                update state = RefState { region, count: 0, start_view: message };
            }
        }

        property! {
            zero_owner(receipt: (nat, ThreadView)) {
                have zero >= Some(receipt);
                assert(pre.state.count == 0);
                assert(receipt == (pre.state.region.first, pre.state.start_view));
            }
        }

        property! {
            live_refs(held: Multiset<nat>, generation: nat) {
                have refs >= (held);
                require(held.count(generation) > 0);
                assert(pre.state.region.first == generation && held.len() <= pre.state.count) by {
                    independent_bundle(pre.refs, held, pre.state.region.first);
                };
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, first: nat, view: ThreadView) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, previous: (nat, ThreadView), at: nat, count: nat, message: ThreadView) {
            units_weight(at, count);
            assert(pre.refs.len() == 0);
            lemma_multiset_empty_len(pre.refs);
        }

        #[inductive(sample)]
        fn sample_inductive(pre: Self, post: Self, region: RefRegion) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, region: RefRegion) {}

        #[inductive(release_some)]
        fn release_some_inductive(pre: Self, post: Self, held: Multiset<nat>, region: RefRegion) {}

        #[inductive(release_last)]
        fn release_last_inductive(pre: Self, post: Self, held: Multiset<nat>, region: RefRegion, message: ThreadView) {
            assert(post.refs.len() == 0);
            lemma_multiset_empty_len(post.refs);
        }
    }
}

verus! {

pub tracked struct ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) tracked receipt: ref_model::zero,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
}

impl ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) open spec fn ready(self, cell: &ReferenceCount, view: ThreadView) -> bool {
        self.ready_at((cell.loc(), cell.id()), view)
    }

    pub(in crate::pool::banked_lifo) open spec fn ready_at(self, identity: (CellId, InstanceId), view: ThreadView) -> bool {
        &&& self.receipt.instance_id() == identity.1
        &&& self.point.loc() == identity.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.receipt.value().0
        &&& view.contains(self.receipt.value().1)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, identity: (CellId, InstanceId), before: ThreadView, after: ThreadView)
        requires self.ready_at(identity, before), after.contains(before),
        ensures self.ready_at(identity, after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }
}

pub tracked struct ReferenceUnits {
    pub(in crate::pool::banked_lifo) tracked token: ref_model::refs_multiset,
    pub(in crate::pool::banked_lifo) ghost birth: nat,
    pub(in crate::pool::banked_lifo) ghost publication_view: ThreadView,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) open spec fn acquired(self, cell: &ReferenceCount, view: ThreadView, count: u64) -> bool {
        &&& self.token.instance_id() == cell.id()
        &&& self.token.multiset() == units(self.birth, count as nat)
        &&& self.token.multiset().len() == count
        &&& count > 0
        &&& self.point.loc() == cell.loc()
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.birth
        &&& self.point.hist().contains_timestamp(self.birth)
        &&& self.point.hist().thread_view(self.birth) == self.publication_view
        &&& view.contains(self.publication_view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, cell: &ReferenceCount, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired(cell, before, count), after.contains(before),
        ensures self.acquired(cell, after, count),
    {
        self.point.get_timestamp_monotonic(after, before);
    }
}

proof fn move_units(
    tracked source: &mut ref_model::refs_multiset,
    tracked target: &mut ref_model::refs_multiset,
    birth: nat,
    count: nat,
)
    requires
        old(source).instance_id() == old(target).instance_id(),
        old(source).multiset().count(birth) >= count,
    ensures
        final(source).instance_id() == old(source).instance_id(),
        final(target).instance_id() == old(target).instance_id(),
        final(source).multiset() == old(source).multiset().sub(units(birth, count)),
        final(target).multiset() == old(target).multiset().add(units(birth, count)),
    decreases count,
{
    units_weight(birth, count);
    if count > 0 {
        let tracked one = source.remove(birth);
        target.insert(one);
        let remaining = (count - 1) as nat;
        units_weight(birth, remaining);
        move_units(source, target, birth, remaining);
        assert(final(source).multiset() =~= old(source).multiset().sub(units(birth, count)));
        assert(final(target).multiset() =~= old(target).multiset().add(units(birth, count)));
    } else {
        assert(final(source).multiset() =~= old(source).multiset().sub(units(birth, count)));
        assert(final(target).multiset() =~= old(target).multiset().add(units(birth, count)));
    }
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) proof fn split(
        tracked &mut self, cell: &ReferenceCount, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired(cell, view, total), 0 < moved < total,
        ensures final(self).acquired(cell, view, (total - moved) as u64),
            part.acquired(cell, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
    {
        let birth = self.birth;
        let tracked mut token = ref_model::refs_multiset::empty(cell.id());
        units_weight(birth, total as nat);
        units_weight(birth, moved as nat);
        units_weight(birth, (total - moved) as nat);
        move_units(&mut self.token, &mut token, birth, moved as nat);
        assert(token.multiset() =~= units(birth, moved as nat));
        assert(self.token.multiset() =~= units(birth, (total - moved) as nat));
        Self { token, birth, publication_view: self.publication_view, point: self.point }
    }

    pub(in crate::pool::banked_lifo) proof fn join(
        tracked &mut self, tracked other: Self, cell: &ReferenceCount, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired(cell, view, left), other.acquired(cell, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired(cell, view, (left + right) as u64),
            final(self).birth == old(self).birth,
    {
        let birth = self.birth;
        let tracked mut source = other.token;
        units_weight(birth, left as nat);
        units_weight(birth, right as nat);
        units_weight(birth, (left + right) as nat);
        move_units(&mut source, &mut self.token, birth, right as nat);
        assert(self.token.multiset() =~= units(birth, (left + right) as nat));
    }
}

} // verus!
