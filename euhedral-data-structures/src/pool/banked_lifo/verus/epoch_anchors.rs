// verus: proven
//! Exclusive budget charges for occupied epoch IDs.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use super::UniqueElementToken;

use super::epoch_charges::epoch_charges;
use super::id_model::OccupationId;
use super::inventory::{InventorySnapshot, bitmap_inventory};

euhedral_weak_memory::objective_tokens!(epoch_anchors {
    Instance,
    current,
    occupations,
    numbers
});

verus! {

pub tracked struct EpochAnchor {
    pub ghost birth: nat,
    pub tracked charge: epoch_charges::slots,
}

pub open spec fn accepts_anchor(
    charge: epoch_charges::slots, budget: InstanceId, limit: int,
) -> bool {
    charge.instance_id() == budget && 0 <= charge.element() < limit
}

pub open spec fn anchor_numbers(anchors: Map<nat, EpochAnchor>) -> Map<nat, nat> {
    anchors.map_values(|anchor: EpochAnchor| anchor.charge.element() as nat)
}

pub open spec fn anchors_match(
    anchors: Map<nat, EpochAnchor>, snapshot: InventorySnapshot,
) -> bool {
    snapshot.occupations == anchors.map_values(|anchor: EpochAnchor| anchor.birth)
}

pub(in crate::pool::banked_lifo) open spec fn exact_change(
    inventory: InstanceId, before: bitmap_inventory::samples, after: bitmap_inventory::samples,
    occupation: OccupationId, available: bool,
) -> bool {
    &&& before.instance_id() == inventory && after.instance_id() == inventory
    &&& before.key() == before.value().revision && after.key() == after.value().revision
    &&& before.value().valid() && after.value().valid()
    &&& occupation.inventory == inventory
    &&& after.value().changed_birth == Some(occupation.birth)
    &&& after.value().change.is_some()
    &&& after.value().change.unwrap().index() == occupation.index
    &&& after.value().change.unwrap().available == available
    &&& before.value().occupied.contains(occupation.index) == available
    &&& after.value() == before.value().updated(after.value().change.unwrap())
}

} // verus!

tokenized_state_machine! {
    epoch_anchors {
        fields {
            #[sharding(constant)]
            pub inventory: InstanceId,
            #[sharding(constant)]
            pub budget: InstanceId,
            #[sharding(constant)]
            pub limit: int,
            #[sharding(variable)]
            pub current: Map<nat, EpochAnchor>,
            #[sharding(map)]
            pub occupations: Map<nat, nat>,
            #[sharding(map)]
            pub numbers: Map<nat, int>,
            #[sharding(storage_map)]
            pub held: Map<nat, EpochAnchor>,
        }

        #[invariant]
        pub fn custody(&self) -> bool {
            &&& self.held == self.current
            &&& self.occupations == self.current.map_values(|anchor: EpochAnchor| anchor.birth)
            &&& self.numbers == self.current.map_values(|anchor: EpochAnchor| anchor.charge.element())
            &&& anchor_numbers(self.current).is_injective()
            &&& forall|index: nat| #[trigger] self.current.dom().contains(index) ==>
                accepts_anchor(self.current[index].charge, self.budget, self.limit)
        }

        init! {
            new(inventory: InstanceId, budget: InstanceId, limit: int) {
                require limit >= 0;
                init inventory = inventory;
                init budget = budget;
                init limit = limit;
                init current = Map::empty();
                init occupations = Map::empty();
                init numbers = Map::empty();
                init held = Map::empty();
            }
        }

        transition! {
            start(index: nat, anchor: EpochAnchor) {
                require !pre.current.dom().contains(index);
                require accepts_anchor(anchor.charge, pre.budget, pre.limit);
                require !anchor_numbers(pre.current).values().contains(anchor.charge.element() as nat);
                add occupations += [index => anchor.birth];
                add numbers += [index => anchor.charge.element()];
                deposit held += [index => anchor];
                update current = pre.current.insert(index, anchor);
            }
        }

        transition! {
            exchange(index: nat, birth: nat, prior: int, replacement: EpochAnchor) {
                have occupations >= [index => birth];
                remove numbers -= [index => prior];
                add numbers += [index => replacement.charge.element()];
                require replacement.birth == birth;
                require accepts_anchor(replacement.charge, pre.budget, pre.limit);
                require !anchor_numbers(pre.current).values().contains(replacement.charge.element() as nat);
                withdraw held -= [index => pre.current[index]];
                deposit held += [index => replacement];
                update current = pre.current.insert(index, replacement);
            }
        }

        transition! {
            finish(index: nat, birth: nat, number: int) {
                remove occupations -= [index => birth];
                remove numbers -= [index => number];
                withdraw held -= [index => pre.current[index]];
                update current = pre.current.remove(index);
            }
        }

        property! {
            read(index: nat, anchor: EpochAnchor) {
                require pre.current.get(index) == Some(anchor);
                guard held >= [index => anchor];
            }
        }

        property! {
            registered(index: nat, birth: nat, number: int) {
                have occupations >= [index => birth];
                have numbers >= [index => number];
                assert(pre.current.dom().contains(index));
                assert(pre.current[index].birth == birth && pre.current[index].charge.element() == number);
                assert(accepts_anchor(pre.current[index].charge, pre.budget, pre.limit));
            }
        }

        property! {
            snapshot() {
                assert(anchor_numbers(pre.current).is_injective());
                assert forall|index: nat| #[trigger] pre.current.dom().contains(index) ==>
                    accepts_anchor(pre.current[index].charge, pre.budget, pre.limit);
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, inventory: InstanceId, budget: InstanceId, limit: int) {
            assert(post.occupations =~= post.current.map_values(|anchor: EpochAnchor| anchor.birth));
            assert(post.numbers =~= post.current.map_values(|anchor: EpochAnchor| anchor.charge.element()));
        }

        #[inductive(start)]
        fn start_inductive(pre: Self, post: Self, index: nat, anchor: EpochAnchor) {
            assert(post.occupations =~= post.current.map_values(|anchor: EpochAnchor| anchor.birth));
            assert(post.numbers =~= post.current.map_values(|anchor: EpochAnchor| anchor.charge.element()));
            assert(anchor_numbers(post.current) =~= anchor_numbers(pre.current).insert(index, anchor.charge.element() as nat));
        }

        #[inductive(exchange)]
        fn exchange_inductive(pre: Self, post: Self, index: nat, birth: nat, prior: int, replacement: EpochAnchor) {
            assert(post.occupations =~= post.current.map_values(|anchor: EpochAnchor| anchor.birth));
            assert(post.numbers =~= post.current.map_values(|anchor: EpochAnchor| anchor.charge.element()));
            let before = anchor_numbers(pre.current);
            let after = anchor_numbers(post.current);
            let next = replacement.charge.element() as nat;
            assert(after =~= before.insert(index, next));
            assert forall|x: nat, y: nat| x != y && after.dom().contains(x) && after.dom().contains(y)
                implies #[trigger] after[x] != #[trigger] after[y] by {
                if x == index {
                    assert(before.dom().contains(y));
                    assert(before.values().contains(before[y]));
                } else if y == index {
                    assert(before.dom().contains(x));
                    assert(before.values().contains(before[x]));
                } else {
                    assert(before.dom().contains(x) && before.dom().contains(y));
                    assert(before[x] != before[y]);
                }
            }
            assert(after.is_injective());
            assert(post.held =~= post.current);
            assert forall|key: nat| #[trigger] post.current.dom().contains(key) implies
                accepts_anchor(post.current[key].charge, post.budget, post.limit) by {
                if key == index {
                    assert(post.current[key] == replacement);
                    assert(accepts_anchor(replacement.charge, pre.budget, pre.limit));
                } else {
                    assert(pre.current.dom().contains(key));
                    assert(post.current[key] == pre.current[key]);
                }
            }
        }

        #[inductive(finish)]
        fn finish_inductive(pre: Self, post: Self, index: nat, birth: nat, number: int) {
            assert(post.occupations =~= post.current.map_values(|anchor: EpochAnchor| anchor.birth));
            assert(post.numbers =~= post.current.map_values(|anchor: EpochAnchor| anchor.charge.element()));
            assert(anchor_numbers(post.current) =~= anchor_numbers(pre.current).remove(index));
        }
    }
}

verus! {

pub(in crate::pool::banked_lifo) type EpochAnchors = (epoch_anchors::Instance, epoch_anchors::current);
pub(in crate::pool::banked_lifo) type EpochAnchorLease = epoch_anchors::occupations;
pub(in crate::pool::banked_lifo) type EpochAnchorNumber = epoch_anchors::numbers;

pub(in crate::pool::banked_lifo) proof fn unused_charge(
    tracked state: &EpochAnchors, tracked charge: &mut epoch_charges::slots,
)
    requires
        state.1.instance_id() == state.0.id(),
        accepts_anchor(*old(charge), state.0.budget(), state.0.limit()),
    ensures *final(charge) == *old(charge),
        !anchor_numbers(state.1.value()).values().contains(old(charge).element() as nat),
{
    let used = anchor_numbers(state.1.value());
    if used.values().contains(charge.element() as nat) {
        let index = choose|index: nat| #[trigger] used.dom().contains(index)
            && used[index] == charge.element() as nat;
        let anchor = state.1.value()[index];
        let tracked held = state.0.read(index, anchor, &state.1);
        state.0.snapshot(&state.1);
        assert(held.charge.element() == charge.element());
        charge.unique(&held.charge);
        assert(false);
    }
}

pub(in crate::pool::banked_lifo) proof fn distinguish(
    tracked state: &EpochAnchors, tracked lease: &EpochAnchorLease, tracked number: &EpochAnchorNumber,
    tracked incoming: &mut epoch_charges::slots,
)
    requires
        state.1.instance_id() == state.0.id(), lease.instance_id() == state.0.id(),
        number.instance_id() == lease.instance_id() && number.key() == lease.key(),
        accepts_anchor(*old(incoming), state.0.budget(), state.0.limit()),
    ensures *final(incoming) == *old(incoming), final(incoming).element() != number.value(),
{
    state.0.registered(lease.key(), lease.value(), number.value(), &state.1, lease, number);
    let anchor = state.1.value()[lease.key()];
    let tracked held = state.0.read(lease.key(), anchor, &state.1);
    incoming.unique(&held.charge);
}

pub(in crate::pool::banked_lifo) proof fn claim(
    tracked state: &mut EpochAnchors, tracked before: &bitmap_inventory::samples,
    tracked after: &bitmap_inventory::samples, occupation: OccupationId, tracked charge: epoch_charges::slots,
) -> (tracked receipt: (EpochAnchorLease, EpochAnchorNumber))
    requires
        old(state).1.instance_id() == old(state).0.id(),
        exact_change(old(state).0.inventory(), *before, *after, occupation, false),
        anchors_match(old(state).1.value(), before.value()),
        accepts_anchor(charge, old(state).0.budget(), old(state).0.limit()),
    ensures
        final(state).0 == old(state).0 && final(state).1.instance_id() == old(state).0.id(),
        final(state).1.value() == old(state).1.value().insert(occupation.index,
            EpochAnchor { birth: occupation.birth, charge }),
        anchors_match(final(state).1.value(), after.value()),
        receipt.0.instance_id() == old(state).0.id() && receipt.0.key() == occupation.index
            && receipt.0.value() == occupation.birth,
        receipt.1.instance_id() == receipt.0.instance_id() && receipt.1.key() == receipt.0.key()
            && receipt.1.value() == charge.element(),
{
    let tracked mut charge = charge;
    unused_charge(state, &mut charge);
    let tracked anchor = EpochAnchor { birth: occupation.birth, charge };
    let tracked (Tracked(lease), Tracked(number)) = state.0.start(occupation.index, anchor, &mut state.1, anchor);
    assert(after.value().occupations =~= state.1.value().map_values(|anchor: EpochAnchor| anchor.birth));
    (lease, number)
}

pub(in crate::pool::banked_lifo) proof fn transfer(
    tracked state: &mut EpochAnchors, tracked lease: &EpochAnchorLease,
    tracked number: EpochAnchorNumber, tracked replacement: epoch_charges::slots,
) -> (tracked transferred: (epoch_charges::slots, EpochAnchorNumber))
    requires
        old(state).1.instance_id() == old(state).0.id(), lease.instance_id() == old(state).0.id(),
        number.instance_id() == lease.instance_id() && number.key() == lease.key(),
        accepts_anchor(replacement, old(state).0.budget(), old(state).0.limit()),
    ensures
        final(state).0 == old(state).0 && final(state).1.instance_id() == old(state).0.id(),
        accepts_anchor(transferred.0, old(state).0.budget(), old(state).0.limit()),
        transferred.0.element() == number.value(),
        transferred.1.instance_id() == lease.instance_id() && transferred.1.key() == lease.key(),
        transferred.1.value() == replacement.element(),
        final(state).1.value().map_values(|anchor: EpochAnchor| anchor.birth)
            == old(state).1.value().map_values(|anchor: EpochAnchor| anchor.birth),
{
    let tracked mut replacement = replacement;
    unused_charge(state, &mut replacement);
    let ghost prior = state.1.value();
    state.0.registered(lease.key(), lease.value(), number.value(), &state.1, lease, &number);
    let tracked next = EpochAnchor { birth: lease.value(), charge: replacement };
    let tracked (Tracked(number), Tracked(removed)) = state.0.exchange(
        lease.key(), lease.value(), number.value(), next, &mut state.1, lease, number, next,
    );
    assert(state.1.value().map_values(|anchor: EpochAnchor| anchor.birth)
        =~= prior.map_values(|anchor: EpochAnchor| anchor.birth));
    (removed.charge, number)
}

pub(in crate::pool::banked_lifo) proof fn charge_map(
    tracked state: &EpochAnchors, tracked sampled: &bitmap_inventory::samples,
    tracked requester: &mut epoch_charges::slots,
) -> (charges: Map<nat, nat>)
    requires
        state.1.instance_id() == state.0.id(),
        sampled.instance_id() == state.0.inventory(),
        sampled.value().valid(), anchors_match(state.1.value(), sampled.value()),
        accepts_anchor(*old(requester), state.0.budget(), state.0.limit()),
    ensures
        *final(requester) == *old(requester),
        charges.dom() == sampled.value().occupied && charges.is_injective(),
        charges.values().subset_of(Set::<nat>::range(0, state.0.limit() as nat)),
        !charges.values().contains(old(requester).element() as nat),
{
    state.0.snapshot(&state.1);
    unused_charge(state, requester);
    let charges = anchor_numbers(state.1.value());
    range_set_properties(0nat, state.0.limit() as nat);
    assert forall|number: nat| #[trigger] charges.values().contains(number)
        implies Set::<nat>::range(0, state.0.limit() as nat).contains(number) by {
        let id = choose|id: nat| #[trigger] charges.dom().contains(id) && charges[id] == number;
        assert(state.1.value().dom().contains(id));
    }
    charges
}

pub(in crate::pool::banked_lifo) proof fn retire(
    tracked state: &mut EpochAnchors, tracked before: &bitmap_inventory::samples,
    tracked after: &bitmap_inventory::samples, occupation: OccupationId, tracked lease: EpochAnchorLease,
    tracked number: EpochAnchorNumber,
) -> (tracked charge: epoch_charges::slots)
    requires
        old(state).1.instance_id() == old(state).0.id() && lease.instance_id() == old(state).0.id(),
        (lease.key(), lease.value()) == (occupation.index, occupation.birth),
        number.instance_id() == lease.instance_id() && number.key() == lease.key(),
        exact_change(old(state).0.inventory(), *before, *after, occupation, true),
        anchors_match(old(state).1.value(), before.value()),
    ensures
        final(state).0 == old(state).0 && final(state).1.instance_id() == old(state).0.id(),
        charge == old(state).1.value()[occupation.index].charge,
        accepts_anchor(charge, old(state).0.budget(), old(state).0.limit()), charge.element() == number.value(),
        final(state).1.value() == old(state).1.value().remove(occupation.index),
        anchors_match(final(state).1.value(), after.value()),
{
    state.0.registered(lease.key(), lease.value(), number.value(), &state.1, &lease, &number);
    let tracked removed = state.0.finish(occupation.index, occupation.birth, number.value(), &mut state.1, lease, number);
    assert(after.value().occupations =~= state.1.value().map_values(|anchor: EpochAnchor| anchor.birth));
    removed.charge
}

} // verus!
