// verus: proven
//! Exclusive charges shared by the pool's epoch counters.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::tokens::InstanceId;

use super::UniqueElementToken;
use super::slot_actors::DirectRight;

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(epoch_charges { Instance, slots });

tokenized_state_machine! {
    epoch_charges {
        fields {
            #[sharding(set)]
            pub slots: Set<int>,
        }

        init! {
            new(limit: int) {
                require 0 <= limit;
                init slots = Set::<int>::range(0, limit);
            }
        }
    }
}

verus! {

type ChargeKey = (InstanceId, InstanceId, u32);
type ChargeState = (Map<nat, epoch_charges::slots>, Map<nat, DirectRight>);
pub(in crate::pool::banked_lifo) type DirectCharges = ObjectiveInvariant<ChargeKey, ChargeState, ChargePred>;

pub(in crate::pool::banked_lifo) struct ChargePred;

impl InvariantPredicate<ChargeKey, ChargeState> for ChargePred {
    open spec fn inv(key: ChargeKey, state: ChargeState) -> bool {
        &&& state.0.dom().union(state.1.dom()) == Set::<nat>::range(0, key.2 as nat)
        &&& state.0.dom().disjoint(state.1.dom())
        &&& forall|id: nat| #[trigger] state.0.dom().contains(id) ==>
            state.0[id].instance_id() == key.0 && state.0[id].element() == 2 * key.2 + id
        &&& forall|id: nat| #[trigger] state.1.dom().contains(id) ==>
            state.1[id].instance_id() == key.1 && state.1[id].element() == id
    }
}

/// The first two positions per slot belong to records. Each slot actor
/// owns one position in the remaining range, even across different heads.
proof fn distribute(
    tracked mut charges: epoch_charges::slots_set, base: int, count: nat,
) -> (tracked direct: Map<nat, epoch_charges::slots>)
    requires charges.set() == Set::<int>::range(base, base + count),
    ensures
        direct.dom() == Set::<nat>::range(0, count),
        forall|id: nat| #[trigger] direct.dom().contains(id) ==>
            direct[id].instance_id() == charges.instance_id() && direct[id].element() == base + id,
    decreases count,
{
    if count == 0 {
        return Map::tracked_empty();
    }
    let id = (count - 1) as nat;
    let tracked charge = charges.remove(base + id);
    assert(charges.set() =~= Set::<int>::range(base, base + id));
    let tracked mut direct = distribute(charges, base, id);
    direct.tracked_insert(id, charge);
    assert(direct.dom() =~= Set::<nat>::range(0, count));
    direct
}

impl ChargePred {
    pub(in crate::pool::banked_lifo) proof fn start(
        tracked charges: epoch_charges::slots_set, catalog: InstanceId, capacity: u32, namespace: int,
    ) -> (tracked bank: DirectCharges)
        requires charges.set() == Set::<int>::range(2 * capacity as int, 3 * capacity as int),
        ensures bank.constant() == (charges.instance_id(), catalog, capacity),
    {
        let key = (charges.instance_id(), catalog, capacity);
        let tracked direct = distribute(charges, 2 * capacity as int, capacity as nat);
        assert(direct.dom().union(Set::empty()) =~= direct.dom());
        ObjectiveInvariant::new(key, (direct, Map::tracked_empty()), namespace)
    }

    pub(in crate::pool::banked_lifo) proof fn take(
        tracked bank: &DirectCharges, tracked credit: OpenInvariantCredit, tracked mut right: DirectRight,
    ) -> (tracked charge: epoch_charges::slots)
        requires right.instance_id() == bank.constant().1, right.element() < bank.constant().2,
        ensures charge.instance_id() == bank.constant().0, charge.element() == 2 * bank.constant().2 + right.element(),
        opens_invariants [bank.namespace()]
    {
        let id = right.element();
        let tracked charge;
        open_atomic_invariant_in_proof!(credit => bank.inner() => state => {
            assert(state.0.dom().union(state.1.dom()).contains(id));
            if state.1.dom().contains(id) {
                right.unique(state.1.tracked_borrow(id));
                assert(false);
            }
            charge = state.0.tracked_remove(id);
            state.1.tracked_insert(id, right);
            assert(state.0.dom().union(state.1.dom()) =~= Set::<nat>::range(0, bank.constant().2 as nat));
        });
        charge
    }

    pub(in crate::pool::banked_lifo) proof fn restore(
        tracked bank: &DirectCharges, tracked credit: OpenInvariantCredit, tracked mut charge: epoch_charges::slots,
        id: nat,
    ) -> (tracked right: DirectRight)
        requires
            charge.instance_id() == bank.constant().0, charge.element() == 2 * bank.constant().2 + id,
            id < bank.constant().2,
        ensures right.instance_id() == bank.constant().1, right.element() == id,
        opens_invariants [bank.namespace()]
    {
        let tracked right;
        open_atomic_invariant_in_proof!(credit => bank.inner() => state => {
            assert(state.0.dom().union(state.1.dom()).contains(id));
            if state.0.dom().contains(id) {
                charge.unique(state.0.tracked_borrow(id));
                assert(false);
            }
            right = state.1.tracked_remove(id);
            state.0.tracked_insert(id, charge);
            assert(state.0.dom().union(state.1.dom()) =~= Set::<nat>::range(0, bank.constant().2 as nat));
        });
        right
    }
}

} // verus!
