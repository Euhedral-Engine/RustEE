// verus: proven
//! The fired flag keeps its initial false write and subsequently publishes true.

use super::progress_machine::{FirstClaim, FirstGate};
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::sync) struct FirePredicate;

impl InvariantPredicate<
    (AtomicPointsTo<bool>, nat, InstanceId),
    (AtomicPointsTo<bool>, (Option<FirstGate>, Option<FirstClaim>)),
> for FirePredicate {
    open spec fn inv(
        key: (AtomicPointsTo<bool>, nat, InstanceId),
        state: (AtomicPointsTo<bool>, (Option<FirstGate>, Option<FirstClaim>)),
    ) -> bool {
        let (points_to, (gate, claim)) = state;
        &&& key.0.loc() == points_to.loc()
        &&& fire_history(points_to.hist(), key.1)
        &&& gate.is_some() != claim.is_some()
        &&& gate.is_some() ==> {
            &&& gate.unwrap().instance_id() == key.2
            &&& forall|t: nat| #[trigger] points_to.hist().contains_timestamp(t) ==> t == key.1
        }
        &&& claim.is_some() ==> {
            &&& claim.unwrap().instance_id() == key.2
            &&& points_to.hist().contains_timestamp(key.1 + 1)
        }
    }
}

pub open spec fn fire_history(history: AtomicHistory<bool>, initial: nat) -> bool {
    &&& history.get_value(initial) == Some(false)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> initial <= t
    &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) ==> t == initial
}

} // verus!
