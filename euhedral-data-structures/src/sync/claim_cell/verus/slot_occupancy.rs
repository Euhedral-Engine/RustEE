// verus: proven
//! A slot's exclusive occupant, the visits that let their holders claim the slot, and the mirror
//! that an observer can compare to both.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

tokenized_state_machine!(SlotOccupancy {
    fields {
        #[sharding(variable)]
        pub slot: Option<nat>,

        #[sharding(variable)]
        pub mirror: (Option<nat>, nat),

        #[sharding(count)]
        pub visits: nat,
    }

    init! {
        empty() {
            init slot = None;
            init mirror = (None, 0);
            init visits = 0;
        }
    }

    transition! {
        set(occupant: Option<nat>) {
            update slot = occupant;
            update mirror = (occupant, pre.mirror.1);
        }
    }

    transition! {
        enter() {
            update mirror = (pre.mirror.0, pre.mirror.1 + 1);
            add visits += (1);
        }
    }

    transition! {
        leave() {
            remove visits -= (1);
            update mirror = (pre.mirror.0, (pre.mirror.1 - 1) as nat);
        }
    }

    property! {
        agrees() {
            assert pre.slot == pre.mirror.0;
        }
    }

    property! {
        visited() {
            have visits >= (1);
            assert pre.mirror.1 >= 1;
        }
    }

    #[invariant]
    pub fn mirrored(&self) -> bool {
        self.mirror == (self.slot, self.visits)
    }

    #[inductive(empty)]
    fn empty_inductive(post: Self) {}

    #[inductive(set)]
    fn set_inductive(pre: Self, post: Self, occupant: Option<nat>) {}

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self) {}

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self) {}
});

objective_tokens!(SlotOccupancy { slot, mirror, visits });

/// Either the slot's occupant, which a claim takes out of the slot, or the visit it leaves there
/// until the release.
pub type SlotToken = (Option<SlotOccupancy::slot>, Option<SlotOccupancy::visits>);

/// Where a claimant keeps its visit while it does not hold the slot.
pub type Visit = Tracked<Option<SlotToken>>;

/// Which side of a [`SlotToken`] is held.
pub trait SlotSide {
    spec fn holds_slot(&self, owner: InstanceId) -> bool;

    spec fn holds_visit(&self, owner: InstanceId) -> bool;

    spec fn instance_id(&self) -> InstanceId;

    spec fn value(&self) -> Option<nat>;
}

impl SlotSide for SlotToken {
    open spec fn holds_slot(&self, owner: InstanceId) -> bool {
        self.1.is_none() && self.0.is_some() && self.0.unwrap().instance_id() == owner
    }

    open spec fn holds_visit(&self, owner: InstanceId) -> bool {
        &&& self.0.is_none() && self.1.is_some()
        &&& self.1.unwrap().instance_id() == owner && self.1.unwrap().count() == 1
    }

    open spec fn instance_id(&self) -> InstanceId {
        self.0.unwrap().instance_id()
    }

    open spec fn value(&self) -> Option<nat> {
        self.0.unwrap().value()
    }
}

pub type SlotRegistry = SlotOccupancy::Instance;

} // verus!
