// verus: proven
//! A slot's exclusive occupant and the mirror that an observer can compare to it.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

verus! {

tokenized_state_machine!(SlotOccupancy {
    fields {
        #[sharding(variable)]
        pub slot: Option<nat>,

        #[sharding(variable)]
        pub mirror: Option<nat>,
    }

    init! {
        empty() {
            init slot = None;
            init mirror = None;
        }
    }

    transition! {
        set(occupant: Option<nat>) {
            update slot = occupant;
            update mirror = occupant;
        }
    }

    property! {
        agrees() {
            assert pre.slot == pre.mirror;
        }
    }

    #[invariant]
    pub fn same_occupant(&self) -> bool {
        self.slot == self.mirror
    }

    #[inductive(empty)]
    fn empty_inductive(post: Self) {}

    #[inductive(set)]
    fn set_inductive(pre: Self, post: Self, occupant: Option<nat>) {}
});

objective_tokens!(SlotOccupancy { slot, mirror });

pub type SlotToken = SlotOccupancy::slot;
pub type SlotRegistry = SlotOccupancy::Instance;

} // verus!
