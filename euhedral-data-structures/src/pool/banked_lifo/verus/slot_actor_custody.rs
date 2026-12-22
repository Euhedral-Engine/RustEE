// verus: proven
//! Physical head storage for the affine actor roster.

use super::slot_actor_roster::HeadActorState;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(head_actor_storage { Instance, state });

tokenized_state_machine! {
    head_actor_storage {
        fields {
            #[sharding(variable)]
            pub state: Option<HeadActorState>,
            #[sharding(storage_option)]
            pub held: Option<HeadActorState>,
        }

        #[invariant]
        pub fn exact_roster(&self) -> bool { self.held == self.state }

        init! {
            initialize(roster: HeadActorState) {
                init state = Some(roster);
                init held = Some(roster);
            }
        }

        transition! {
            take(roster: HeadActorState) {
                require(pre.state == Some(roster));
                withdraw held -= Some(roster);
                update state = None;
            }
        }

        transition! {
            put(roster: HeadActorState) {
                require(pre.state.is_none());
                deposit held += Some(roster);
                update state = Some(roster);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, roster: HeadActorState) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, roster: HeadActorState) {}

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, roster: HeadActorState) {}
    }
}

verus! {

pub(in crate::pool::banked_lifo) type HeldActors = (head_actor_storage::Instance, head_actor_storage::state);

} // verus!
