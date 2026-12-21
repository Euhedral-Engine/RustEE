// verus: proven
//! One-time proof permission to begin claiming metadata IDs.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(id_start {
    Instance,
    unstarted,
    ready
});

tokenized_state_machine! {
    id_start {
        fields {
            #[sharding(option)]
            pub unstarted: Option<()>,
            #[sharding(persistent_set)]
            pub ready: Set<()>,
        }

        #[invariant]
        pub fn inactive_until_started(&self) -> bool {
            self.unstarted.is_some() ==> !self.ready.contains(())
        }

        init! {
            new() {
                init unstarted = Some(());
                init ready = Set::empty();
            }
        }

        transition! {
            start() {
                remove unstarted -= Some(());
                add ready (union)= set { () };
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self) {}

        #[inductive(start)]
        fn start_inductive(pre: Self, post: Self) {}
    }
}
