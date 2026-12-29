// verus: proven
//! One-time proof permission to begin claiming metadata IDs.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::metadata::MetadataKey;

verus! {

pub type IdDirectory = (usize, Seq<(CellId, InstanceId)>, Map<nat, MetadataKey>, InstanceId,
    Option<(InstanceId, int, InstanceId)>);

} // verus!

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
            #[sharding(persistent_map)]
            pub ready: Map<(), IdDirectory>,
        }

        #[invariant]
        pub fn inactive_until_started(&self) -> bool {
            self.unstarted.is_some() ==> !self.ready.dom().contains(())
        }

        init! {
            new() {
                init unstarted = Some(());
                init ready = Map::empty();
            }
        }

        transition! {
            start(directory: IdDirectory) {
                remove unstarted -= Some(());
                add ready (union)= [() => directory];
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self) {}

        #[inductive(start)]
        fn start_inductive(pre: Self, post: Self, directory: IdDirectory) {}
    }
}
