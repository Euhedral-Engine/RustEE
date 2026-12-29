// verus: proven
//! Storage-map state machine holding published value leases for `SizeClassPool`.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use super::super::super::value_slots::PublishedValue;

euhedral_weak_memory::objective_tokens!(vault_storage { Instance, resident });

tokenized_state_machine! {
    vault_storage {
        fields {
            #[sharding(variable)]
            pub resident: Map<nat, PublishedValue>,
            #[sharding(storage_map)]
            pub stored: Map<nat, PublishedValue>,
        }

        #[invariant]
        pub fn matches_stored(&self) -> bool {
            self.resident == self.stored
        }

        init! {
            initialize() {
                init resident = Map::empty();
                init stored = Map::empty();
            }
        }

        transition! {
            deposit_value(slot: nat, value: PublishedValue) {
                require(!pre.resident.dom().contains(slot));
                deposit stored += [slot => value];
                update resident = pre.resident.insert(slot, value);
            }
        }

        transition! {
            withdraw_value(slot: nat) {
                require(pre.resident.dom().contains(slot));
                withdraw stored -= [slot => pre.resident[slot]];
                update resident = pre.resident.remove(slot);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {}

        #[inductive(deposit_value)]
        fn deposit_value_inductive(pre: Self, post: Self, slot: nat, value: PublishedValue) {
            assert(post.resident =~= post.stored);
        }

        #[inductive(withdraw_value)]
        fn withdraw_value_inductive(pre: Self, post: Self, slot: nat) {
            assert(post.resident =~= post.stored);
        }
    }
}
