// verus: proven
//! Exclusive charges shared by the pool's epoch counters.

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
