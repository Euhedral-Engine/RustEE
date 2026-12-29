// verus: proven
//! Persistent observations used to compare reads of one atomic location.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! {
    ReadHistory {
        fields {
            #[sharding(variable)]
            pub entries: Set<(nat, u64, nat)>,

            #[sharding(persistent_set)]
            pub reads: Set<(nat, u64, nat)>,
        }

        #[invariant]
        pub fn reads_are_logged(&self) -> bool {
            self.reads.subset_of(self.entries)
        }

        init! {
            new() {
                init entries = Set::empty();
                init reads = Set::empty();
            }
        }

        transition! {
            record(at: nat, value: u64, count: nat) {
                update entries = pre.entries.insert((at, value, count));
                add reads (union)= set { (at, value, count) };
            }
        }

        property! {
            contains(at: nat, value: u64, count: nat) {
                have reads >= set { (at, value, count) };
                assert(pre.entries.contains((at, value, count)));
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self) {}

        #[inductive(record)]
        fn record_inductive(pre: Self, post: Self, at: nat, value: u64, count: nat) {}
    }
}

objective_tokens!(ReadHistory {
    Instance,
    entries,
    reads
});
