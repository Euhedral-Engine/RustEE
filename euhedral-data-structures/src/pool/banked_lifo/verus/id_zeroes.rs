// verus: proven
//! Custody of the exclusive zero-count receipts stored in a bitmap word.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use super::refs_model::ZeroReferenceCount;

euhedral_weak_memory::objective_tokens!(zero_storage { Instance, ready });

tokenized_state_machine! {
    zero_storage {
        fields {
            #[sharding(variable)]
            pub ready: Map<u32, ZeroReferenceCount>,
            #[sharding(storage_map)]
            pub stored: Map<u32, ZeroReferenceCount>,
        }

        #[invariant]
        pub fn exactly_ready(&self) -> bool {
            self.ready == self.stored
        }

        init! {
            initialize(zeroes: Map<u32, ZeroReferenceCount>) {
                init ready = zeroes;
                init stored = zeroes;
            }
        }

        transition! {
            take(bit: u32) {
                require(pre.ready.dom().contains(bit));
                withdraw stored -= [bit => pre.ready[bit]];
                update ready = pre.ready.remove(bit);
            }
        }

        transition! {
            put(bit: u32, zero: ZeroReferenceCount) {
                require(!pre.ready.dom().contains(bit));
                deposit stored += [bit => zero];
                update ready = pre.ready.insert(bit, zero);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, zeroes: Map<u32, ZeroReferenceCount>) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, bit: u32) {
            assert(post.ready =~= post.stored);
        }

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, bit: u32, zero: ZeroReferenceCount) {
            assert(post.ready =~= post.stored);
        }
    }
}
