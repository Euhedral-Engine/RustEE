// verus: proven
//! The accounting invariant for admission and physical slot ownership.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! {
    Availability {
        fields {
            #[sharding(constant)]
            pub capacity: nat,

            #[sharding(variable)]
            pub available: nat,

            #[sharding(count)]
            pub reserved: nat,

            #[sharding(set)]
            pub owned: Set<nat>,

            #[sharding(variable)]
            pub occupied: Set<nat>,

            #[sharding(count)]
            pub pending_credit: nat,
        }

        #[invariant]
        pub fn partition(&self) -> bool {
            self.available + self.reserved + self.pending_credit + self.owned.len()
                    == self.capacity
        }

        #[invariant]
        pub fn ownership_agrees(&self) -> bool {
            self.occupied == self.owned
        }

        #[invariant]
        pub fn valid_slots(&self) -> bool {
            forall|idx: nat| #[trigger] self.owned.contains(idx) ==> idx < self.capacity
        }

        init! {
            new(capacity: nat) {
                init capacity = capacity;
                init available = capacity;
                init reserved = 0;
                init owned = Set::empty();
                init occupied = Set::empty();
                init pending_credit = 0;
            }
        }

        transition! {
            reserve() {
                require pre.available > 0;
                update available = (pre.available - 1) as nat;
                add reserved += (1);
            }
        }

        transition! {
            claim(idx: nat) {
                require idx < pre.capacity;
                require !pre.occupied.contains(idx);
                remove reserved -= (1);
                add owned += set {idx};
                update occupied = pre.occupied.insert(idx);
            }
        }

        transition! {
            publish_return(idx: nat) {
                remove owned -= set {idx};
                update occupied = pre.occupied.remove(idx);
                add pending_credit += (1);
            }
        }

        transition! {
            credit_return() {
                remove pending_credit -= (1);
                update available = pre.available + 1;
            }
        }

        property! {
            credit_has_room() {
                have pending_credit >= (1);
                assert(pre.available < pre.capacity);
            }
        }

        property! {
            reservation_has_room() {
                have reserved >= (1);
                assert(pre.occupied.len() < pre.capacity);
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, capacity: nat) {
            assert(Set::<nat>::empty().len() == 0);
        }

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self) {}

        #[inductive(claim)]
        fn claim_inductive(pre: Self, post: Self, idx: nat) {
            assert(post.owned =~= pre.owned.insert(idx));
            assert(post.owned.len() == pre.owned.len() + 1);
        }

        #[inductive(publish_return)]
        fn publish_return_inductive(pre: Self, post: Self, idx: nat) {
            assert(post.owned =~= pre.owned.remove(idx));
            assert(post.owned.len() + 1 == pre.owned.len());
        }

        #[inductive(credit_return)]
        fn credit_return_inductive(pre: Self, post: Self) {}
    }
}

objective_tokens!(Availability {
    available,
    reserved,
    owned,
    pending_credit
});
