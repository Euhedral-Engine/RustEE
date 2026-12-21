// verus: proven
//! Tracks users of a published epoch and grants exclusive ordered reset.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::epochs::EpochPublication;
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

verus! {

tokenized_state_machine!(EpochAccess {
    fields {
        #[sharding(variable)]
        pub publication: EpochPublication,
        #[sharding(variable)]
        pub next: nat,
        #[sharding(variable)]
        pub active: Set<nat>,
        #[sharding(variable)]
        pub frozen: Option<(nat, ThreadView, nat)>,
        #[sharding(map)]
        pub users: Map<nat, EpochPublication>,
        #[sharding(option)]
        pub reset: Option<(nat, ThreadView, nat)>,
    }

    init! {
        initialize(first: EpochPublication) {
            init publication = first;
            init next = 0;
            init active = Set::empty();
            init frozen = None;
            init users = Map::empty();
            init reset = None;
        }
    }

    transition! {
        enter() {
            require pre.frozen.is_none();
            add users += [pre.next => pre.publication];
            update active = pre.active.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        leave(id: nat, epoch: EpochPublication) {
            remove users -= [id => epoch];
            update active = pre.active.remove(id);
        }
    }

    transition! {
        freeze(cut: (nat, ThreadView, nat)) {
            require pre.frozen.is_none() && pre.active.is_empty() && cut.2 == pre.publication.generation;
            add reset += Some(cut);
            update frozen = Some(cut);
        }
    }

    transition! {
        resume(cut: (nat, ThreadView, nat), next_epoch: EpochPublication) {
            remove reset -= Some(cut);
            require next_epoch.generation == cut.2 + 1 && cut.0 < next_epoch.first_write;
            update publication = next_epoch;
            update frozen = None;
        }
    }

    property! {
        in_epoch(id: nat, epoch: EpochPublication) {
            have users >= [id => epoch];
            assert pre.publication == epoch && pre.frozen.is_none();
        }
    }

    property! {
        frozen_at(cut: (nat, ThreadView, nat)) {
            have reset >= Some(cut);
            assert pre.frozen == Some(cut) && pre.active.is_empty() && pre.publication.generation == cut.2;
        }
    }

    #[invariant]
    pub fn active_users(&self) -> bool {
        &&& self.active =~= self.users.dom()
        &&& forall|id: nat| #[trigger] self.users.dom().contains(id)
            ==> id < self.next && self.users[id] == self.publication
    }

    #[invariant]
    pub fn exclusive_reset(&self) -> bool {
        self.reset == self.frozen && (self.frozen.is_some() ==> {
            &&& self.active.is_empty()
            &&& self.publication.generation == self.frozen.unwrap().2
        })
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, first: EpochPublication) {}

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self) {}

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self, id: nat, epoch: EpochPublication) {}

    #[inductive(freeze)]
    fn freeze_inductive(pre: Self, post: Self, cut: (nat, ThreadView, nat)) {}

    #[inductive(resume)]
    fn resume_inductive(pre: Self, post: Self, cut: (nat, ThreadView, nat), next_epoch: EpochPublication) {}
});

objective_tokens!(EpochAccess { publication, next, active, frozen, users, reset });

pub type EpochUse = EpochAccess::users;

} // verus!
