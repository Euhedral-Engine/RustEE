// verus: proven
//! Tokenized operation phases and the objective state that records them.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub ghost enum Phase {
    Registering,
    Rechecking,
    Retrying,
    Publishing,
    Claiming,
    Invoking,
    Returning,
}

pub open spec fn advances(before: Phase, after: Phase) -> bool {
    match before {
        Phase::Registering => after == Phase::Rechecking || after == Phase::Invoking || after == Phase::Returning,
        Phase::Rechecking => after == Phase::Retrying || after == Phase::Returning,
        Phase::Retrying | Phase::Claiming => after == Phase::Invoking || after == Phase::Returning,
        Phase::Publishing => after == Phase::Claiming || after == Phase::Returning,
        Phase::Invoking => after == Phase::Returning,
        Phase::Returning => false,
    }
}

tokenized_state_machine!(CompletionProgress {
    fields {
        #[sharding(variable)]
        pub next: nat,

        #[sharding(variable)]
        pub active: Set<(nat, Phase)>,

        #[sharding(set)]
        pub pending: Set<(nat, Phase)>,
    }

    init! {
        empty() {
            init next = 0;
            init active = Set::empty();
            init pending = Set::empty();
        }
    }

    transition! {
        begin(phase: Phase) {
            require phase == Phase::Registering || phase == Phase::Publishing;
            add pending += set { (pre.next, phase) };
            update active = pre.active.insert((pre.next, phase));
            update next = pre.next + 1;
        }
    }

    transition! {
        advance(id: nat, before: Phase, after: Phase) {
            require advances(before, after);
            remove pending -= set { (id, before) };
            add pending += set { (id, after) };
            update active = pre.active.remove((id, before)).insert((id, after));
        }
    }

    transition! {
        finish(id: nat) {
            remove pending -= set { (id, Phase::Returning) };
            update active = pre.active.remove((id, Phase::Returning));
        }
    }

    #[invariant]
    pub fn active_matches_pending(&self) -> bool {
        self.active =~= self.pending
    }

    #[invariant]
    pub fn assigned_id(&self) -> bool {
        forall|entry: (nat, Phase)| #[trigger] self.pending.contains(entry) ==> entry.0 < self.next
    }

    #[invariant]
    pub fn one_phase_per_call(&self) -> bool {
        forall|a: (nat, Phase), b: (nat, Phase)| #![trigger self.pending.contains(a), self.pending.contains(b)]
            self.pending.contains(a) && self.pending.contains(b) && a.0 == b.0 ==> a == b
    }

    #[inductive(empty)]
    fn empty_inductive(post: Self) {}

    #[inductive(begin)]
    fn begin_inductive(pre: Self, post: Self, phase: Phase) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self, id: nat, before: Phase, after: Phase) {}

    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self, id: nat) {}
});

objective_tokens!(CompletionProgress { next, active, pending });

pub(super) type Instance = CompletionProgress::Instance;
pub(super) type Pending = CompletionProgress::pending;
type State = (CompletionProgress::next, CompletionProgress::active);
pub(super) type ProgressInvariant = ObjectiveInvariant<InstanceId, State, ProgressPredicate>;

pub(super) struct ProgressPredicate;

impl InvariantPredicate<InstanceId, State> for ProgressPredicate {
    open spec fn inv(id: InstanceId, state: State) -> bool {
        state.0.instance_id() == id && state.1.instance_id() == id
    }
}

} // verus!
