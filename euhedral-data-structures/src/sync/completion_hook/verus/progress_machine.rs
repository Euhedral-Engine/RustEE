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

        #[sharding(set)]
        pub callbacks: Set<nat>,

        #[sharding(variable)]
        pub awaiting_callback: Set<nat>,

        #[sharding(variable)]
        pub outcomes: Map<nat, bool>,
    }

    init! {
        empty() {
            init next = 0;
            init active = Set::empty();
            init pending = Set::empty();
            init callbacks = Set::empty();
            init awaiting_callback = Set::empty();
            init outcomes = Map::empty();
        }
    }

    transition! {
        begin_registration() {
            add pending += set { (pre.next, Phase::Registering) };
            add callbacks += set { pre.next };
            update active = pre.active.insert((pre.next, Phase::Registering));
            update awaiting_callback = pre.awaiting_callback.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        begin_fire() {
            add pending += set { (pre.next, Phase::Publishing) };
            update active = pre.active.insert((pre.next, Phase::Publishing));
            update next = pre.next + 1;
        }
    }

    transition! {
        resolve_callback(id: nat, invoked: bool) {
            remove callbacks -= set { id };
            update awaiting_callback = pre.awaiting_callback.remove(id);
            update outcomes = pre.outcomes.insert(id, invoked);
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
    pub fn unresolved_matches_callbacks(&self) -> bool {
        self.awaiting_callback =~= self.callbacks
    }

    #[invariant]
    pub fn callback_ids(&self) -> bool {
        &&& forall|id: nat| #[trigger] self.awaiting_callback.contains(id)
            ==> id < self.next && !self.outcomes.dom().contains(id)
        &&& forall|id: nat| #[trigger] self.outcomes.dom().contains(id) ==> id < self.next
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

    #[inductive(begin_registration)]
    fn begin_registration_inductive(pre: Self, post: Self) {}

    #[inductive(begin_fire)]
    fn begin_fire_inductive(pre: Self, post: Self) {}

    #[inductive(resolve_callback)]
    fn resolve_callback_inductive(pre: Self, post: Self, id: nat, invoked: bool) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self, id: nat, before: Phase, after: Phase) {}

    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self, id: nat) {}
});

objective_tokens!(CompletionProgress { next, active, pending, callbacks, awaiting_callback, outcomes });

pub(super) type Instance = CompletionProgress::Instance;
pub(super) type Pending = CompletionProgress::pending;
pub(super) type Submission = CompletionProgress::callbacks;
type State = (
    (CompletionProgress::next, CompletionProgress::active),
    (CompletionProgress::awaiting_callback, CompletionProgress::outcomes),
);
pub(super) type ProgressInvariant = ObjectiveInvariant<InstanceId, State, ProgressPredicate>;

pub(super) struct ProgressPredicate;

impl InvariantPredicate<InstanceId, State> for ProgressPredicate {
    open spec fn inv(id: InstanceId, state: State) -> bool {
        &&& state.0.0.instance_id() == id
        &&& state.0.1.instance_id() == id
        &&& state.1.0.instance_id() == id
        &&& state.1.1.instance_id() == id
    }
}

} // verus!
