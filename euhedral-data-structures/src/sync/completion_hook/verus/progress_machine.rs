// verus: proven
//! Tokenized operation phases and the objective state that records them.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::ProtocolKey;
use super::progress_journal::{TraceJournal, saved_contents};
use crate::sync::claim_cell::release_site::ReleaseSites;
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

        #[sharding(variable)]
        pub active_ids: Set<nat>,

        #[sharding(variable)]
        pub completed: Set<nat>,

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
            init active_ids = Set::empty();
            init completed = Set::empty();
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
            update active_ids = pre.active_ids.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        begin_fire() {
            add pending += set { (pre.next, Phase::Publishing) };
            update active = pre.active.insert((pre.next, Phase::Publishing));
            update active_ids = pre.active_ids.insert(pre.next);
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
            assert !pre.completed.contains(id);
            update active = pre.active.remove((id, Phase::Returning));
            update active_ids = pre.active_ids.remove(id);
            update completed = pre.completed.insert(id);
        }
    }

    #[invariant]
    pub fn active_matches_pending(&self) -> bool {
        self.active =~= self.pending
    }

    property! {
        has_finished(id: nat) {
            assert id < pre.next && !pre.active_ids.contains(id) ==> pre.completed.contains(id);
        }
    }

    #[invariant]
    pub fn every_started_operation_is_tracked(&self) -> bool {
        forall|id: nat| #![trigger self.active_ids.contains(id)] #![trigger self.completed.contains(id)]
            (id < self.next) == (self.active_ids.contains(id) || self.completed.contains(id))
            && !(self.active_ids.contains(id) && self.completed.contains(id))
    }

    #[invariant]
    pub fn active_ids_match_pending(&self) -> bool {
        &&& forall|entry: (nat, Phase)| #[trigger] self.active.contains(entry)
            ==> self.active_ids.contains(entry.0)
        &&& forall|id: nat| #[trigger] self.active_ids.contains(id)
            ==> exists|phase: Phase| #[trigger] self.active.contains((id, phase))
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
    fn begin_registration_inductive(pre: Self, post: Self) {
        assert forall|id: nat| #[trigger] post.active_ids.contains(id)
            implies exists|phase: Phase| #[trigger] post.active.contains((id, phase)) by {
            let phase = if id == pre.next { Phase::Registering } else {
                choose|phase: Phase| #[trigger] pre.active.contains((id, phase))
            };
            assert(post.active.contains((id, phase)));
        }
    }

    #[inductive(begin_fire)]
    fn begin_fire_inductive(pre: Self, post: Self) {
        assert forall|id: nat| #[trigger] post.active_ids.contains(id)
            implies exists|phase: Phase| #[trigger] post.active.contains((id, phase)) by {
            let phase = if id == pre.next { Phase::Publishing } else {
                choose|phase: Phase| #[trigger] pre.active.contains((id, phase))
            };
            assert(post.active.contains((id, phase)));
        }
    }

    #[inductive(resolve_callback)]
    fn resolve_callback_inductive(pre: Self, post: Self, id: nat, invoked: bool) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self, id: nat, before: Phase, after: Phase) {
        assert forall|active: nat| #[trigger] post.active_ids.contains(active)
            implies exists|phase: Phase| #[trigger] post.active.contains((active, phase)) by {
            let phase = if active == id { after } else {
                choose|phase: Phase| #[trigger] pre.active.contains((active, phase))
            };
            assert(post.active.contains((active, phase)));
        }
    }

    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self, id: nat) {}
});

objective_tokens!(CompletionProgress { next, active, active_ids, completed, pending, callbacks, awaiting_callback, outcomes });

pub(super) type Instance = CompletionProgress::Instance;
pub(super) type Pending = CompletionProgress::pending;
pub(super) type Submission = CompletionProgress::callbacks;
type State = (
    ((CompletionProgress::next, CompletionProgress::active), (CompletionProgress::active_ids, CompletionProgress::completed)),
    (((CompletionProgress::awaiting_callback, CompletionProgress::outcomes), TraceJournal), ReleaseSites::issued),
);

pub(super) tracked struct ProgressSeed {
    pub tracked instance: Instance,
    pub tracked sites: ReleaseSites::Instance,
    pub tracked state: State,
}

impl ProgressSeed {
    pub(super) open spec fn id(&self) -> InstanceId {
        self.instance.id()
    }

    pub(super) open spec fn wf(&self, key: ProtocolKey) -> bool {
        ProgressPredicate::inv((self.id(), key, self.sites.id()), self.state)
    }
}

pub(super) type ProgressInvariant = ObjectiveInvariant<(InstanceId, ProtocolKey, InstanceId), State, ProgressPredicate>;

pub(super) struct ProgressPredicate;

impl InvariantPredicate<(InstanceId, ProtocolKey, InstanceId), State> for ProgressPredicate {
    open spec fn inv(key: (InstanceId, ProtocolKey, InstanceId), state: State) -> bool {
        let id = key.0;
        let ((next, active), (active_ids, completed)) = state.0;
        let (((awaiting, outcomes), journal), issued) = state.1;
        &&& issued.instance_id() == key.2
        &&& next.value() == issued.value()
        &&& next.instance_id() == id
        &&& active.instance_id() == id
        &&& active_ids.instance_id() == id
        &&& completed.instance_id() == id
        &&& awaiting.instance_id() == id
        &&& outcomes.instance_id() == id
        &&& journal.0.dom() =~= completed.value()
        &&& journal.1@.is_some() ==> {
            let first = journal.1@.unwrap();
            &&& journal.0.dom().contains(first)
            &&& saved_contents(journal.0[first]).fire.is_some()
            &&& saved_contents(journal.0[first]).fire.unwrap().first
        }
        &&& forall|operation: nat| #[trigger] journal.0.dom().contains(operation)
            ==> saved_contents(journal.0[operation]).valid(key.1, key.2, operation)
    }
}

} // verus!
