// verus: proven
//! Tokenized operation phases and the objective state that records them.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::ProtocolKey;
use super::progress_journal::{TraceJournal, saved_contents};
use crate::sync::claim_cell::release_site::ReleaseSites;
use crate::sync::claim_cell::slot_occupancy::{SlotOccupancy, Visit};
use euhedral_weak_memory::atomic_weak::full_fence::Event;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;
use vstd::shared::Shared;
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

/// What one call of the hook has done: nothing yet, begun `operation`, or finished it.
pub ghost struct CallState {
    pub operation: Option<nat>,
    pub finished: bool,
}

impl CallState {
    pub open spec fn idle() -> Self { CallState { operation: None, finished: false } }

    pub open spec fn busy(operation: nat) -> Self { CallState { operation: Some(operation), finished: false } }

    pub open spec fn done(operation: nat) -> Self { CallState { operation: Some(operation), finished: true } }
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

pub open spec fn held_by_someone(hands: Map<nat, Set<nat>>, callback: nat) -> bool {
    exists|id: nat| #[trigger] hands.dom().contains(id) && hands[id].contains(callback)
}

pub open spec fn operations_tracked(next: nat, active: Set<nat>, completed: Map<nat, bool>) -> bool {
    forall|id: nat| #![trigger active.contains(id)] #![trigger completed.dom().contains(id)] {
        &&& (id < next) == (active.contains(id) || completed.dom().contains(id))
        &&& !(active.contains(id) && completed.dom().contains(id))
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
        pub completed: Map<nat, bool>,

        #[sharding(multiset)]
        pub calls: Multiset<CallState>,

        #[sharding(set)]
        pub pending: Set<(nat, Phase)>,

        #[sharding(map)]
        pub hands: Map<nat, Set<nat>>,

        #[sharding(variable)]
        pub hand_contents: Map<nat, Set<nat>>,

        #[sharding(variable)]
        pub stored: Option<nat>,

        #[sharding(set)]
        pub callbacks: Set<nat>,

        #[sharding(variable)]
        pub awaiting_callback: Set<nat>,

        #[sharding(variable)]
        pub outcomes: Map<nat, bool>,

        #[sharding(persistent_set)]
        pub registrations: Set<nat>,

        #[sharding(persistent_map)]
        pub offers: Map<nat, Loc>,

        #[sharding(persistent_set)]
        pub decisions: Set<(nat, bool)>,

        #[sharding(set)]
        pub first_fires: Set<nat>,

        #[sharding(option)]
        pub first_gate: Option<()>,

        #[sharding(persistent_option)]
        pub first_claim: Option<nat>,

        #[sharding(persistent_set)]
        pub placed: Set<nat>,

        #[sharding(set)]
        pub invoked: Set<nat>,

        #[sharding(map)]
        pub ran_by: Map<nat, Set<nat>>,

        #[sharding(persistent_map)]
        pub finished_runs: Map<nat, Set<nat>>,

        #[sharding(set)]
        pub unpublished: Set<nat>,

        #[sharding(persistent_map)]
        pub publications: Map<nat, Event>,

        #[sharding(option)]
        pub unshared_mode: Option<()>,

        #[sharding(persistent_option)]
        pub shared_mode: Option<()>,

        #[sharding(not_tokenized)]
        pub ran_in: Map<nat, nat>,
    }

    init! {
        empty() {
            init next = 0;
            init active = Set::empty();
            init active_ids = Set::empty();
            init completed = Map::empty();
            init calls = Multiset::empty();
            init pending = Set::empty();
            init hands = Map::empty();
            init hand_contents = Map::empty();
            init stored = None;
            init callbacks = Set::empty();
            init awaiting_callback = Set::empty();
            init outcomes = Map::empty();
            init registrations = Set::empty();
            init offers = Map::empty();
            init decisions = Set::empty();
            init first_fires = Set::empty();
            init first_gate = Some(());
            init first_claim = None;
            init placed = Set::empty();
            init invoked = Set::empty();
            init ran_by = Map::empty();
            init finished_runs = Map::empty();
            init unpublished = Set::empty();
            init publications = Map::empty();
            init unshared_mode = Some(());
            init shared_mode = None;
            init ran_in = Map::empty();
        }
    }

    transition! {
        share_hook() {
            remove unshared_mode -= Some(());
            add shared_mode (union)= Some(());
        }
    }

    property! {
        unshared_excludes_first_claim(first: nat) {
            have unshared_mode >= Some(());
            have first_claim >= Some(first);
            assert false;
        }
    }

    transition! {
        open_call() {
            add calls += { CallState::idle() };
        }
    }

    transition! {
        begin_registration(offered: Loc) {
            remove calls -= { CallState::idle() };
            add calls += { CallState::busy(pre.next) };
            add pending += set { (pre.next, Phase::Registering) };
            add callbacks += set { pre.next };
            add registrations (union)= set { pre.next };
            add offers (union)= [pre.next => offered];
            add hands += [pre.next => Set::empty().insert(pre.next)];
            add ran_by += [pre.next => Set::empty()];
            update hand_contents = pre.hand_contents.insert(pre.next, Set::empty().insert(pre.next));
            update active = pre.active.insert((pre.next, Phase::Registering));
            update awaiting_callback = pre.awaiting_callback.insert(pre.next);
            update active_ids = pre.active_ids.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        begin_fire() {
            have shared_mode >= Some(());
            remove calls -= { CallState::idle() };
            add calls += { CallState::busy(pre.next) };
            add pending += set { (pre.next, Phase::Publishing) };
            add unpublished += set { pre.next };
            add hands += [pre.next => Set::empty()];
            add ran_by += [pre.next => Set::empty()];
            update hand_contents = pre.hand_contents.insert(pre.next, Set::empty());
            update active = pre.active.insert((pre.next, Phase::Publishing));
            update active_ids = pre.active_ids.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        begin_first_fire() {
            have unshared_mode >= Some(());
            remove calls -= { CallState::idle() };
            add calls += { CallState::busy(pre.next) };
            add pending += set { (pre.next, Phase::Publishing) };
            add unpublished += set { pre.next };
            add hands += [pre.next => Set::empty()];
            add ran_by += [pre.next => Set::empty()];
            update hand_contents = pre.hand_contents.insert(pre.next, Set::empty());
            update active = pre.active.insert((pre.next, Phase::Publishing));
            update active_ids = pre.active_ids.insert(pre.next);
            update next = pre.next + 1;
        }
    }

    transition! {
        deposit(operation: nat, offered: nat, held: Set<nat>) {
            require held.contains(offered) && pre.stored.is_none();
            remove hands -= [operation => held];
            add hands += [operation => held.remove(offered)];
            update hand_contents = pre.hand_contents.insert(operation, held.remove(offered));
            update stored = Some(offered);
        }
    }

    transition! {
        witness_placed(operation: nat, held: Set<nat>, occupant: nat) {
            have hands >= [operation => held];
            require pre.stored == Some(occupant);
            assert !held.contains(occupant);
            add placed (union)= set { occupant };
        }
    }

    transition! {
        withdraw(operation: nat, claimed: nat, held: Set<nat>) {
            require pre.stored == Some(claimed);
            remove hands -= [operation => held];
            assert !held.contains(claimed);
            add hands += [operation => held.insert(claimed)];
            update hand_contents = pre.hand_contents.insert(operation, held.insert(claimed));
            update stored = None;
        }
    }

    transition! {
        invoke_callback(operation: nat, id: nat, held: Set<nat>, first: nat, runs: Set<nat>) {
            have first_claim >= Some(first);
            require held.contains(id);
            remove hands -= [operation => held];
            add hands += [operation => held.remove(id)];
            update hand_contents = pre.hand_contents.insert(operation, held.remove(id));
            remove callbacks -= set { id };
            update awaiting_callback = pre.awaiting_callback.remove(id);
            update outcomes = pre.outcomes.insert(id, true);
            add invoked += set { id };
            remove ran_by -= [operation => runs];
            add ran_by += [operation => runs.insert(id)];
            update ran_in = pre.ran_in.insert(id, operation);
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
        claim_first(id: nat, write: Event) {
            have shared_mode >= Some(());
            have pending >= set { (id, Phase::Publishing) };
            remove first_gate -= Some(());
            remove unpublished -= set { id };
            add publications (union)= [id => write];
            add first_claim (union)= Some(id);
        }
    }

    transition! {
        claim_first_unshared(id: nat, write: Event) {
            have pending >= set { (id, Phase::Publishing) };
            remove unshared_mode -= Some(());
            add shared_mode (union)= Some(());
            remove first_gate -= Some(());
            remove unpublished -= set { id };
            add publications (union)= [id => write];
            add first_claim (union)= Some(id);
        }
    }

    transition! {
        publish_later(id: nat, write: Event, first: nat) {
            have pending >= set { (id, Phase::Publishing) };
            have first_claim >= Some(first);
            remove unpublished -= set { id };
            assert first != id;
            add publications (union)= [id => write];
        }
    }

    transition! {
        finish(id: nat, runs: Set<nat>) {
            remove pending -= set { (id, Phase::Returning) };
            remove hands -= [id => Set::empty()];
            update hand_contents = pre.hand_contents.remove(id);
            assert !pre.completed.dom().contains(id);
            update active = pre.active.remove((id, Phase::Returning));
            update active_ids = pre.active_ids.remove(id);
            update completed = pre.completed.insert(id, false);
            remove calls -= { CallState::busy(id) };
            add calls += { CallState::done(id) };
            remove ran_by -= [id => runs];
            add finished_runs (union)= [id => runs];
        }
    }

    transition! {
        finish_first_fire(id: nat, runs: Set<nat>) {
            have first_claim >= Some(id);
            remove pending -= set { (id, Phase::Returning) };
            remove hands -= [id => Set::empty()];
            update hand_contents = pre.hand_contents.remove(id);
            assert !pre.completed.dom().contains(id);
            update active = pre.active.remove((id, Phase::Returning));
            update active_ids = pre.active_ids.remove(id);
            update completed = pre.completed.insert(id, true);
            remove calls -= { CallState::busy(id) };
            add calls += { CallState::done(id) };
            remove ran_by -= [id => runs];
            add finished_runs (union)= [id => runs];
            add first_fires += set { id };
        }
    }

    transition! {
        finish_acceptance(id: nat, runs: Set<nat>) {
            have registrations >= set { id };
            remove pending -= set { (id, Phase::Returning) };
            remove hands -= [id => Set::empty()];
            update hand_contents = pre.hand_contents.remove(id);
            assert !pre.completed.dom().contains(id);
            update active = pre.active.remove((id, Phase::Returning));
            update active_ids = pre.active_ids.remove(id);
            update completed = pre.completed.insert(id, false);
            remove calls -= { CallState::busy(id) };
            add calls += { CallState::done(id) };
            remove ran_by -= [id => runs];
            add finished_runs (union)= [id => runs];
            add decisions (union)= set { (id, true) };
        }
    }

    transition! {
        finish_refusal(id: nat, runs: Set<nat>) {
            have registrations >= set { id };
            remove pending -= set { (id, Phase::Returning) };
            remove hands -= [id => Set::empty().insert(id)];
            update hand_contents = pre.hand_contents.remove(id);
            remove callbacks -= set { id };
            update awaiting_callback = pre.awaiting_callback.remove(id);
            update outcomes = pre.outcomes.insert(id, false);
            assert !pre.completed.dom().contains(id);
            update active = pre.active.remove((id, Phase::Returning));
            update active_ids = pre.active_ids.remove(id);
            update completed = pre.completed.insert(id, false);
            remove calls -= { CallState::busy(id) };
            add calls += { CallState::done(id) };
            remove ran_by -= [id => runs];
            add finished_runs (union)= [id => runs];
            add decisions (union)= set { (id, false) };
        }
    }

    transition! {
        witness_run(id: nat) {
            require pre.active_ids.is_empty();
            require pre.outcomes.dom().contains(id) && pre.outcomes[id];
            birds_eye let operation = pre.ran_in[id];
            birds_eye let runs = pre.finished_runs[operation];
            add finished_runs (union)= [operation => runs];
            assert runs.contains(id);
            assert pre.completed.dom().contains(operation);
        }
    }

    #[invariant]
    pub fn active_matches_pending(&self) -> bool {
        self.active =~= self.pending
    }

    property! {
        has_finished(id: nat) {
            assert id < pre.next && !pre.active_ids.contains(id) ==> pre.completed.dom().contains(id);
        }
    }

    property! {
        finished_first_fire(id: nat) {
            have first_fires >= set { id };
            assert pre.completed.dom().contains(id) && pre.completed[id];
        }
    }

    property! {
        first_receipt_matches_claim(id: nat, first: nat) {
            have first_fires >= set { id };
            have first_claim >= Some(first);
            assert id == first;
        }
    }

    property! {
        first_receipts_agree(first: nat, second: nat) {
            have first_fires >= set { first };
            have first_fires >= set { second };
            assert first == second;
        }
    }

    property! {
        refused_never_ran(id: nat, operation: nat, runs: Set<nat>) {
            have decisions >= set { (id, false) };
            have finished_runs >= [operation => runs];
            assert !runs.contains(id);
        }
    }

    property! {
        ran_in_one_operation(id: nat, a: nat, a_runs: Set<nat>, b: nat, b_runs: Set<nat>) {
            have finished_runs >= [a => a_runs];
            have finished_runs >= [b => b_runs];
            require a_runs.contains(id) && b_runs.contains(id);
            assert a == b;
        }
    }

    #[invariant]
    pub fn recorded_runs_name_their_operation(&self) -> bool {
        &&& forall|operation: nat, id: nat| self.ran_by.dom().contains(operation)
            && #[trigger] self.ran_by[operation].contains(id)
            ==> self.ran_in.dom().contains(id) && self.ran_in[id] == operation
        &&& forall|operation: nat, id: nat| self.finished_runs.dom().contains(operation)
            && #[trigger] self.finished_runs[operation].contains(id)
            ==> self.ran_in.dom().contains(id) && self.ran_in[id] == operation
    }

    #[invariant]
    pub fn every_run_is_recorded(&self) -> bool {
        &&& forall|id: nat| #![trigger self.ran_in.dom().contains(id)] #![trigger self.outcomes.dom().contains(id)]
            self.ran_in.dom().contains(id) <==> self.outcomes.dom().contains(id) && self.outcomes[id]
        &&& forall|id: nat| #[trigger] self.ran_in.dom().contains(id) ==> {
            let operation = self.ran_in[id];
            ||| self.ran_by.dom().contains(operation) && self.ran_by[operation].contains(id)
            ||| self.finished_runs.dom().contains(operation) && self.finished_runs[operation].contains(id)
        }
    }

    #[invariant]
    pub fn runs_belong_to_active_operations(&self) -> bool {
        self.ran_by.dom() =~= self.active_ids
    }

    #[invariant]
    pub fn finished_runs_are_completed(&self) -> bool {
        forall|id: nat| #[trigger] self.finished_runs.dom().contains(id) ==> self.completed.dom().contains(id)
    }

    #[invariant]
    pub fn first_claim_follows_gate(&self) -> bool {
        self.first_gate.is_some() == self.first_claim.is_none()
    }

    #[invariant]
    pub fn unshared_mode_excludes_publications(&self) -> bool {
        &&& self.unshared_mode.is_some() != self.shared_mode.is_some()
        &&& self.unshared_mode.is_some() ==> {
            &&& self.publications.is_empty()
            &&& self.first_claim.is_none()
            &&& self.first_gate.is_some()
        }
    }

    #[invariant]
    pub fn publication_is_once_per_fire(&self) -> bool {
        &&& forall|id: nat| #[trigger] self.unpublished.contains(id)
            ==> id < self.next && !self.publications.dom().contains(id)
        &&& forall|id: nat| #[trigger] self.publications.dom().contains(id) ==> id < self.next
        &&& self.first_claim.is_some() ==> self.publications.dom().contains(self.first_claim.unwrap())
    }

    #[invariant]
    pub fn first_fires_are_claimed(&self) -> bool {
        forall|id: nat| #[trigger] self.first_fires.contains(id) ==> self.first_claim == Some(id)
    }

    #[invariant]
    pub fn invoked_callbacks_ran(&self) -> bool {
        forall|id: nat| #[trigger] self.invoked.contains(id)
            <==> self.outcomes.dom().contains(id) && self.outcomes[id]
    }

    #[invariant]
    pub fn placed_callbacks_were_issued(&self) -> bool {
        forall|id: nat| #[trigger] self.placed.contains(id) ==> id < self.next
    }

    #[invariant]
    pub fn first_fires_are_recorded(&self) -> bool {
        forall|id: nat| #[trigger] self.first_fires.contains(id)
            ==> self.completed.dom().contains(id) && self.completed[id]
    }

    #[invariant]
    pub fn every_started_operation_is_tracked(&self) -> bool {
        forall|id: nat| #![trigger self.active_ids.contains(id)] #![trigger self.completed.dom().contains(id)]
            (id < self.next) == (self.active_ids.contains(id) || self.completed.dom().contains(id))
            && !(self.active_ids.contains(id) && self.completed.dom().contains(id))
    }

    #[invariant]
    pub fn active_ids_match_pending(&self) -> bool {
        &&& forall|entry: (nat, Phase)| #[trigger] self.active.contains(entry)
            ==> self.active_ids.contains(entry.0)
        &&& forall|id: nat| #[trigger] self.active_ids.contains(id)
            ==> exists|phase: Phase| #[trigger] self.active.contains((id, phase))
    }

    property! {
        terminal_occupant() {
            assert pre.active_ids.is_empty() ==> pre.awaiting_callback =~= match pre.stored {
                Some(callback) => Set::empty().insert(callback),
                None => Set::empty(),
            };
        }
    }

    property! {
        returning_is_active(id: nat) {
            have pending >= set { (id, Phase::Returning) };
            assert pre.active_ids.contains(id);
        }
    }

    property! {
        tracked_operations() {
            assert operations_tracked(pre.next, pre.active_ids, pre.completed);
        }
    }

    property! {
        completed_registration(id: nat, accepted: bool) {
            have decisions >= set { (id, accepted) };
            assert pre.completed.dom().contains(id);
            assert if accepted {
                pre.awaiting_callback.contains(id) || (pre.outcomes.dom().contains(id) && pre.outcomes[id])
            } else {
                pre.outcomes.dom().contains(id) && !pre.outcomes[id]
            };
        }
    }

    #[invariant]
    pub fn hands_belong_to_active_operations(&self) -> bool {
        self.hands == self.hand_contents && self.hand_contents.dom() =~= self.active_ids
    }

    #[invariant]
    pub fn unresolved_have_custody(&self) -> bool {
        forall|callback: nat| #[trigger] self.awaiting_callback.contains(callback)
            == (self.stored == Some(callback) || held_by_someone(self.hand_contents, callback))
    }

    #[invariant]
    pub fn no_double_custody(&self) -> bool {
        &&& forall|id: nat| #[trigger] self.hand_contents.dom().contains(id) && self.stored.is_some()
            ==> !self.hand_contents[id].contains(self.stored.unwrap())
        &&& forall|a: nat, b: nat, callback: nat|
            #![trigger self.hand_contents[a].contains(callback), self.hand_contents[b].contains(callback)]
            self.hand_contents.dom().contains(a) && self.hand_contents.dom().contains(b)
            && self.hand_contents[a].contains(callback) && self.hand_contents[b].contains(callback) ==> a == b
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
    pub fn every_registration_has_a_callback(&self) -> bool {
        forall|id: nat| #[trigger] self.registrations.contains(id)
            ==> self.awaiting_callback.contains(id) || self.outcomes.dom().contains(id)
    }

    #[invariant]
    pub fn offers_have_issued_ids(&self) -> bool {
        forall|id: nat| #[trigger] self.offers.dom().contains(id) ==> id < self.next
    }

    #[invariant]
    pub fn decisions_match_outcomes(&self) -> bool {
        &&& forall|id: nat| #[trigger] self.decisions.contains((id, true))
            ==> self.completed.dom().contains(id) && self.registrations.contains(id) && !self.decisions.contains((id, false))
        &&& forall|id: nat| #[trigger] self.decisions.contains((id, false))
            <==> self.outcomes.dom().contains(id) && !self.outcomes[id]
        &&& forall|id: nat| #[trigger] self.decisions.contains((id, false)) ==> self.completed.dom().contains(id)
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

    #[inductive(share_hook)]
    fn share_hook_inductive(pre: Self, post: Self) {}

    #[inductive(open_call)]
    fn open_call_inductive(pre: Self, post: Self) {}

    #[inductive(begin_registration)]
    fn begin_registration_inductive(pre: Self, post: Self, offered: Loc) {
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

    #[inductive(begin_first_fire)]
    fn begin_first_fire_inductive(pre: Self, post: Self) {
        assert forall|id: nat| #[trigger] post.active_ids.contains(id)
            implies exists|phase: Phase| #[trigger] post.active.contains((id, phase)) by {
            let phase = if id == pre.next { Phase::Publishing } else {
                choose|phase: Phase| #[trigger] pre.active.contains((id, phase))
            };
            assert(post.active.contains((id, phase)));
        }
    }

    #[inductive(invoke_callback)]
    fn invoke_callback_inductive(
        pre: Self, post: Self, operation: nat, id: nat, held: Set<nat>, first: nat, runs: Set<nat>,
    ) {
        assert(pre.hand_contents.dom().contains(operation));
        assert(post.hand_contents.dom() =~= pre.hand_contents.dom());
        assert(post.hands =~= post.hand_contents);
    }

    #[inductive(witness_run)]
    fn witness_run_inductive(pre: Self, post: Self, id: nat) {
        assert(post.finished_runs =~= pre.finished_runs);
    }

    #[inductive(deposit)]
    fn deposit_inductive(pre: Self, post: Self, operation: nat, offered: nat, held: Set<nat>) {
        assert(pre.hand_contents.dom().contains(operation));
        assert(post.hand_contents.dom() =~= pre.hand_contents.dom());
        assert(post.hands =~= post.hand_contents);
    }

    #[inductive(witness_placed)]
    fn witness_placed_inductive(pre: Self, post: Self, operation: nat, held: Set<nat>, occupant: nat) {
        assert(pre.awaiting_callback.contains(occupant));
    }

    #[inductive(claim_first)]
    fn claim_first_inductive(pre: Self, post: Self, id: nat, write: Event) {}

    #[inductive(claim_first_unshared)]
    fn claim_first_unshared_inductive(pre: Self, post: Self, id: nat, write: Event) {}

    #[inductive(publish_later)]
    fn publish_later_inductive(pre: Self, post: Self, id: nat, write: Event, first: nat) {}

    #[inductive(withdraw)]
    fn withdraw_inductive(pre: Self, post: Self, operation: nat, claimed: nat, held: Set<nat>) {
        assert(pre.hand_contents.dom().contains(operation));
        assert(post.hand_contents.dom() =~= pre.hand_contents.dom());
        assert(post.hands =~= post.hand_contents);
    }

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
    fn finish_inductive(pre: Self, post: Self, id: nat, runs: Set<nat>) {}

    #[inductive(finish_first_fire)]
    fn finish_first_fire_inductive(pre: Self, post: Self, id: nat, runs: Set<nat>) {}

    #[inductive(finish_acceptance)]
    fn finish_acceptance_inductive(pre: Self, post: Self, id: nat, runs: Set<nat>) {}

    #[inductive(finish_refusal)]
    fn finish_refusal_inductive(pre: Self, post: Self, id: nat, runs: Set<nat>) {
        assert(pre.hand_contents.dom().contains(id));
        assert(pre.hand_contents[id] =~= Set::empty().insert(id));
        assert(pre.hand_contents[id].contains(id));
        assert(pre.stored != Some(id));
        assert forall|callback: nat| #[trigger] post.awaiting_callback.contains(callback)
            == (post.stored == Some(callback) || held_by_someone(post.hand_contents, callback)) by {
            if held_by_someone(post.hand_contents, callback) {
                let holder = choose|operation: nat| #[trigger] post.hand_contents.dom().contains(operation)
                    && post.hand_contents[operation].contains(callback);
                assert(holder != id);
                assert(pre.hand_contents.dom().contains(holder));
                assert(pre.hand_contents[holder].contains(callback));
                assert(held_by_someone(pre.hand_contents, callback));
                if callback == id {
                    assert(pre.hand_contents[id].contains(callback));
                    assert(holder == id);
                }
            }
            if post.awaiting_callback.contains(callback) && held_by_someone(pre.hand_contents, callback) {
                let holder = choose|operation: nat| #[trigger] pre.hand_contents.dom().contains(operation)
                    && pre.hand_contents[operation].contains(callback);
                assert(callback != id);
                assert(holder != id);
                assert(post.hand_contents.dom().contains(holder));
                assert(post.hand_contents[holder].contains(callback));
            }
        }
    }
});

objective_tokens!(CompletionProgress { next, active, active_ids, completed, pending, hands, hand_contents, stored, callbacks, awaiting_callback, outcomes, first_gate, first_claim, unshared_mode, shared_mode });

pub(super) type Instance = CompletionProgress::Instance;
pub tracked struct Pending {
    pub tracked phase: CompletionProgress::pending,
    pub tracked held: CompletionProgress::hands,
    pub tracked ran: CompletionProgress::ran_by,
    /// Lets the operation claim the slot. A claim leaves it in the slot, and finishing needs it back.
    pub tracked visit: Visit,
}

impl Pending {
    pub open spec fn element(&self) -> (nat, Phase) { self.phase.element() }

    pub open spec fn wf(&self) -> bool {
        self.held.instance_id() == self.phase.instance_id() && self.held.key() == self.phase.element().0
            && self.ran.instance_id() == self.phase.instance_id() && self.ran.key() == self.phase.element().0
    }

    pub open spec fn instance_id(&self) -> InstanceId { self.phase.instance_id() }

    pub open spec fn callbacks(&self) -> Set<nat> { self.held.value() }

    pub open spec fn ran(&self) -> Set<nat> { self.ran.value() }
}

/// Which value was offered under one callback id. The transition that hands out the id names the
/// agreement on its value, so an id has one value for good.
#[verifier::reject_recursive_types(T)]
pub tracked struct Offer<T> {
    pub tracked name: CompletionProgress::offers,
    pub tracked value: Shared<FracGhost<T>>,
}

impl<T> Offer<T> {
    pub open spec fn names(&self, ledger: InstanceId, id: nat, value: T) -> bool {
        &&& self.name.instance_id() == ledger
        &&& self.name.key() == id
        &&& self.name.value() == self.value@.id()
        &&& self.value@@ == value
    }

    pub proof fn duplicate(tracked &self) -> (tracked copy: Self)
        ensures forall|ledger: InstanceId, id: nat, value: T| #[trigger] copy.names(ledger, id, value) == self.names(ledger, id, value),
    {
        Offer { name: self.name.clone(), value: self.value.clone() }
    }

    /// Two offers under one id of one ledger name the same value.
    pub proof fn agree(tracked &self, tracked other: &Self, ledger: InstanceId, id: nat, a: T, b: T)
        requires self.names(ledger, id, a), other.names(ledger, id, b),
        ensures a == b,
    {
        self.name.agree(&other.name);
        self.value.borrow().agree(other.value.borrow());
    }
}

/// Shows that a runner was called for one callback id, and which value that id names.
#[verifier::reject_recursive_types(T)]
pub tracked struct Ran<T> {
    pub tracked receipt: Invoked,
    pub tracked offer: Offer<T>,
}

/// The [`Ran`] token of a call that may have run nothing.
pub type MaybeRan<T> = Option<Ran<T>>;

impl<T> Ran<T> {
    pub open spec fn instance_id(&self) -> InstanceId { self.receipt.instance_id() }
    pub open spec fn element(&self) -> nat { self.receipt.element() }
}

pub(super) type Submission = CompletionProgress::callbacks;
pub(super) type RegistrationStart = CompletionProgress::registrations;
pub type RegistrationDecision = CompletionProgress::decisions;
pub type FirstFireReceipt = CompletionProgress::first_fires;
pub(super) type PublishPermit = CompletionProgress::unpublished;
pub type Publication = CompletionProgress::publications;
pub(super) type FirstGate = CompletionProgress::first_gate;
pub type FirstClaim = CompletionProgress::first_claim;
pub(super) type UnsharedMode = CompletionProgress::unshared_mode;
pub(super) type SharedMode = CompletionProgress::shared_mode;
pub type Placed = CompletionProgress::placed;
pub(super) type Invoked = CompletionProgress::invoked;
pub(super) type Call = CompletionProgress::calls;
pub type Runs = CompletionProgress::finished_runs;
type State = (
    ((CompletionProgress::next, CompletionProgress::active), (CompletionProgress::active_ids, CompletionProgress::completed)),
    (
        (((CompletionProgress::awaiting_callback, CompletionProgress::outcomes), TraceJournal), ReleaseSites::issued),
        ((CompletionProgress::hand_contents, CompletionProgress::stored), SlotOccupancy::mirror),
    ),
);

pub(super) tracked struct ProgressSeed {
    pub tracked instance: Instance,
    pub tracked sites: ReleaseSites::Instance,
    pub tracked occupancy: SlotOccupancy::Instance,
    pub tracked state: State,
    pub tracked gate: FirstGate,
    pub tracked unshared: UnsharedMode,
}

impl ProgressSeed {
    pub(super) open spec fn id(&self) -> InstanceId {
        self.instance.id()
    }

    pub(super) open spec fn wf(&self, key: ProtocolKey) -> bool {
        &&& self.gate.instance_id() == self.id()
        &&& self.unshared.instance_id() == self.id()
        &&& ProgressPredicate::inv((self.id(), key, self.sites.id(), self.occupancy.id()), self.state)
    }
}

pub(super) type ProgressInvariant = ObjectiveInvariant<(InstanceId, ProtocolKey, InstanceId, InstanceId), State, ProgressPredicate>;

pub(super) struct ProgressPredicate;

impl InvariantPredicate<(InstanceId, ProtocolKey, InstanceId, InstanceId), State> for ProgressPredicate {
    open spec fn inv(key: (InstanceId, ProtocolKey, InstanceId, InstanceId), state: State) -> bool {
        let id = key.0;
        let ((next, active), (active_ids, completed)) = state.0;
        let ((((awaiting, outcomes), journal), issued), ((hands, stored), occupant)) = state.1;
        &&& hands.instance_id() == id
        &&& stored.instance_id() == id
        &&& occupant.instance_id() == key.3
        &&& occupant.value() == (stored.value(), active_ids.value().len())
        &&& issued.instance_id() == key.2
        &&& next.value() == issued.value()
        &&& next.instance_id() == id
        &&& active.instance_id() == id
        &&& active_ids.instance_id() == id
        &&& completed.instance_id() == id
        &&& awaiting.instance_id() == id
        &&& outcomes.instance_id() == id
        &&& journal.dom() =~= completed.value().dom()
        &&& forall|operation: nat| #[trigger] journal.dom().contains(operation)
            ==> {
                let receipt = saved_contents(journal[operation]);
                &&& receipt.valid(key.1, key.2, operation)
                &&& receipt.first_fire() == completed.value()[operation]
            }
    }
}

} // verus!
