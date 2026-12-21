// verus: proven
//! Publication rights for records installed as the cohort root.

use super::UniqueKeyValueToken;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::encoding::Encoding;
use super::super::references::ReferenceCount;
use super::super::word::UNINITIALIZED;
use super::metadata::MetadataKey;
use super::refs_model::{RecordPublication, ReferenceUnits, RootPublication, root_publication};

euhedral_weak_memory::objective_tokens!(cohort_roots {
    Instance,
    state,
    messages
});

verus! {

broadcast use group_thread_view_axioms;

pub type PublicationKey = (InstanceId, nat);

pub(in crate::pool::banked_lifo) tracked struct CohortCas {
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub tracked roots: Option<(cohort_roots::messages, cohort_roots::messages)>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortSample {
    pub tracked message: cohort_roots::messages,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
}

pub ghost struct CohortMessage {
    pub word: u64,
    pub view: ThreadView,
    pub identity: Option<PublicationKey>,
    pub publication: Option<RecordPublication>,
}

impl CohortMessage {
    pub(in crate::pool::banked_lifo) open spec fn decoded(self, encoding: Encoding, registry: InstanceId) -> bool {
        exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == self.word && self.describes(encoding, registry, pair)
    }

    pub(in crate::pool::banked_lifo) proof fn decode(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize),
    )
        requires encoding.wf(), self.decoded(encoding, registry), encoding.valid(pair.0, pair.1),
            encoding.word(pair.0, pair.1) == self.word,
        ensures self.describes(encoding, registry, pair),
    {
        let known = choose|known: (u32, usize)| encoding.valid(known.0, known.1)
            && #[trigger] encoding.word(known.0, known.1) == self.word && self.describes(encoding, registry, known);
        encoding.same_word(pair, known);
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, encoding: Encoding, registry: InstanceId, pair: (u32, usize),
    ) -> bool {
        &&& self.word == encoding.word(pair.0, pair.1)
        &&& self.identity.is_some() == encoding.record_id(pair.1)
        &&& self.publication.is_some() == self.identity.is_some()
        &&& self.identity.is_some() ==> {
            let key = self.identity.unwrap();
            let publication = self.publication.unwrap();
            let record = publication.binding.key;
            &&& record.refs.1 == key.0
            &&& record.index == pair.1
            &&& record.registry == registry
            &&& !record.is_epoch
            &&& self.view.contains(publication.view)
        }
    }
}

pub(in crate::pool::banked_lifo) ghost enum CohortAction {
    Push,
    Remove,
    Admit,
    Drain,
    Clear,
}

impl CohortAction {
    pub(in crate::pool::banked_lifo) open spec fn dependent(self, encoding: Encoding, id: usize) -> bool {
        encoding.record_id(id) && (self == Self::Push || self == Self::Remove || self == Self::Clear)
    }

    pub(in crate::pool::banked_lifo) open spec fn allows(
        self, encoding: Encoding, previous: (u32, usize), next: (u32, usize),
    ) -> bool {
        match self {
            Self::Push => encoding.record_id(next.1) && next.1 != previous.1
                && (previous.0 > 0 || previous.1 == encoding.empty_id()) && next.0 == previous.0 + 1,
            Self::Remove => encoding.record_id(next.1) && next.1 != previous.1
                && previous.0 > 0 && next.0 == previous.0,
            Self::Admit => previous.0 > 0 && next.1 == previous.1 && next.0 + 1 == previous.0,
            Self::Drain => previous.0 > 0 && next.1 == previous.1 && next.0 == 0,
            Self::Clear => previous.0 == 0 && previous.1 != encoding.empty_id()
                && next == (0, encoding.empty_id()),
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootDependency<'a> {
    pub tracked count: &'a ReferenceCount,
    pub tracked units: &'a ReferenceUnits,
    pub ghost amount: u64,
}

impl RootDependency<'_> {
    pub(in crate::pool::banked_lifo) open spec fn acquired(
        self, registry: InstanceId, id: usize, view: ThreadView,
    ) -> bool {
        &&& self.count.wf()
        &&& self.count.key().registry == registry
        &&& self.count.key().index == id
        &&& self.units.acquired(self.count, view, self.amount)
    }
}

pub(in crate::pool::banked_lifo) type RootProposal = (RootPublication, ReferenceUnits);

pub ghost struct CohortRecords {
    pub used: Map<PublicationKey, RootPublication>,
    pub root: Option<PublicationKey>,
    pub budget: Option<ReferenceUnits>,
    pub messages: Map<nat, CohortMessage>,
}

pub open spec fn candidate_key(candidate: RootPublication) -> PublicationKey {
    (candidate.instance_id(), candidate.key())
}

pub(in crate::pool::banked_lifo) open spec fn belongs_to(candidate: RootPublication, registry: InstanceId, id: usize) -> bool {
    let key = candidate.value().binding.key;
    &&& !key.is_epoch
    &&& key.index == id
    &&& key.registry == registry
    &&& key.refs.1 == candidate.instance_id()
}

pub(in crate::pool::banked_lifo) open spec fn registered_publication(
    publication: RecordPublication, keys: Map<nat, MetadataKey>,
) -> bool {
    let key = publication.binding.key;
    let index = key.index as nat;
    keys.dom().contains(index) && keys[index] == key
}

impl CohortRecords {
    pub(in crate::pool::banked_lifo) open spec fn new_record(
        encoding: Encoding, previous: usize, next: (u32, usize), registry: InstanceId,
        proposed: Option<RootPublication>, view: ThreadView,
    ) -> bool {
        &&& proposed.is_some() == (encoding.record_id(next.1) && previous != next.1)
        &&& proposed.is_some() ==> {
            let publication = proposed.unwrap().value();
            &&& belongs_to(proposed.unwrap(), registry, next.1)
            &&& publication.fields.birth.point.hist().value(publication.fields.birth.last) == next.0
            &&& view.contains(publication.view)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(self, keys: Map<nat, MetadataKey>) -> bool {
        self.publication().is_some() ==> registered_publication(self.publication().unwrap(), keys)
    }

    pub(in crate::pool::banked_lifo) open spec fn proposed_root(
        encoding: Encoding, previous: (u32, usize), next: (u32, usize), registry: InstanceId,
        action: CohortAction, proposal: Option<RootProposal>, view: ThreadView,
    ) -> bool {
        &&& action.allows(encoding, previous, next)
        &&& Self::new_record(encoding, previous.1, next, registry,
            if proposal.is_some() { Some(proposal.unwrap().0) } else { None }, view)
        &&& proposal.is_some() ==> {
            let (right, units) = proposal.unwrap();
            &&& root_publication(right, units)
            &&& units.acquired_for(right.value().binding.key, view, (next.0 as u64 + 1) as u64)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn budget_matches_pair(
        self, encoding: Encoding, pair: (u32, usize), view: ThreadView,
    ) -> bool {
        &&& self.budget.is_some() == encoding.record_id(pair.1)
        &&& self.budget.is_some() ==> {
            let units = self.budget.unwrap();
            &&& self.publication().is_some()
            &&& units.publication.value() == self.publication().unwrap()
            &&& self.root == Some((units.publication.instance_id(), units.birth))
            &&& units.acquired_for(self.publication().unwrap().binding.key, view, (pair.0 as u64 + 1) as u64)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn budget_matches(
        self, encoding: Encoding, word: u64, view: ThreadView,
    ) -> bool {
        if word == UNINITIALIZED {
            self.budget.is_none()
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, view)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn recover_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.budget_matches(encoding, word, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.budget_matches_pair(encoding, pair, view),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word && self.budget_matches_pair(encoding, prior, view);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires self.budget_matches_pair(encoding, pair, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word, word != UNINITIALIZED,
        ensures self.budget_matches(encoding, word, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn forward_budget(
        &self, encoding: Encoding, word: u64, before: ThreadView, after: ThreadView,
    )
        requires self.budget_matches(encoding, word, before), after.contains(before),
        ensures self.budget_matches(encoding, word, after),
    {
        if word != UNINITIALIZED {
            let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, before);
            if self.budget.is_some() {
                let units = self.budget.unwrap();
                units.forward_for(self.publication().unwrap().binding.key, before, after, (pair.0 as u64 + 1) as u64);
            }
            self.record_budget(encoding, word, pair, after);
        }
    }

    pub open spec fn publication(self) -> Option<RecordPublication> {
        if self.root.is_some() { Some(self.used[self.root.unwrap()].value()) } else { None }
    }

    pub open spec fn snapshot(self, word: u64, view: ThreadView) -> CohortMessage {
        CohortMessage { word, view, identity: self.root, publication: self.publication() }
    }

    pub(in crate::pool::banked_lifo) proof fn describe_word(
        &self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires self.matches_word(encoding, registry, word), self.seen(view), word != UNINITIALIZED,
        ensures self.snapshot(word, view).decoded(encoding, registry),
    {
        let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word && self.matches(encoding, registry, pair.1);
        self.describe_snapshot(encoding, registry, pair, view);
    }

    pub(in crate::pool::banked_lifo) proof fn describe_snapshot(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize), view: ThreadView,
    )
        requires self.matches(encoding, registry, pair.1), self.seen(view),
        ensures self.snapshot(encoding.word(pair.0, pair.1), view).describes(encoding, registry, pair),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        self.root.is_some() ==> view.contains(self.used[self.root.unwrap()].value().view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, before: ThreadView, after: ThreadView)
        requires self.seen(before), after.contains(before),
        ensures self.seen(after),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(
        self, encoding: Encoding, registry: InstanceId, id: usize,
    ) -> bool {
        &&& self.root.is_some() == encoding.record_id(id)
        &&& self.root.is_some() ==> {
            let key = self.root.unwrap();
            &&& self.used.dom().contains(key)
            &&& candidate_key(self.used[key]) == key
            &&& belongs_to(self.used[key], registry, id)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn matches_word(
        self, encoding: Encoding, registry: InstanceId, word: u64,
    ) -> bool {
        if word == UNINITIALIZED {
            self.matches(encoding, registry, encoding.empty_id())
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word
                && self.matches(encoding, registry, pair.1)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_after_message(
        &self, prior: Self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires
            *self == (Self { messages: self.messages, ..prior }),
            prior.matches_word(encoding, registry, word),
            prior.budget_matches(encoding, word, view),
            prior.seen(view),
        ensures
            self.matches_word(encoding, registry, word),
            self.budget_matches(encoding, word, view),
            self.seen(view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn recover_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.matches_word(encoding, registry, word),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches(encoding, registry, pair.1),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word
            && self.matches(encoding, registry, prior.1);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            word != UNINITIALIZED, self.matches(encoding, registry, pair.1),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches_word(encoding, registry, word),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn begin(
        &self, encoding: Encoding, registry: InstanceId, view: ThreadView,
    )
        requires encoding.wf(), self.used.dom().is_empty(), self.root.is_none(), self.budget.is_none(),
        ensures self.matches_word(encoding, registry, UNINITIALIZED), self.budget_matches(encoding, UNINITIALIZED, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn initialize(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize), prior: ThreadView, view: ThreadView,
    )
        requires
            encoding.wf(), self.matches_word(encoding, registry, UNINITIALIZED), !encoding.record_id(pair.1),
            self.budget_matches(encoding, UNINITIALIZED, prior),
        ensures self.matches(encoding, registry, pair.1), self.budget_matches_pair(encoding, pair, view),
    {
    }
}

} // verus!

tokenized_state_machine! {
    cohort_roots {
        fields {
            #[sharding(variable)]
            pub state: CohortRecords,
            #[sharding(storage_map)]
            pub consumed: Map<PublicationKey, RootPublication>,
            #[sharding(storage_option)]
            pub budget: Option<ReferenceUnits>,
            #[sharding(persistent_map)]
            pub messages: Map<nat, CohortMessage>,
        }

        #[invariant]
        pub fn exact_rights(&self) -> bool {
            &&& self.consumed == self.state.used
            &&& self.budget == self.state.budget
            &&& self.messages == self.state.messages
            &&& forall|key: PublicationKey| #[trigger] self.consumed.dom().contains(key) ==>
                candidate_key(self.consumed[key]) == key
        }

        init! {
            start() {
                let records = CohortRecords { used: Map::empty(), root: None, budget: None, messages: Map::empty() };
                init state = records;
                init consumed = Map::empty();
                init budget = None;
                init messages = Map::empty();
            }
        }

        transition! {
            publish(publication: RootPublication) {
                let key = candidate_key(publication);
                require(!pre.state.used.dom().contains(key));
                deposit consumed += [key => publication];
                update state = CohortRecords { used: pre.state.used.insert(key, publication), root: Some(key), ..pre.state };
            }
        }

        transition! {
            clear() {
                update state = CohortRecords { root: None, ..pre.state };
            }
        }

        transition! {
            take_budget(units: ReferenceUnits) {
                require(pre.state.budget == Some(units));
                withdraw budget -= Some(units);
                update state = CohortRecords { budget: None, ..pre.state };
            }
        }

        transition! {
            put_budget(units: ReferenceUnits) {
                require(pre.state.budget.is_none());
                deposit budget += Some(units);
                update state = CohortRecords { budget: Some(units), ..pre.state };
            }
        }

        #[inductive(take_budget)]
        fn take_budget_inductive(pre: Self, post: Self, units: ReferenceUnits) {}

        #[inductive(put_budget)]
        fn put_budget_inductive(pre: Self, post: Self, units: ReferenceUnits) {}

        transition! {
            write_message(at: nat, word: u64, view: ThreadView) {
                require(!pre.state.messages.dom().contains(at));
                let message = pre.state.snapshot(word, view);
                add messages (union)= [at => message];
                update state = CohortRecords { messages: pre.state.messages.insert(at, message), ..pre.state };
            }
        }

        transition! {
            read_message(at: nat) {
                require(pre.state.messages.dom().contains(at));
                add messages (union)= [at => pre.state.messages[at]];
            }
        }

        #[inductive(write_message)]
        fn write_message_inductive(pre: Self, post: Self, at: nat, word: u64, view: ThreadView) {
            assert(post.messages =~= post.state.messages);
        }

        #[inductive(read_message)]
        fn read_message_inductive(pre: Self, post: Self, at: nat) {
            assert(pre.messages[at] == pre.state.messages[at]);
            assert(post.messages =~= pre.messages);
        }

        property! {
            used_right(key: PublicationKey, publication: RootPublication) {
                require(pre.state.used.dom().contains(key));
                require(pre.state.used[key] == publication);
                guard consumed >= [key => publication];
                assert(candidate_key(publication) == key);
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, publication: RootPublication) {}

        #[inductive(clear)]
        fn clear_inductive(pre: Self, post: Self) {}
    }
}

verus! {

impl cohort_roots::Instance {
    pub(in crate::pool::banked_lifo) proof fn edit_root(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: (u32, usize), next: (u32, usize), action: CohortAction,
        tracked proposal: Option<RootProposal>, before: ThreadView, after: ThreadView,
    ) -> (tracked retired: Option<ReferenceUnits>)
        requires
            old(state).instance_id() == self.id(),
            old(state).value().matches(encoding, registry, previous.1),
            old(state).value().budget_matches_pair(encoding, previous, before),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::proposed_root(encoding, previous, next, registry, action, proposal, after),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().budget_matches_pair(encoding, next, after),
            final(state).value().seen(after),
            proposal.is_some() ==> {
                &&& final(state).value().publication() == Some(proposal.unwrap().0.value())
                &&& final(state).value().root == Some(candidate_key(proposal.unwrap().0))
            },
            proposal.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
            retired.is_some() == encoding.record_id(previous.1),
            retired.is_some() ==> {
                let units = retired.unwrap();
                let previous_publication = old(state).value().publication().unwrap();
                let amount = if previous.1 == next.1 { previous.0 - next.0 } else { previous.0 + 1 };
                &&& units.publication.value() == previous_publication
                &&& old(state).value().root == Some((units.publication.instance_id(), units.birth))
                &&& units.acquired_for(previous_publication.binding.key, after, amount as u64)
            },
    {
        let prior = state.value();
        let tracked retired;
        let tracked kept;
        if prior.budget.is_some() {
            let expected = prior.budget.unwrap();
            let key = prior.publication().unwrap().binding.key;
            let tracked mut units = self.take_budget(expected, state);
            units.forward_for(key, before, after, (previous.0 as u64 + 1) as u64);
            if previous.1 == next.1 {
                let tracked detached = units.split_for(key, after, (previous.0 as u64 + 1) as u64,
                    (previous.0 - next.0) as u64);
                retired = Some(detached);
                kept = Some(units);
            } else {
                retired = Some(units);
                kept = None;
            }
        } else {
            retired = None;
            kept = None;
        }
        let tracked right;
        let tracked budget;
        if proposal.is_some() {
            let tracked (candidate, units) = proposal.tracked_unwrap();
            right = Some(candidate);
            budget = Some(units);
        } else {
            right = None;
            budget = kept;
        }
        self.change(state, encoding, registry, previous.1, next, right, before, after);
        if budget.is_some() {
            let tracked units = budget.tracked_unwrap();
            self.put_budget(units, state, units);
        }
        retired
    }


    proof fn change(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: usize, next: (u32, usize), tracked proposed: Option<RootPublication>,
        before: ThreadView, after: ThreadView,
    )
        requires
            old(state).instance_id() == self.id(),
            old(state).value().matches(encoding, registry, previous),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::new_record(encoding, previous, next, registry, proposed, after),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().budget == old(state).value().budget,
            final(state).value().seen(after),
            proposed.is_some() ==> {
                &&& final(state).value().publication() == Some(proposed.unwrap().value())
                &&& final(state).value().root == Some(candidate_key(proposed.unwrap()))
            },
            proposed.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
    {
        if proposed.is_some() {
            let tracked mut publication = proposed.tracked_unwrap();
            let key = candidate_key(publication);
            let old = state.value();
            if old.used.dom().contains(key) {
                let tracked earlier = self.used_right(key, old.used[key], state);
                publication.unique(earlier);
                assert(false);
            }
            self.publish(publication, state, publication);
        } else if !encoding.record_id(next.1) {
            self.clear(state);
        } else {
            state.value().forward(before, after);
        }
    }
}

} // verus!
