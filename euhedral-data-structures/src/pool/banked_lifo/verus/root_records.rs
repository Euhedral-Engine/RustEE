// verus: proven
//! Publication rights for records installed as the cohort root.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::encoding::Encoding;
use super::super::word::UNINITIALIZED;
use super::UniqueKeyValueToken;
use super::refs_model::{RecordPublication, RootPublication};

euhedral_weak_memory::objective_tokens!(cohort_roots { Instance, state });

verus! {

broadcast use group_thread_view_axioms;

pub type PublicationKey = (InstanceId, nat);

pub(in crate::pool::banked_lifo) ghost struct CohortCas {
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub roots: Option<(Option<RecordPublication>, Option<RecordPublication>)>,
}

pub ghost struct CohortRecords {
    pub used: Map<PublicationKey, RootPublication>,
    pub root: Option<PublicationKey>,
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

    pub(in crate::pool::banked_lifo) open spec fn publication(self) -> Option<RecordPublication> {
        if self.root.is_some() { Some(self.used[self.root.unwrap()].value()) } else { None }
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
        &self, encoding: Encoding, registry: InstanceId,
    )
        requires encoding.wf(), self.used.dom().is_empty(), self.root.is_none(),
        ensures self.matches_word(encoding, registry, UNINITIALIZED),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn initialize(
        &self, encoding: Encoding, registry: InstanceId, id: usize,
    )
        requires encoding.wf(), self.matches_word(encoding, registry, UNINITIALIZED), !encoding.record_id(id),
        ensures self.matches(encoding, registry, id),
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
        }

        #[invariant]
        pub fn exact_rights(&self) -> bool {
            &&& self.consumed == self.state.used
            &&& forall|key: PublicationKey| #[trigger] self.consumed.dom().contains(key) ==>
                candidate_key(self.consumed[key]) == key
        }

        init! {
            start() {
                let records = CohortRecords { used: Map::empty(), root: None };
                init state = records;
                init consumed = Map::empty();
            }
        }

        transition! {
            publish(publication: RootPublication) {
                let key = candidate_key(publication);
                require(!pre.state.used.dom().contains(key));
                deposit consumed += [key => publication];
                update state = CohortRecords { used: pre.state.used.insert(key, publication), root: Some(key) };
            }
        }

        transition! {
            clear() {
                update state = CohortRecords { root: None, ..pre.state };
            }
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
    pub(in crate::pool::banked_lifo) proof fn change(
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
            final(state).value().seen(after),
            proposed.is_some() ==> final(state).value().publication() == Some(proposed.unwrap().value()),
            proposed.is_none() && encoding.record_id(next.1)
                ==> final(state).value().publication() == old(state).value().publication(),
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
