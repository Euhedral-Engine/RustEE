// verus: proven
//! Physical bitmap inventory and revisions shared across metadata words.

use core::sync::atomic::Ordering;

use crate::pool::banked_lifo::trusted::lemma_len_subset;
use crate::pool::banked_lifo::trusted::slot_actors::{
    EpochGrant, RecordGrant, SlotActorCatalog, TransferCounts, claim_limit, slot_actors,
};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::free_ids::{ceil_words, prefix_mask, prefix_mask_bits};
use crate::pool::banked_lifo::trusted::WordIds;
use crate::pool::banked_lifo::trusted::epoch_anchors::{
    self, EpochAnchor, EpochAnchorNumber, EpochAnchors, accepts_anchor, anchors_match,
};
use crate::pool::banked_lifo::trusted::epoch_charges::epoch_charges;
use crate::pool::banked_lifo::trusted::id_model::{
    IdLease, OccupationId, has_bit, registered_anchor, toggle, toggle_bit,
};

euhedral_weak_memory::objective_tokens!(bitmap_inventory {
    Instance,
    words,
    occupations,
    census,
    current,
    samples,
    proposal_claims
});

use super::proposal_custody::{ProposalCustody, ProposalState};
use super::rejected_records::RejectedHandoff;

mod epoch_operations;
mod history;
mod proposal_operations;

verus! {

broadcast use group_view_history;

/// Location, bits, physical timestamp and number of bit changes.
/// A same-word observation advances only the timestamp.
pub type WordValue = (Option<CellId>, u64, nat, nat);

pub ghost struct InventoryChange {
    pub word: nat,
    pub bit: u32,
    pub available: bool,
    pub record_sponsor: Option<(InstanceId, nat)>,
    pub prior: u64,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub returned: ThreadView,
}

impl InventoryChange {
    pub open spec fn index(self) -> nat {
        (64 * self.word + self.bit) as nat
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired(self, lease: IdLease, invoked: ThreadView, finished: ThreadView) -> bool {
        &&& self.entered.contains(invoked)
        &&& self.returned == finished
        &&& lease.released_at <= self.event.load_timestamp
        &&& self.before.hist().contains_timestamp(lease.released_at)
        &&& self.before.hist().thread_view(lease.released_at) == lease.release_view
        &&& has_bit(self.before.hist().value(lease.released_at), self.bit)
        &&& forall|time: nat| self.before.hist().contains_timestamp(time)
            && lease.released_at <= time <= self.event.load_timestamp
            ==> #[trigger] has_bit(self.before.hist().value(time), self.bit)
        &&& {
            let prior = (lease.released_at - 1) as nat;
            lease.released_at > 0 && self.before.hist().contains_timestamp(prior)
                ==> !has_bit(self.before.hist().value(prior), self.bit)
        }
        &&& self.returned.contains(lease.release_view)
    }

    pub open spec fn registered(self, capacity: nat, locations: Seq<CellId>) -> bool {
        &&& self.index() < capacity
        &&& self.word < locations.len()
        &&& self.before.loc() == locations[self.word as int]
    }

    pub open spec fn next_bits(self) -> u64 {
        toggle(self.prior, self.bit, self.available)
    }

    pub open spec fn valid(self) -> bool {
        let order = if self.available { Ordering::Release } else { Ordering::AcqRel };
        &&& self.bit < 64
        &&& has_bit(self.prior, self.bit) != self.available
        &&& self.available ==> self.record_sponsor.is_none()
        &&& self.before.loc() == self.after.loc()
        &&& self.event.success_order == order
        &&& self.event.failure_order == if self.available { None } else { Some(Ordering::Relaxed) }
        &&& self.event.weak == if self.available { None } else { Some(false) }
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& update_success(self.before, self.after, self.entered, self.returned, self.prior,
            self.next_bits(), order, self.event)
    }
}

pub ghost struct InventorySample {
    pub bits: u64,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub returned: ThreadView,
}

impl InventorySample {
    pub open spec fn valid(self) -> bool {
        &&& self.before.loc() == self.after.loc()
        &&& self.event.success_order == Ordering::Relaxed
        &&& self.event.failure_order.is_none() && self.event.weak.is_none()
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& update_success(self.before, self.after, self.entered, self.returned, self.bits, self.bits,
            Ordering::Relaxed, self.event)
    }
}

pub ghost struct InventorySnapshot {
    pub revision: nat,
    pub births: Map<nat, InventoryChange>,
    pub occupied: Set<nat>,
    pub occupations: Map<nat, nat>,
    pub claims: Map<nat, InventoryChange>,
    pub changed_birth: Option<nat>,
    pub change: Option<InventoryChange>,
}

impl InventorySnapshot {
    pub open spec fn initial() -> Self {
        Self {
            revision: 0, births: Map::empty(), occupied: Set::empty(), occupations: Map::empty(), claims: Map::empty(),
            changed_birth: None, change: None,
        }
    }

    pub open spec fn valid(self) -> bool {
        &&& self.occupations.dom() == self.occupied
        &&& self.claims_match()
        &&& self.changed_birth.is_some() == self.change.is_some()
        &&& self.change.is_some() == (self.revision > 0)
        &&& self.change.is_some() ==> {
            let change = self.change.unwrap();
            &&& change.valid()
            &&& self.occupied.contains(change.index()) != change.available
            &&& 0 < self.changed_birth.unwrap() <= self.revision
            &&& if change.available {
                self.changed_birth.unwrap() < self.revision
            } else {
                &&& self.occupations[change.index()] == self.revision && self.changed_birth == Some(self.revision)
                &&& self.claims.get(change.index()) == Some(change)
            }
        }
    }

    pub closed spec fn claims_match(self) -> bool {
        &&& self.claims.dom() == self.occupied
        &&& forall|index: nat| #[trigger] self.claims.dom().contains(index) ==> {
            let claim = self.claims[index];
            &&& claim.valid() && !claim.available && claim.index() == index
        }
    }

    pub closed spec fn registered_claims(self, capacity: nat, locations: Seq<CellId>) -> bool {
        forall|index: nat| #[trigger] self.claims.dom().contains(index)
            ==> self.claims[index].registered(capacity, locations)
    }

    proof fn advance_claims(self, change: InventoryChange)
        requires self.claims_match(), change.valid(),
        ensures self.updated(change).claims_match(),
    {
        let after = self.updated(change);
        assert(after.claims.dom() =~= after.occupied);
        assert forall|index: nat| #[trigger] after.claims.dom().contains(index) implies {
            let claim = after.claims[index];
            &&& claim.valid() && !claim.available && claim.index() == index
        } by {
            if index != change.index() {
                assert(self.claims.dom().contains(index));
                assert(after.claims[index] == self.claims[index]);
            }
        }
    }

    proof fn advance_directory(self, change: InventoryChange, capacity: nat, locations: Seq<CellId>)
        requires self.registered_claims(capacity, locations), change.registered(capacity, locations),
        ensures self.updated(change).registered_claims(capacity, locations),
    {
        let after = self.updated(change);
        assert forall|index: nat| #[trigger] after.claims.dom().contains(index)
            implies after.claims[index].registered(capacity, locations) by {
            if index != change.index() {
                assert(self.claims.dom().contains(index));
                assert(after.claims[index] == self.claims[index]);
            }
        }
    }

    pub open spec fn updated(self, change: InventoryChange) -> Self {
        Self {
            revision: self.revision + 1,
            births: if change.available { self.births } else { self.births.insert(self.revision + 1, change) },
            occupied: if change.available {
                self.occupied.remove(change.index())
            } else {
                self.occupied.insert(change.index())
            },
            occupations: if change.available {
                self.occupations.remove(change.index())
            } else {
                self.occupations.insert(change.index(), self.revision + 1)
            },
            claims: if change.available { self.claims.remove(change.index()) } else { self.claims.insert(change.index(), change) },
            changed_birth: Some(if change.available { self.occupations[change.index()] } else { self.revision + 1 }),
            change: Some(change),
        }
    }
}

pub open spec fn initial_words(capacity: nat) -> Map<nat, WordValue> {
    Map::new(Set::<nat>::range(0, ceil_words(capacity)), |word: nat| (None, prefix_mask(capacity, word), 0nat, 0nat))
}

pub open spec fn occupied_in_word(
    occupied: Set<nat>, capacity: nat, word: nat, bits: u64,
) -> bool {
    forall|bit: u32| bit < 64 && 64 * word + bit < capacity ==>
        #[trigger] occupied.contains((64 * word + bit) as nat) == !has_bit(bits, bit)
}

proof fn preserve_inventory_bits(
    before: InventorySnapshot, after: InventorySnapshot,
    prior: Map<nat, WordValue>, words: Map<nat, WordValue>, capacity: nat, change: InventoryChange,
)
    requires
        change.valid(), change.index() < capacity, after == before.updated(change),
        prior.dom().contains(change.word), prior[change.word].1 == change.prior,
        words.dom() == prior.dom(),
        words[change.word].1 == change.next_bits(),
        forall|word: nat| #[trigger] words.dom().contains(word) && word != change.word ==> words[word] == prior[word],
        forall|word: nat| #[trigger] prior.dom().contains(word) ==>
            occupied_in_word(before.occupied, capacity, word, prior[word].1),
    ensures forall|word: nat| #[trigger] words.dom().contains(word) ==>
        occupied_in_word(after.occupied, capacity, word, words[word].1),
{
    toggle_bit(change.prior, change.bit, change.available);
    assert forall|word: nat| #[trigger] words.dom().contains(word) implies
        occupied_in_word(after.occupied, capacity, word, words[word].1) by {
        assert(prior.dom().contains(word));
        assert forall|bit: u32| bit < 64 && 64 * word + bit < capacity implies
            #[trigger] after.occupied.contains((64 * word + bit) as nat)
                == !has_bit(words[word].1, bit) by {
            let index = (64 * word + bit) as nat;
            if index == change.index() {
                assert(word == change.word && bit == change.bit) by (nonlinear_arith)
                    requires index == change.index(), index == (64 * word + bit) as nat,
                        bit < 64, change.bit < 64;
            } else if word == change.word {
                assert(bit != change.bit);
            }
        }
    }
}

} // verus!

tokenized_state_machine! {
    bitmap_inventory {
        fields {
            #[sharding(constant)]
            pub capacity: nat,
            #[sharding(map)]
            pub words: Map<nat, WordValue>,
            #[sharding(map)]
            pub occupations: Map<nat, nat>,
            #[sharding(map)]
            pub census: Map<nat, nat>,
            #[sharding(variable)]
            pub current: InventorySnapshot,
            #[sharding(persistent_map)]
            pub samples: Map<nat, InventorySnapshot>,
            #[sharding(map)]
            pub proposal_claims: Map<nat, (nat, InstanceId, nat)>,
        }

        #[invariant]
        pub fn word_range(&self) -> bool {
            self.words.dom() == Set::<nat>::range(0, ceil_words(self.capacity))
        }

        #[invariant]
        pub fn occupied_matches(&self) -> bool {
            forall|word: nat| #[trigger] self.words.dom().contains(word) ==>
                occupied_in_word(self.current.occupied, self.capacity, word, self.words[word].1)
        }

        #[invariant]
        pub fn word_progress(&self) -> bool {
            forall|i: nat| #[trigger] self.words.dom().contains(i) ==> self.words[i].3 <= self.current.revision
        }

        #[invariant]
        pub fn current_valid(&self) -> bool {
            self.current.valid() && self.current.counted()
        }

        #[invariant]
        pub fn occupations_match(&self) -> bool {
            &&& self.occupations == self.current.occupations
            &&& self.census == self.occupations
            &&& forall|id: nat| #[trigger] self.occupations.dom().contains(id)
                ==> 0 < self.occupations[id] <= self.current.revision
        }

        #[invariant]
        pub fn occupied_range(&self) -> bool {
            forall|id: nat| #[trigger] self.current.occupied.contains(id) ==> id < self.capacity
        }

        #[invariant]
        pub fn no_future_samples(&self) -> bool {
            forall|revision: nat| #[trigger] self.samples.dom().contains(revision) ==> {
                &&& revision <= self.current.revision
                &&& self.samples[revision].revision == revision
                &&& self.samples[revision].valid() && self.samples[revision].counted()
                &&& self.current.includes(self.samples[revision])
                &&& revision == self.current.revision ==> self.samples[revision] == self.current
            }
        }

        #[invariant]
        pub fn live_occupation_history(&self) -> bool {
            forall|revision: nat| #[trigger] self.samples.dom().contains(revision) ==>
                self.current.carries_older_occupations(self.samples[revision])
        }

        #[invariant]
        pub fn sponsored_claims_match(&self) -> bool {
            forall|birth: nat| #[trigger] self.proposal_claims.dom().contains(birth) ==> {
                let (index, catalog, actor) = self.proposal_claims[birth];
                &&& self.samples.dom().contains(birth)
                &&& self.samples[birth].change.is_some()
                &&& !self.samples[birth].change.unwrap().available
                &&& self.samples[birth].change.unwrap().index() == index
                &&& self.samples[birth].change.unwrap().record_sponsor == Some((catalog, actor))
            }
        }

        init! {
            initialize(capacity: nat) {
                init capacity = capacity;
                init words = initial_words(capacity);
                init occupations = Map::empty();
                init census = Map::empty();
                init current = InventorySnapshot::initial();
                init samples = Map::empty().insert(0, InventorySnapshot::initial());
                init proposal_claims = Map::empty();
            }
        }

        transition! {
            bind(word: nat, bits: u64, location: CellId, first: nat) {
                remove words -= [word => (None, bits, 0nat, 0nat)];
                add words += [word => (Some(location), bits, first, 0nat)];
            }
        }

        transition! {
            reserve(change: InventoryChange, count: nat) {
                require(change.valid() && !change.available && change.index() < pre.capacity);
                remove words -= [change.word => (Some(change.before.loc()), change.prior, change.event.load_timestamp, count)];
                add words += [change.word => (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, count + 1)];
                assert(!pre.current.occupied.contains(change.index())) by {
                    prefix_mask_bits(pre.capacity, change.word, change.bit);
                    assert(occupied_in_word(pre.current.occupied, pre.capacity, change.word, change.prior));
                };
                add occupations += [change.index() => pre.current.revision + 1];
                add census += [change.index() => pre.current.revision + 1];
                let claims = if change.record_sponsor.is_some() {
                    let (catalog, actor) = change.record_sponsor.unwrap();
                    Map::empty().insert(pre.current.revision + 1, (change.index(), catalog, actor))
                } else { Map::empty() };
                add proposal_claims += (claims);
                update current = pre.current.updated(change);
                add samples (union)= [pre.current.revision + 1 => pre.current.updated(change)];
            }
        }

        transition! {
            retire(change: InventoryChange, birth: nat, count: nat) {
                require(change.valid() && change.available && change.index() < pre.capacity);
                remove occupations -= [change.index() => birth];
                remove census -= [change.index() => birth];
                remove words -= [change.word => (Some(change.before.loc()), change.prior, change.event.load_timestamp, count)];
                add words += [change.word => (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, count + 1)];
                update current = pre.current.updated(change);
                add samples (union)= [pre.current.revision + 1 => pre.current.updated(change)];
            }
        }

        transition! {
            observe(word: nat, sample: InventorySample, count: nat) {
                require(sample.valid());
                remove words -= [word => (Some(sample.before.loc()), sample.bits, sample.event.load_timestamp, count)];
                add words += [word => (Some(sample.after.loc()), sample.bits, sample.event.load_timestamp + 1, count)];
                add samples (union)= [pre.current.revision => pre.current];
            }
        }

        transition! {
            sample_current() {
                assert(pre.current.valid());
                add samples (union)= [pre.current.revision => pre.current];
            }
        }

        property! {
            word_agrees(word: nat, bits: WordValue) {
                have words >= [word => bits];
                assert(occupied_in_word(pre.current.occupied, pre.capacity, word, bits.1));
                assert(bits.3 <= pre.current.revision && pre.current.counted());
                assert(pre.current.valid());
            }
        }

        property! {
            occupation_at(id: nat, birth: nat) {
                have occupations >= [id => birth];
                assert(pre.current.occupations.get(id) == Some(birth));
            }
        }

        property! {
            census_at(id: nat, birth: nat) {
                have census >= [id => birth];
                assert(pre.current.occupations.get(id) == Some(birth));
            }
        }

        property! {
            earlier_sample(revision: nat, previous: InventorySnapshot) {
                have samples >= [revision => previous];
                assert(revision <= pre.current.revision);
                assert(previous.revision == revision);
                assert(revision == pre.current.revision ==> previous == pre.current);
                assert(pre.current.carries_older_occupations(previous));
                assert(pre.current.includes(previous));
                assert(previous.counted());
            }
        }

        property! {
            counted_interval(low: nat, first: InventorySnapshot, high: nat, last: InventorySnapshot) {
                have samples >= [low => first];
                have samples >= [high => last];
                require(low <= high);
                assert(first.counted() && first.revision == low);
                assert(last.counted() && last.revision == high);
                assert(last.includes(first)) by {
                    assert(pre.current.includes(first) && pre.current.includes(last));
                    assert forall|id: nat| id <= first.revision implies
                        #[trigger] last.births.get(id) == first.births.get(id) by {
                        assert(pre.current.births.get(id) == first.births.get(id));
                    }
                };
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, capacity: nat) {
            range_set_properties(0nat, ceil_words(capacity));
            assert forall|word: nat| #[trigger] post.words.dom().contains(word) implies
                occupied_in_word(post.current.occupied, capacity, word, post.words[word].1) by {
                assert forall|bit: u32| bit < 64 && 64 * word + bit < capacity implies
                    #[trigger] post.current.occupied.contains((64 * word + bit) as nat)
                        == !has_bit(post.words[word].1, bit) by {
                    prefix_mask_bits(capacity, word, bit);
                }
            }
        }

        #[inductive(bind)]
        fn bind_inductive(pre: Self, post: Self, word: nat, bits: u64, location: CellId, first: nat) {
            assert(post.words.dom() =~= pre.words.dom());
        }

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self, change: InventoryChange, count: nat) {
            pre.current.advance_claims(change);
            pre.current.count_change(change);
            assert forall|revision: nat| #[trigger] post.samples.dom().contains(revision)
                implies post.current.includes(post.samples[revision]) by {
                if revision != post.current.revision {
                    assert(pre.samples.dom().contains(revision));
                    pre.current.preserve_claims(pre.samples[revision], change);
                }
            }
            assert forall|revision: nat| #[trigger] post.samples.dom().contains(revision) implies
                post.current.carries_older_occupations(post.samples[revision]) by {
                if revision != post.current.revision {
                    assert(pre.samples.dom().contains(revision));
                    pre.current.advance_occupation_history(change, pre.samples[revision]);
                }
            }
            assert(post.words.dom() =~= pre.words.dom());
            assert(post.current.occupations.dom() =~= post.current.occupied);
            preserve_inventory_bits(pre.current, post.current, pre.words, post.words, pre.capacity, change);
        }

        #[inductive(retire)]
        fn retire_inductive(pre: Self, post: Self, change: InventoryChange, birth: nat, count: nat) {
            pre.current.advance_claims(change);
            pre.current.count_change(change);
            assert forall|revision: nat| #[trigger] post.samples.dom().contains(revision)
                implies post.current.includes(post.samples[revision]) by {
                if revision != post.current.revision {
                    assert(pre.samples.dom().contains(revision));
                    pre.current.preserve_claims(pre.samples[revision], change);
                }
            }
            assert forall|revision: nat| #[trigger] post.samples.dom().contains(revision) implies
                post.current.carries_older_occupations(post.samples[revision]) by {
                if revision != post.current.revision {
                    assert(pre.samples.dom().contains(revision));
                    pre.current.advance_occupation_history(change, pre.samples[revision]);
                }
            }
            assert(post.words.dom() =~= pre.words.dom());
            assert(post.current.occupations.dom() =~= post.current.occupied);
            assert(0 < birth <= pre.current.revision);
            preserve_inventory_bits(pre.current, post.current, pre.words, post.words, pre.capacity, change);
        }

        #[inductive(sample_current)]
        fn sample_current_inductive(pre: Self, post: Self) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, word: nat, sample: InventorySample, count: nat) {
            assert(post.words.dom() =~= pre.words.dom());
        }
    }
}

verus! {

type AnchorBudget = (InstanceId, int, InstanceId);
type ProposalRegistry = (InstanceId, InstanceId, InstanceId);
type InventoryKey = (InstanceId, nat, Seq<CellId>, Option<AnchorBudget>, Option<ProposalRegistry>, InstanceId);
type InventoryState = (
    bitmap_inventory::current,
    ((Option<EpochAnchors>, Option<ProposalState>), (Map<nat, RejectedHandoff>, (Option<RecordGrant>, Option<EpochGrant>))),
);

/// The reverse direction matters at a missed scan. No occupied generation
/// may disappear between settlement of a proposal and its final release.
pub closed spec fn covered(
    book: ProposalState, handed: Map<nat, RejectedHandoff>, current: InventorySnapshot,
) -> bool {
    let pending = ProposalCustody::active(book);
    let installed = ProposalCustody::installed(book);
    let registry = ProposalCustody::registry(book);
    forall|id: nat| #[trigger] current.occupations.dom().contains(id) ==> {
        let live = OccupationId { inventory: registry.0, index: id, birth: current.occupations[id] };
        ||| installed.dom().contains(id) && installed[id].occupation == live
        ||| handed.dom().contains(id) && handed[id].instance_id() == registry.2
            && handed[id].value().binding.occupation == live
        ||| exists|actor: nat| #[trigger] pending.dom().contains(actor) && pending[actor].0 == live
    }
}

struct InventoryPred;

impl InvariantPredicate<InventoryKey, InventoryState> for InventoryPred {
    open spec fn inv(key: InventoryKey, state: InventoryState) -> bool {
        let current = state.0;
        let (anchors, proposals) = state.1.0;
        &&& current.instance_id() == key.0
        &&& current.value().registered_claims(key.1, key.2)
        &&& current.value().issued_by(key.4, key.1, key.2)
        &&& current.value().change.is_some() ==>
            current.value().change.unwrap().registered(key.1, key.2)
        &&& proposals.is_some() == key.4.is_some()
        &&& proposals.is_some() ==> {
            let ledger = proposals.unwrap();
            let registration = key.4.unwrap();
            &&& if state.1.1.1.0.is_some() {
                &&& state.1.1.1.0.unwrap().instance_id() == registration.0
                &&& state.1.1.1.0.unwrap().count() == current.value().births.len()
            } else { current.value().births.len() == 0 }
            &&& ProposalCustody::wf(ledger)
            &&& ProposalCustody::registry(ledger) == (key.0, registration.0, registration.1)
            &&& ProposalCustody::id(ledger) == registration.2
            &&& ProposalCustody::installed_live(ledger, current.value())
            &&& covered(ledger, state.1.1.0, current.value())
        }
        &&& anchors.is_some() == key.3.is_some()
        &&& anchors.is_some() ==> {
            let ledger = anchors.unwrap();
            let budget = key.3.unwrap();
            &&& if state.1.1.1.1.is_some() {
                &&& state.1.1.1.1.unwrap().instance_id() == key.5
                &&& state.1.1.1.1.unwrap().count() == current.value().births.len()
            } else { current.value().births.len() == 0 }
            &&& ledger.0.inventory() == key.0
            &&& ledger.0.budget() == budget.0 && ledger.0.limit() == budget.1
            &&& ledger.0.id() == budget.2 && ledger.1.instance_id() == budget.2
            &&& anchors_match(ledger.1.value(), current.value())
        }
    }
}

pub ghost struct Revision {
    pub inventory: InstanceId,
    pub snapshot: InventorySnapshot,
}

impl OccupationId {
    /// The bitmap set the slot available again for this exact occupation.
    pub open spec fn returned_by(self, receipt: bitmap_inventory::samples) -> bool {
        let sample = receipt.value();
        &&& receipt.instance_id() == self.inventory && receipt.key() == sample.revision
        &&& sample.valid() && sample.changed_birth == Some(self.birth)
        &&& sample.change.is_some() && sample.change.unwrap().available
        &&& sample.change.unwrap().index() == self.index
    }
}

impl Revision {
    pub open spec fn of(token: bitmap_inventory::samples) -> Self {
        Self { inventory: token.instance_id(), snapshot: token.value() }
    }

    pub open spec fn has_occupation(self, occupation: OccupationId) -> bool {
        self.inventory == occupation.inventory
            && self.snapshot.occupations.get(occupation.index) == Some(occupation.birth)
    }

    pub proof fn occupation_claim(
        tracked sample: &bitmap_inventory::samples, occupation: OccupationId, capacity: nat, locations: Seq<CellId>,
    ) -> (claim: InventoryChange)
        requires
            Self::of(*sample).has_occupation(occupation),
            sample.value().valid(), sample.value().registered_claims(capacity, locations),
        ensures
            sample.value().claims.get(occupation.index) == Some(claim), claim.index() == occupation.index,
            claim.valid() && !claim.available && claim.registered(capacity, locations),
    {
        let snapshot = sample.value();
        assert(snapshot.occupied.contains(occupation.index));
        assert(snapshot.claims.dom().contains(occupation.index));
        snapshot.claims[occupation.index]
    }
}

pub ghost struct ChargeSample {
    revision: Revision,
    word: InventorySample,
    budget: InstanceId,
    requester: int,
    limit: int,
    assignments: Map<nat, nat>,
}

impl ChargeSample {
    pub closed spec fn assignments(self) -> Map<nat, nat> { self.assignments }

    pub closed spec fn word(self) -> InventorySample { self.word }

    pub closed spec fn describes(
        self, revision: Revision, word: InventorySample, charge: epoch_charges::slots, limit: int,
    ) -> bool {
        &&& self.revision == revision && self.word == word && self.budget == charge.instance_id()
        &&& self.requester == charge.element() && self.limit == limit
        &&& self.assignments.dom() == revision.snapshot.occupied && self.assignments.is_injective()
        &&& self.assignments.values().subset_of(Set::<nat>::range(0, limit as nat))
        &&& !self.assignments.values().contains(charge.element() as nat)
    }

    pub proof fn account(self, revision: Revision, word: InventorySample, charge: epoch_charges::slots, limit: int)
        requires self.describes(revision, word, charge, limit),
        ensures
            self.word() == word,
            self.assignments().dom() == revision.snapshot.occupied && self.assignments().is_injective(),
            self.assignments().values().subset_of(Set::<nat>::range(0, limit as nat)),
            !self.assignments().values().contains(charge.element() as nat),
    {}
}

pub tracked struct WordObservation {
    pub tracked word_sample: WordIds::samples,
    pub tracked snapshot: bitmap_inventory::samples,
    pub ghost charges: Option<ChargeSample>,
    pub ghost entered: ThreadView,
    pub ghost returned: ThreadView,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
}

impl WordObservation {
    pub open spec fn observed(self) -> Revision { Revision::of(self.snapshot) }

    pub open spec fn bits(self) -> u64 { self.word_sample.element().1 }

    pub open spec fn physical(self) -> InventorySample {
        InventorySample {
            bits: self.bits(), before: self.before, after: self.after, event: self.event,
            entered: self.entered, returned: self.returned,
        }
    }

    pub open spec fn witnessed(
        self, inventory: InstanceId, capacity: nat, locations: Seq<CellId>, word: nat, loc: CellId, word_id: InstanceId,
    ) -> bool {
        &&& self.snapshot.instance_id() == inventory
        &&& self.snapshot.key() == self.snapshot.value().revision && self.snapshot.value().valid()
        &&& self.snapshot.value().change.is_some() ==>
            self.snapshot.value().change.unwrap().registered(capacity, locations)
        &&& self.word_sample.instance_id() == word_id
        &&& self.word_sample.element().0 == self.event.load_timestamp + 1
        &&& self.before.loc() == loc && self.after.loc() == loc
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& self.event.success_order == Ordering::Relaxed
        &&& self.event.failure_order.is_none() && self.event.weak.is_none()
        &&& update_success(self.before, self.after, self.entered, self.returned, self.bits(),
            self.bits(), Ordering::Relaxed, self.event)
        &&& occupied_in_word(self.observed().snapshot.occupied, capacity, word, self.bits())
    }
}

pub ghost struct SweepResult {
    pub first: Revision,
    pub later: Option<Revision>,
}

impl SweepResult {
    pub open spec fn occupied(first: Revision) -> Self {
        Self { first, later: None }
    }

    pub open spec fn progress(first: Revision, later: Revision) -> Self {
        Self { first, later: Some(later) }
    }

    pub open spec fn witnessed(self, inventory: InstanceId, bound: nat) -> bool {
        &&& self.first.inventory == inventory && self.first.snapshot.valid()
        &&& match self.later {
            None => {
                forall|id: nat| id < bound ==> #[trigger] self.first.snapshot.occupied.contains(id)
            },
            Some(later) => {
                &&& later.inventory == inventory && later.snapshot.valid()
                &&& self.first.snapshot.revision < later.snapshot.revision
                &&& later.snapshot.change.is_some() && later.snapshot.change.unwrap().valid()
            },
        }
    }
}

pub tracked struct Inventory {
    tracked machine: bitmap_inventory::Instance,
    tracked invariant: ObjectiveInvariant<InventoryKey, InventoryState, InventoryPred>,
    tracked genesis: bitmap_inventory::samples,
}

impl Inventory {
    pub closed spec fn id(&self) -> InstanceId { self.machine.id() }

    pub closed spec fn capacity(&self) -> nat { self.machine.capacity() }

    pub closed spec fn namespace(&self) -> int { self.invariant.namespace() }

    pub closed spec fn locations(&self) -> Seq<CellId> { self.invariant.constant().2 }

    pub closed spec fn initial(&self) -> bitmap_inventory::samples { self.genesis }

    pub closed spec fn anchor_budget(&self) -> Option<AnchorBudget> {
        self.invariant.constant().3
    }

    pub closed spec fn proposal_registry(&self) -> Option<ProposalRegistry> { self.invariant.constant().4 }

    pub closed spec fn claim_catalog(&self) -> InstanceId { self.invariant.constant().5 }

    pub open spec fn accepts_charge(&self, charge: Option<epoch_charges::slots>) -> bool {
        &&& charge.is_some() == self.anchor_budget().is_some()
        &&& charge.is_some() ==> {
            let budget = self.anchor_budget().unwrap();
            accepts_anchor(charge.unwrap(), budget.0, budget.1)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_anchor(&self, bit: IdLease) -> bool {
        &&& bit.occupation_id().inventory == self.id()
        &&& registered_anchor(bit.occupation_id(), bit.anchor_id(), self.anchor_budget())
    }


    pub(in crate::pool::banked_lifo) open spec fn owns_number(&self, bit: IdLease, number: Option<EpochAnchorNumber>) -> bool {
        &&& self.owns_anchor(bit)
        &&& number.is_some() == bit.anchor.is_some()
        &&& number.is_some() ==> {
            let marker = number.unwrap();
            let anchor = bit.anchor.unwrap();
            marker.instance_id() == anchor.instance_id() && marker.key() == anchor.key()
        }
    }

    pub closed spec fn valid(&self) -> bool {
        &&& self.invariant.constant() == (self.id(), self.capacity(), self.locations(), self.anchor_budget(), self.proposal_registry(), self.claim_catalog())
        &&& self.proposal_registry().is_some() ==> self.proposal_registry().unwrap().0 == self.claim_catalog()
        &&& self.anchor_budget().is_some() != self.proposal_registry().is_some()
        &&& self.genesis.instance_id() == self.id()
        &&& self.genesis.key() == 0 && self.genesis.value() == InventorySnapshot::initial()
    }

    pub proof fn initial_witness(&self)
        requires self.valid(),
        ensures
            Revision::of(self.initial()) == (Revision { inventory: self.id(), snapshot: InventorySnapshot::initial() }),
            self.initial().value().valid(), self.initial().value().registered_claims(self.capacity(), self.locations()),
    {
    }

    pub proof fn begin(capacity: nat) -> (tracked result: (
        bitmap_inventory::Instance, bitmap_inventory::current,
        bitmap_inventory::samples, Map<nat, bitmap_inventory::words>,
    ))
        ensures
            result.0.capacity() == capacity,
            result.1.instance_id() == result.0.id(),
            result.1.value() == InventorySnapshot::initial(),
            result.2.instance_id() == result.0.id(),
            result.2.key() == 0 && result.2.value() == InventorySnapshot::initial(),
            result.3.dom() == Set::<nat>::range(0, ceil_words(capacity)),
            forall|word: nat| #[trigger] result.3.dom().contains(word) ==> {
                let token = result.3[word];
                &&& token.instance_id() == result.0.id()
                &&& token.key() == word
                &&& token.value() == (None, prefix_mask(capacity, word), 0nat, 0nat)
            },
    {
        let tracked (Tracked(machine), Tracked(words), _, _, Tracked(current), Tracked(samples), _) =
            bitmap_inventory::Instance::initialize(capacity);
        let tracked mut samples = samples;
        (machine, current, samples.remove(0), words.into_map())
    }

    pub proof fn new(
        tracked machine: bitmap_inventory::Instance, tracked current: bitmap_inventory::current,
        tracked genesis: bitmap_inventory::samples, locations: Seq<CellId>, namespace: int,
        anchor_budget: Option<(InstanceId, int, InstanceId)>, sponsors: Option<(InstanceId, InstanceId)>,
    ) -> (tracked inventory: Self)
        requires
            current.instance_id() == machine.id(), current.value() == InventorySnapshot::initial(),
            genesis.instance_id() == machine.id(), genesis.key() == 0,
            genesis.value() == InventorySnapshot::initial(),
            anchor_budget.is_some() ==> anchor_budget.unwrap().1 >= 0,
            anchor_budget.is_some() != sponsors.is_some(),
        ensures
            inventory.valid(), inventory.id() == machine.id(), inventory.capacity() == machine.capacity(),
            inventory.namespace() == namespace, inventory.locations() == locations,
            inventory.anchor_budget().is_some() == anchor_budget.is_some(),
            inventory.proposal_registry().is_some() == sponsors.is_some(),
            inventory.claim_catalog() == if sponsors.is_some() { sponsors.unwrap().0 } else { anchor_budget.unwrap().2 },
            sponsors.is_some() ==> {
                let registration = inventory.proposal_registry().unwrap();
                (registration.0, registration.1) == sponsors.unwrap()
            },
            anchor_budget.is_some() ==> {
                let registered = inventory.anchor_budget().unwrap();
                (registered.0, registered.1) == (anchor_budget.unwrap().0, anchor_budget.unwrap().1)
            },
    {
        let tracked anchors = if anchor_budget.is_some() {
            let (budget, limit, _) = anchor_budget.unwrap();
            let tracked (Tracked(model), Tracked(anchors), _, _) = epoch_anchors::epoch_anchors::Instance::new(
                machine.id(), budget, limit, Map::tracked_empty());
            assert(current.value().occupations =~= anchors.value().map_values(|anchor: EpochAnchor| anchor.birth));
            assert(anchors_match(anchors.value(), current.value()));
            Some((model, anchors))
        } else { None };
        let catalog = if sponsors.is_some() { sponsors.unwrap().0 } else { anchor_budget.unwrap().2 };
        let anchor_budget = if anchors.is_some() {
            let model = anchors.unwrap().0;
            Some((model.budget(), model.limit(), model.id()))
        } else { None };
        let tracked proposals = if sponsors.is_some() {
            let (catalog, backing) = sponsors.unwrap();
            Some(ProposalCustody::new(machine.id(), catalog, backing))
        } else { None };
        let sponsor_registry = if proposals.is_some() {
            let (catalog, backing) = sponsors.unwrap();
            Some((catalog, backing, ProposalCustody::id(proposals.unwrap())))
        } else { None };
        let tracked invariant = ObjectiveInvariant::new(
            (machine.id(), machine.capacity(), locations, anchor_budget, sponsor_registry, catalog),
            (current, ((anchors, proposals), (Map::tracked_empty(), (None, None)))), namespace);
        Self { machine, invariant, genesis }
    }

    /// Each physical claim moves one grant into this inventory, including
    /// claims whose proposals are stalled, rejected, or already retired.
    pub(in crate::pool::banked_lifo) proof fn funded_sample(
        tracked &self, tracked credit: OpenInvariantCredit, tracked sample: &bitmap_inventory::samples,
        tracked catalog: &SlotActorCatalog, tracked prior: &slot_actors::observations,
    ) -> (tracked result: (Ghost<TransferCounts>, slot_actors::observations))
        requires
            self.valid(), sample.instance_id() == self.id(), sample.key() > 0,
            prior.instance_id() == catalog.id(),
            self.claim_catalog() == catalog.id(),
        ensures
            result.1.instance_id() == catalog.id(), result.1.element().0.len() == result.0@.entered,
            prior.element().0.len() <= result.0@.entered,
            prior.element().3 * (catalog.capacity() as nat) <= result.0@.startup <= catalog.capacity() as nat,
            result.0@.bounded(), sample.value().counted(), sample.value().revision == sample.key(),
            sample.value().births.len() <= result.0@.entered * claim_limit(catalog.capacity(), result.0@.entered),
            sample.key() <= 2 * result.0@.entered * claim_limit(catalog.capacity(), result.0@.entered),
        opens_invariants [self.namespace()]
    {
        let tracked receipt;
        let ghost totals;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            self.machine.earlier_sample(sample.key(), sample.value(), &state.0, sample);
            let now = state.0.value();
            assert(sample.value().births.dom().subset_of(now.births.dom())) by {
                assert forall|id: nat| #[trigger] sample.value().births.dom().contains(id) implies
                    now.births.dom().contains(id) by {
                    assert(now.births.get(id) == sample.value().births.get(id));
                }
            }
            lemma_len_subset(sample.value().births.dom(), now.births.dom());
            assert(now.births.len() > 0);
            receipt = if self.anchor_budget().is_some() {
                catalog.funded_epochs(state.1.1.1.1.tracked_borrow(), prior)
            } else {
                catalog.funded(state.1.1.1.0.tracked_borrow(), prior)
            };
            totals = receipt.totals(*catalog);
            assert(sample.value().births.len() <= totals.entered * claim_limit(catalog.capacity(), totals.entered));
        });
        assert(2 * (totals.entered * claim_limit(catalog.capacity(), totals.entered))
            == 2 * totals.entered * claim_limit(catalog.capacity(), totals.entered)) by (nonlinear_arith);
        (Ghost(totals), receipt)
    }

    pub(in crate::pool::banked_lifo) proof fn checked_interval(
        tracked &self, tracked credit: OpenInvariantCredit, tracked first: &bitmap_inventory::samples,
        tracked last: &bitmap_inventory::samples,
    )
        requires
            self.valid(), first.instance_id() == self.id(), last.instance_id() == self.id(), first.key() <= last.key(),
        ensures
            first.value().counted() && last.value().counted() && last.value().includes(first.value()),
            first.value().revision == first.key(), last.value().revision == last.key(),
            last.key() <= first.key() + first.value().occupied.len() + 2 * last.value().new_claims(first.value()).len(),
            forall|birth: nat| #[trigger] last.value().new_claims(first.value()).contains(birth) ==> {
                let claim = last.value().births[birth];
                &&& first.key() < birth <= last.key() && claim.valid() && !claim.available
                &&& claim.registered(self.capacity(), self.locations())
                &&& claim.record_sponsor.is_some() == self.proposal_registry().is_some()
                &&& claim.record_sponsor.is_some() ==> claim.record_sponsor.unwrap().0 == self.proposal_registry().unwrap().0
            },
        opens_invariants [self.namespace()]
    {
        self.count_changes(first, last);
        last.value().bound_changes(first.value());
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            self.machine.earlier_sample(last.key(), last.value(), &state.0, last);
            let current = state.0.value();
            assert forall|birth: nat| #[trigger] last.value().new_claims(first.value()).contains(birth) implies {
                let claim = last.value().births[birth];
                &&& first.key() < birth <= last.key() && claim.valid() && !claim.available
                &&& claim.registered(self.capacity(), self.locations())
                &&& claim.record_sponsor.is_some() == self.proposal_registry().is_some()
                &&& claim.record_sponsor.is_some() ==> claim.record_sponsor.unwrap().0 == self.proposal_registry().unwrap().0
            } by {
                assert(current.births.get(birth) == last.value().births.get(birth));
                assert(current.births.dom().contains(birth));
            }
        });
    }

    pub proof fn sample_current(
        tracked &self, tracked credit: OpenInvariantCredit,
    ) -> (tracked sample: bitmap_inventory::samples)
        requires self.valid(),
        ensures
            sample.instance_id() == self.id(),
            sample.key() == sample.value().revision,
            sample.value().valid(),
            sample.value().registered_claims(self.capacity(), self.locations()),
        opens_invariants [self.namespace()]
    {
        let tracked sample;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked observed = self.machine.sample_current(&state.0);
            sample = observed;
            assert(sample.value() == state.0.value());
        });
        sample
    }

    /// The failed comparison made no change to this word. Connect
    /// its upper bound to the revision still holding the same shard.
    pub(in crate::pool::banked_lifo) proof fn conflict(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: &bitmap_inventory::words,
    ) -> (tracked sample: bitmap_inventory::samples)
        requires self.valid(), word.instance_id() == self.id(),
        ensures
            sample.instance_id() == self.id(), sample.key() == sample.value().revision, sample.value().counted(),
            word.value().3 <= sample.key(),
        opens_invariants [self.namespace()]
    {
        let tracked sample;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            self.machine.word_agrees(word.key(), word.value(), word, &state.0);
            sample = self.machine.sample_current(&state.0);
        });
        sample
    }

    pub proof fn observe(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        sample: InventorySample, tracked prior: Option<&bitmap_inventory::samples>,
        tracked requester: Option<epoch_charges::slots>,
    ) -> (tracked result: (bitmap_inventory::words, bitmap_inventory::samples,
        Ghost<Option<ChargeSample>>, Option<epoch_charges::slots>))
        requires
            self.valid(), word.instance_id() == self.id(), sample.valid(), self.accepts_charge(requester),
            word.value() == (Some(sample.before.loc()), sample.bits, sample.event.load_timestamp, word.value().3),
            prior.is_some() ==> prior.unwrap().instance_id() == self.id(),
        ensures
            result.0.instance_id() == self.id(), result.0.key() == word.key(),
            result.0.value() == (Some(sample.after.loc()), sample.bits, sample.event.load_timestamp + 1, word.value().3),
            result.1.value().counted(), word.value().3 <= result.1.key(),
            result.1.instance_id() == self.id(), result.1.value().valid(),
            result.1.key() == result.1.value().revision,
            result.3 == requester, result.2@.is_some() == requester.is_some(),
            requester.is_some() ==> result.2@.unwrap().describes(
                Revision::of(result.1), sample, requester.unwrap(), self.anchor_budget().unwrap().1),
            result.1.value().change.is_some() ==>
                result.1.value().change.unwrap().registered(self.capacity(), self.locations()),
            occupied_in_word(result.1.value().occupied, self.capacity(), word.key(), sample.bits),
            prior.is_some() ==> {
                let previous = prior.unwrap();
                &&& previous.key() <= result.1.key()
                &&& previous.key() == result.1.key() ==> previous.value() == result.1.value()
                &&& result.1.value().carries_older_occupations(previous.value())
            },
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            if prior.is_some() {
                let tracked previous = prior.tracked_unwrap();
                self.machine.earlier_sample(previous.key(), previous.value(), &state.0, previous);
            }
            let tracked (Tracked(word), Tracked(observed)) = self.machine.observe(word.key(), sample, word.value().3, word, &state.0);
            let tracked (charges, requester) = if requester.is_some() {
                let tracked mut direct = requester.tracked_unwrap();
                let tracked anchors = state.1.0.0.tracked_borrow();
                let assignments = epoch_anchors::charge_map(anchors, &observed, &mut direct);
                let evidence = ChargeSample {
                    revision: Revision::of(observed), word: sample, budget: direct.instance_id(),
                    requester: direct.element(), limit: self.anchor_budget().unwrap().1, assignments,
                };
                (Ghost(Some(evidence)), Some(direct))
            } else {
                (Ghost(None), None)
            };
            result = (word, observed, charges, requester);
        });
        result
    }
}


} // verus!
