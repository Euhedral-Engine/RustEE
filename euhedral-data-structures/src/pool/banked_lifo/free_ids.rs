// verus: proven
//! Reusable metadata IDs with a bounded prefix search.

#[cfg(verus_keep_ghost)]
use super::cohort_admission::proof::verus::execution::pending_word;
#[cfg(verus_keep_ghost)]
use super::trusted::RawActorRight;
#[cfg(verus_keep_ghost)]
use super::trusted::axiom_u64_trailing_zeros;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::BackingInvariant;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_anchors::EpochAnchorNumber;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease, OccupationId, has_bit, registered_anchor};
#[cfg(verus_keep_ghost)]
use super::trusted::id_start::IdDirectory;
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::{
    InventoryChange, InventorySnapshot, Revision, SweepResult, WordObservation, bitmap_inventory,
    occupied_in_word,
};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::MetadataVacancy;
use super::trusted::{IdStart, Inventory};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::slot_actors::{BitmapFunding, TransferCounts};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use word::CandidateLoan;

#[cfg(verus_keep_ghost)]
mod proof;
mod word;

#[cfg(verus_keep_ghost)]
use proof::verus::progress::WordConflict;

use super::trusted::MetadataKey;
pub(super) use word::FreeWord;
#[cfg(verus_keep_ghost)]
use word::initial_zeroes;

verus! {

broadcast use group_thread_view_axioms;

#[derive(Debug)]
pub(in crate::pool) struct StorageError;

pub(super) struct FreeIds {
    words: Vec<FreeWord>,
    #[allow(dead_code, reason = "proofs bind the word directory to its allocated capacity")]
    capacity: Ghost<usize>,
    #[allow(dead_code, reason = "proofs record the shared bitmap invariant namespace")]
    ns: Ghost<int>,
    #[allow(dead_code, reason = "proofs bind each metadata ID to its reference counter")]
    keys: Ghost<Map<nat, MetadataKey>>,
    #[allow(dead_code, reason = "only proofs open the allocator's startup protocol")]
    startup: Tracked<IdStart::Instance>,
    #[allow(dead_code, reason = "only proofs share bitmap inventory and revision")]
    inventory: Tracked<Inventory>,
}

pub open spec fn ceil_words(capacity: nat) -> nat {
    let extra: nat = if capacity % 64 == 0 { 0 } else { 1 };
    (capacity / 64 + extra) as nat
}

pub open spec fn prefix_mask(capacity: nat, word: nat) -> u64 {
    let remaining = capacity - 64 * word;
    let width = if remaining < 64 { remaining } else { 64 };
    u64::MAX >> ((64 - width) as u64)
}

pub(super) proof fn prefix_mask_bits(capacity: nat, word: nat, bit: u32)
    requires word < ceil_words(capacity), bit < 64,
    ensures has_bit(prefix_mask(capacity, word), bit) == (64 * word + bit < capacity),
{
    assert(word * 64 < capacity) by (nonlinear_arith)
        requires word < ceil_words(capacity), capacity == 64 * (capacity / 64) + capacity % 64;
    let remaining = capacity - 64 * word;
    let width = (if remaining < 64 { remaining } else { 64 }) as u64;
    let mask = prefix_mask(capacity, word);
    assert(mask == u64::MAX >> ((64u64 - width) as u64));
    assert(has_bit(mask, bit) == ((bit as u64) < width)) by (bit_vector)
        requires mask == u64::MAX >> ((64u64 - width) as u64), 0 < width <= 64, bit < 64;
}

impl FreeIds {
    pub(super) closed spec fn capacity(&self) -> usize { self.capacity@ }

    pub(super) closed spec fn namespace(&self) -> int { self.ns@ }

    pub(super) closed spec fn locations(&self) -> Seq<CellId> {
        self.words@.map_values(|word: FreeWord| word.loc())
    }

    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.words@.len() == ceil_words(self.capacity@ as nat)
        &&& self.inventory@.valid()
        &&& self.proposal_registry().is_some() ==> self.proposal_registry().unwrap().0 == self.claim_catalog()
        &&& self.inventory@.capacity() == self.capacity()
        &&& self.inventory@.namespace() != self.namespace()
        &&& self.inventory@.locations() == self.locations()
        &&& valid_words(self.words@, self.capacity@, self.ns@, self.keys@, self.start_id(), self.inventory_id())
        &&& registered_keys(self.keys@, self.start_id(), self.capacity())
    }

    pub(super) closed spec fn inventory_id(&self) -> InstanceId { self.inventory@.id() }

    pub(super) closed spec fn inventory_namespace(&self) -> int { self.inventory@.namespace() }

    pub(super) closed spec fn anchor_budget(&self) -> Option<(InstanceId, int, InstanceId)> {
        self.inventory@.anchor_budget()
    }

    pub(super) closed spec fn accepts_charge(&self, charge: Option<epoch_charges::slots>) -> bool {
        self.inventory@.accepts_charge(charge)
    }

    pub(super) closed spec fn claim_catalog(&self) -> InstanceId { self.inventory@.claim_catalog() }

    pub(super) closed spec fn proposal_registry(&self) -> Option<(InstanceId, InstanceId, InstanceId)> {
        self.inventory@.proposal_registry()
    }

    pub(super) closed spec fn owns_anchor(&self, bit: IdLease) -> bool {
        self.inventory@.owns_anchor(bit)
    }

    pub(super) closed spec fn owns_number(&self, bit: IdLease, number: Option<EpochAnchorNumber>) -> bool {
        self.inventory@.owns_number(bit, number)
    }

    pub(super) proof fn anchor_agrees(&self, bit: IdLease)
        ensures self.owns_anchor(bit) == (bit.occupation_id().inventory == self.inventory_id()
            && registered_anchor(bit.occupation_id(), bit.anchor_id(), self.anchor_budget())),
    {}

    pub(super) proof fn agree_anchor_number(
        &self, inventory: &Inventory, bit: IdLease, number: Option<EpochAnchorNumber>,
    )
        requires inventory.id() == self.inventory_id(), inventory.anchor_budget() == self.anchor_budget(),
        ensures self.owns_number(bit, number) == inventory.owns_number(bit, number),
    {}

    pub(super) proof fn ordinary_inventory(&self)
        requires self.wf(), self.anchor_budget().is_none(),
        ensures self.accepts_charge(None), forall|id: usize, bit: IdLease| #[trigger]
            self.owns(id, bit) ==> self.owns_number(bit, None),
            self.proposal_registry().is_some() ==> self.proposal_registry().unwrap().0 == self.claim_catalog(),
    {}

    pub(super) proof fn project_number(&self, bit: IdLease, number: EpochAnchorNumber)
        requires self.owns_number(bit, Some(number)),
        ensures
            self.anchor_budget().is_some(), bit.anchor.is_some(),
            number.instance_id() == self.anchor_budget().unwrap().2,
            number.instance_id() == bit.anchor.unwrap().instance_id(),
            number.key() == bit.anchor.unwrap().key() == bit.occupation_id().index,
            bit.anchor.unwrap().value() == bit.occupation_id().birth,
    {}

    pub(super) proof fn project_charge(&self, charge: epoch_charges::slots)
        requires self.accepts_charge(Some(charge)),
        ensures
            self.anchor_budget().is_some(), charge.instance_id() == self.anchor_budget().unwrap().0,
            0 <= charge.element() < self.anchor_budget().unwrap().1,
    {}

    pub(super) proof fn charged_inventory(&self, budget: (InstanceId, int), charge: epoch_charges::slots)
        requires
            self.wf(), self.anchor_budget().is_some(),
            (self.anchor_budget().unwrap().0, self.anchor_budget().unwrap().1) == budget,
            charge.instance_id() == budget.0, 0 <= charge.element() < budget.1,
        ensures self.accepts_charge(Some(charge)),
    {}

    pub(super) open spec fn follows_floor(earlier: bitmap_inventory::samples, observed: Revision) -> bool {
        &&& earlier.instance_id() == observed.inventory
        &&& earlier.key() <= observed.snapshot.revision
        &&& earlier.key() == observed.snapshot.revision ==> earlier.value() == observed.snapshot
        &&& observed.snapshot.carries_older_occupations(earlier.value())
    }

    /// A census between an earlier head sample and the beginning of the
    /// bitmap scan preserves both revision and occupation guarantees.
    pub(super) proof fn compose_floors(
        first: bitmap_inventory::samples, middle: bitmap_inventory::samples, last: Revision,
    )
        requires
            first.key() == first.value().revision, middle.key() == middle.value().revision,
            Self::follows_floor(first, Revision::of(middle)), Self::follows_floor(middle, last),
        ensures Self::follows_floor(first, last),
    {
        let latest = last.snapshot;
        assert forall|id: nat| #[trigger] latest.occupations.dom().contains(id)
            && latest.occupations[id] <= first.value().revision implies
            first.value().occupations.get(id) == latest.occupations.get(id) by {
            assert(middle.value().occupations.get(id) == latest.occupations.get(id));
            assert(middle.value().occupations.dom().contains(id));
        }
    }

    /// An occupation that had ended by the floor is absent from every later sweep.
    pub(super) proof fn vacancy_persists(earlier: bitmap_inventory::samples, observed: Revision, occupation: OccupationId)
        requires
            Self::follows_floor(earlier, observed), !Revision::of(earlier).has_occupation(occupation),
            occupation.inventory == earlier.instance_id(),
            earlier.key() == earlier.value().revision, occupation.birth <= earlier.key(),
        ensures !observed.has_occupation(occupation),
    {
        assert(observed.has_occupation(occupation) ==> observed.snapshot.occupations.dom().contains(occupation.index));
    }

    pub(super) proof fn inventory(tracked &self) -> (tracked inventory: &Inventory)
        requires self.wf(),
        ensures
            inventory.valid(), inventory.id() == self.inventory_id(),
            inventory.capacity() == self.capacity(), inventory.locations() == self.locations(),
            inventory.namespace() == self.inventory_namespace(), inventory.anchor_budget() == self.anchor_budget(),
            inventory.proposal_registry() == self.proposal_registry(),
            inventory.claim_catalog() == self.claim_catalog(),
            self.proposal_registry().is_some() ==> inventory.claim_catalog() == self.proposal_registry().unwrap().0,
    {
        self.inventory.borrow()
    }

    pub(super) closed spec fn keys(&self) -> Map<nat, MetadataKey> { self.keys@ }

    pub(super) closed spec fn start_id(&self) -> InstanceId { self.startup@.id() }

    pub(super) closed spec fn directory(&self) -> IdDirectory {
        (self.capacity(), self.words@.map_values(|word: FreeWord| (word.loc(), word.identity())),
            self.keys(), self.inventory_id(), self.anchor_budget())
    }

    pub(super) open spec fn started(&self, ready: IdStart::ready) -> bool {
        &&& ready.instance_id() == self.start_id()
        &&& ready.key() == ()
        &&& ready.value() == self.directory()
        &&& ready.value().0 == self.capacity() && ready.value().2 == self.keys() && ready.value().3 == self.inventory_id()
        &&& ready.value().4 == self.anchor_budget()
    }

    pub(super) proof fn start(tracked &self, tracked permit: IdStart::unstarted) -> (tracked ready: IdStart::ready)
        requires permit.instance_id() == self.start_id(),
        ensures self.started(ready),
    {
        self.startup.borrow().start(self.directory(), permit)
    }

    pub(super) proof fn registered_key(&self, index: usize)
        requires self.wf(), self.keys().dom().contains(index as nat),
        ensures
            index < self.capacity(),
            self.keys()[index as nat].registry == self.start_id(),
            self.keys()[index as nat].index == index,
    {
    }

    pub(super) proof fn registered_word(&self, index: usize, ready: IdStart::ready)
        requires self.wf(), self.started(ready), index < self.capacity(),
        ensures
            self.word_at(index).is_some(),
            index / 64 < ready.value().1.len(),
            self.word_at(index).unwrap() == ready.value().1[(index / 64) as int],
    {
        assert(index / 64 < self.words@.len()) by (nonlinear_arith)
            requires index < self.capacity(), self.words@.len() == ceil_words(self.capacity() as nat);
        assert(self.directory().1[(index / 64) as int] == (self.words@[(index / 64) as int].loc(), self.words@[(index / 64) as int].identity()));
    }

    pub(super) open spec fn returns_zero(
        &self, index: nat, zero: Option<MetadataVacancy>, view: ThreadView,
    ) -> bool {
        &&& zero.is_some() == self.keys().dom().contains(index)
        &&& zero.is_some() ==> zero.unwrap().ready_at(self.keys()[index], view)
    }

    pub(super) open spec fn owns(&self, index: usize, token: IdLease) -> bool {
        &&& self.word_at(index).is_some()
        &&& self.word_at(index).unwrap().1 == token.instance_id()
        &&& token.bit() == (index % 64) as u32
        &&& token.occupation_id().inventory == self.inventory_id()
        &&& token.occupation_id().index == index
        &&& self.owns_anchor(token)
        &&& token.census_matches()
    }

    pub(super) closed spec fn word_at(&self, index: usize) -> Option<(CellId, InstanceId)> {
        let word = (index / 64) as int;
        if index < self.capacity() && 0 <= word < self.words@.len() {
            Some((self.words@[word].loc(), self.words@[word].identity()))
        } else {
            None
        }
    }

    pub(super) open spec fn released(
        &self, index: usize, release: IdRelease, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let cell = self.word_at(index);
        &&& cell.is_some()
        &&& release.occupation.inventory == self.inventory_id() && release.occupation.index == index
        &&& release.witnessed(cell.unwrap().0, cell.unwrap().1, (index % 64) as u32, invoked, returned)
    }

    pub(super) open spec fn released_at_revision(
        &self, index: usize, release: IdRelease, receipt: bitmap_inventory::samples,
        invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let snapshot = receipt.value();
        let change = snapshot.change.unwrap();
        &&& self.released(index, release, invoked, returned)
        &&& receipt.instance_id() == self.inventory_id() && receipt.key() == snapshot.revision
        &&& snapshot.valid() && snapshot.changed_birth == Some(release.occupation.birth)
        &&& snapshot.change.is_some() && change.available && change.index() == index
        &&& change.event == release.event && change.before == release.before && change.after == release.after
        &&& change.entered == invoked && change.returned == returned
    }

    pub(super) closed spec fn missed(
        &self, bound: usize, inspected: nat, checks: Map<nat, WordObservation>,
    ) -> bool {
        &&& checked_words(checks, inspected)
        &&& inspected <= ceil_words(bound as nat)
        &&& forall|index: nat| #[trigger] checks.dom().contains(index) ==> self.masked_zero(bound, index, checks[index])
        &&& forall|a: nat, b: nat| a <= b && #[trigger] checks.dom().contains(a)
            && #[trigger] checks.dom().contains(b) ==> ordered_observations(checks[a], checks[b])
    }

    pub(super) proof fn missed_domain(&self, bound: usize, inspected: nat, checks: Map<nat, WordObservation>)
        requires self.missed(bound, inspected, checks),
        ensures checks.dom() == Set::<nat>::range(0, inspected),
    {
        assert(checks.dom() =~= Set::<nat>::range(0, inspected));
    }

    pub(super) proof fn missed_word(
        &self, bound: usize, inspected: nat, checks: Map<nat, WordObservation>, word: nat,
    )
        requires self.wf(), self.missed(bound, inspected, checks), word < inspected,
        ensures
            checks.dom().contains(word), word < self.directory().1.len(),
            checks[word].witnessed(self.inventory_id(), self.capacity() as nat, self.locations(), word,
                self.directory().1[word as int].0, self.directory().1[word as int].1),
            checks[word].bits() & prefix_mask(bound as nat, word) == 0,
    {
        assert(checks.dom().contains(word));
        assert(self.masked_zero(bound, word, checks[word]));
    }

    spec fn masked_zero(&self, bound: usize, index: nat, sample: WordObservation) -> bool {
        &&& index < self.words@.len()
        &&& sample.witnessed(self.inventory_id(), self.capacity() as nat, self.locations(), index,
            self.words@[index as int].loc(), self.words@[index as int].identity())
        &&& sample.bits() & prefix_mask(bound as nat, index) == 0
    }

    pub(super) closed spec fn initial_revision(&self) -> Revision {
        Revision::of(self.inventory@.initial())
    }

    pub(super) open spec fn registered_change(&self, change: InventoryChange) -> bool {
        &&& change.index() < self.capacity()
        &&& change.word < self.directory().1.len()
        &&& change.before.loc() == self.directory().1[change.word as int].0
    }

    pub(super) open spec fn completed(
        &self, bound: usize, checks: Map<nat, WordObservation>, outcome: SweepResult,
    ) -> bool {
        let length = ceil_words(bound as nat);
        if length == 0 {
            outcome == SweepResult::occupied(self.initial_revision())
        } else {
            let first = checks[0].observed();
            let last = checks[(length - 1) as nat].observed();
            if first.snapshot.revision == last.snapshot.revision {
                outcome == SweepResult::occupied(first)
            } else {
                &&& outcome == SweepResult::progress(first, last)
                &&& last.snapshot.change.is_some()
                &&& self.registered_change(last.snapshot.change.unwrap())
            }
        }
    }

    pub(super) open spec fn scanned_in(
        checks: Map<nat, WordObservation>, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& forall|word: nat| #[trigger] checks.dom().contains(word) ==> {
            let sample = checks[word];
            sample.entered.contains(invoked) && returned.contains(sample.returned)
        }
        &&& forall|earlier: nat, later: nat| earlier < later
            && #[trigger] checks.dom().contains(earlier) && #[trigger] checks.dom().contains(later)
            ==> checks[later].entered.contains(checks[earlier].returned)
    }

    proof fn extend_scan(
        &self, bound: usize, index: nat, earlier: Map<nat, WordObservation>,
        missed: WordObservation, initial: ThreadView, entered: ThreadView, returned: ThreadView,
    )
        requires
            self.missed(bound, index, earlier), index < ceil_words(bound as nat),
            Self::scanned_in(earlier, initial, entered), Self::scanned_in(earlier, initial, returned),
            self.masked_zero(bound, index, missed), missed.entered.contains(entered), missed.returned == returned,
            entered.contains(initial), index > 0 ==> ordered_observations(earlier[(index-1) as nat], missed),
        ensures
            self.missed(bound, index + 1, earlier.insert(index, missed)),
            Self::scanned_in(earlier.insert(index, missed), initial, returned),
    {
        let inspected = earlier.insert(index, missed);
        assert forall|i: nat| #[trigger] inspected.dom().contains(i) <==> i < index + 1 by {
            assert(earlier.dom().contains(i) == (i < index));
        }
        assert forall|i: nat| #[trigger] inspected.dom().contains(i) implies
            inspected[i].entered.contains(initial) && returned.contains(inspected[i].returned) by {
            if i != index {
                assert(earlier.dom().contains(i));
            }
        }
        assert forall|a: nat, b: nat| a < b && #[trigger] inspected.dom().contains(a)
            && #[trigger] inspected.dom().contains(b)
            implies inspected[b].entered.contains(inspected[a].returned) by {
            assert(earlier.dom().contains(a));
            if b == index {
                assert(entered.contains(earlier[a].returned));
            } else {
                assert(earlier.dom().contains(b));
            }
        }
        assert forall|i: nat| #[trigger] inspected.dom().contains(i) implies
            self.masked_zero(bound, i, inspected[i]) by {
            if i != index {
                assert(earlier.dom().contains(i));
            }
        }
        assert forall|a: nat, b: nat| a <= b && #[trigger] inspected.dom().contains(a)
            && #[trigger] inspected.dom().contains(b) implies ordered_observations(inspected[a], inspected[b]) by {
            if b < index {
                assert(earlier.dom().contains(a) && earlier.dom().contains(b));
            } else if a < index {
                let last = (index - 1) as nat;
                assert(earlier.dom().contains(a) && earlier.dom().contains(last));
                assert(ordered_observations(earlier[a], earlier[last]));
                assert(ordered_observations(earlier[last], missed));
            }
        }
    }

    proof fn finish_sweep(&self, bound: usize, checks: Map<nat, WordObservation>) -> (outcome: SweepResult)
        requires self.wf(), bound <= self.capacity(), self.missed(bound, ceil_words(bound as nat), checks),
        ensures self.completed(bound, checks, outcome), outcome.witnessed(self.inventory_id(), bound as nat),
    {
        let length = ceil_words(bound as nat);
        if length == 0 {
            assert(bound == 0) by (nonlinear_arith)
                requires length == 0, length == ceil_words(bound as nat),
                    bound == 64 * (bound as nat / 64) + bound as nat % 64;
            self.inventory@.initial_witness();
            return SweepResult::occupied(Revision::of(self.inventory@.initial()));
        }
        assert(checks.dom().contains(0));
        assert(checks.dom().contains((length - 1) as nat));
        let first = checks[0].observed();
        let last = checks[(length - 1) as nat].observed();
        if first.snapshot.revision != last.snapshot.revision {
            let later = checks[(length - 1) as nat];
            assert(self.masked_zero(bound, (length - 1) as nat, later));
            let change = last.snapshot.change.unwrap();
            assert(change.before.loc() == self.locations()[change.word as int]);
            assert(self.locations()[change.word as int] == self.directory().1[change.word as int].0);
            return SweepResult::progress(first, last);
        }
        assert forall|id: nat| id < bound implies #[trigger] first.snapshot.occupied.contains(id) by {
            let word = id / 64;
            let bit = (id % 64) as u32;
            assert(word < length && bit < 64 && id == 64 * word + bit) by (nonlinear_arith)
                requires id < bound, word == id / 64, bit == id % 64, length == ceil_words(bound as nat);
            assert(checks.dom().contains(word));
            let sample = checks[word];
            assert(ordered_observations(checks[0], sample));
            assert(ordered_observations(sample, checks[(length - 1) as nat]));
            assert(sample.observed().snapshot == first.snapshot);
            prefix_mask_bits(bound as nat, word, bit);
            let mask = prefix_mask(bound as nat, word);
            let bits = sample.bits();
            assert(!has_bit(bits, bit)) by (bit_vector)
                requires bits & mask == 0, has_bit(mask, bit), bit < 64;
            assert(self.masked_zero(bound, word, sample));
            assert(occupied_in_word(sample.observed().snapshot.occupied, self.capacity() as nat, word, bits));
            assert(sample.observed().snapshot.occupied.contains((64 * word + bit) as nat) == !has_bit(bits, bit));
            assert(sample.observed().snapshot.occupied.contains(id));
        }
        SweepResult::occupied(first)
    }

}

pub(super) open spec fn registered_keys(keys: Map<nat, MetadataKey>, registry: InstanceId, capacity: usize) -> bool {
    forall|id: nat| #[trigger] keys.dom().contains(id) ==> id < capacity && keys[id].registry == registry && keys[id].index == id
}

spec fn ordered_observations(first: WordObservation, last: WordObservation) -> bool {
    &&& first.snapshot.key() <= last.snapshot.key()
    &&& first.snapshot.key() == last.snapshot.key() ==> first.snapshot.value() == last.snapshot.value()
}

spec fn checked_words(checks: Map<nat, WordObservation>, inspected: nat) -> bool {
    forall|index: nat| #[trigger] checks.dom().contains(index) <==> index < inspected
}

spec fn word_ids(keys: Map<nat, MetadataKey>, word: nat) -> Map<u32, nat> {
    let bits = Seq::new(64, |i: int| i as u32).to_set();
    Map::new(bits.filter(|bit: u32| keys.dom().contains((64 * word + bit) as nat)),
        |bit: u32| (64 * word + bit) as nat)
}

spec fn word_keys(keys: Map<nat, MetadataKey>, word: nat) -> Map<u32, MetadataKey> {
    let ids = word_ids(keys, word);
    Map::new(ids.dom(), |bit: u32| keys[ids[bit]])
}

pub(super) open spec fn pending_zeroes(
    keys: Map<nat, MetadataKey>, zeroes: Map<nat, MetadataVacancy>, start: nat, capacity: usize, view: ThreadView,
) -> bool {
    &&& forall|id: nat| #[trigger] zeroes.dom().contains(id) <==> id >= start && keys.dom().contains(id)
    &&& forall|id: nat| #[trigger] zeroes.dom().contains(id) ==> id < capacity && zeroes[id].ready_at(keys[id], view)
}

proof fn extract_word_zeroes(
    keys: Map<nat, MetadataKey>, tracked remaining: &mut Map<nat, MetadataVacancy>,
    word: nat, capacity: usize, mask: u64, initial: ThreadView, view: ThreadView,
) -> (tracked local: Map<u32, MetadataVacancy>)
    requires
        pending_zeroes(keys, *old(remaining), (64 * word) as nat, capacity, initial),
        view.contains(initial),
        forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(mask, bit) <==> 64 * word + bit < capacity),
    ensures
        pending_zeroes(keys, *final(remaining), (64 * (word + 1)) as nat, capacity, initial),
        initial_zeroes(word_keys(keys, word), local, mask, view),
{
    let prior = *remaining;
    let ids = word_ids(keys, word);
    let extracted = keys.dom().filter(|id: nat| 64 * word <= id < 64 * (word + 1));
    assert(extracted.subset_of(prior.dom())) by {
        assert forall|id: nat| #[trigger] extracted.contains(id) implies prior.dom().contains(id) by {}
    };
    let tracked selected = remaining.tracked_remove_keys(extracted);
    assert forall|bit: u32| #[trigger] ids.dom().contains(bit) implies
        bit < 64 && selected.dom().contains(ids[bit]) by {
        let bits = Seq::new(64, |i: int| i as u32);
        assert(bits.contains(bit));
        let i = choose|i: int| 0 <= i < bits.len() && bits[i] == bit;
        assert(bits[i] == i);
    }
    assert forall|a: u32, b: u32| a != b && #[trigger] ids.dom().contains(a) && #[trigger] ids.dom().contains(b)
        implies ids[a] != ids[b] by {}
    let tracked local = Map::tracked_map_keys(selected, ids);
    assert forall|id: nat| #[trigger] remaining.dom().contains(id) <==> id >= 64 * (word + 1) && keys.dom().contains(id) by {}
    assert forall|id: nat| #[trigger] remaining.dom().contains(id) implies
        id < capacity && remaining[id].ready_at(keys[id], initial) by {
        assert(remaining[id] == prior[id]);
    }
    let directory = word_keys(keys, word);
    assert forall|bit: u32| #[trigger] directory.dom().contains(bit) implies {
        &&& bit < 64 && has_bit(mask, bit)
        &&& local[bit].ready_at(directory[bit], view)
    } by {
        let id = ids[bit];
        assert(prior.dom().contains(id));
        assert(local[bit] == selected[id] && selected[id] == prior[id]);
        assert(directory[bit] == keys[id]);
        local[bit].forward(keys[id], initial, view);
    }
    local
}

spec fn valid_words(
    words: Seq<FreeWord>, capacity: usize, ns: int, keys: Map<nat, MetadataKey>, start: InstanceId, inventory: InstanceId,
) -> bool {
    forall|index: int| 0 <= index < words.len() ==> {
        let word = #[trigger] words[index];
        &&& word.wf()
        &&& word.namespace() == ns
        &&& word.allowed() == prefix_mask(capacity as nat, index as nat)
        &&& word.keys() == word_keys(keys, index as nat)
        &&& word.start_id() == start
        &&& word.word_index() == index
        &&& word.inventory_id() == inventory
        &&& word.inventory_capacity() == capacity
    }
}

#[inline]
pub(super) fn words_for(capacity: usize) -> (count: usize)
    ensures count == ceil_words(capacity as nat),
    opens_invariants none
    no_unwind
{
    let whole = capacity / 64;
    let remainder = capacity & 63;
    proof { assert(remainder == capacity % 64) by (bit_vector) requires remainder == capacity & 63,; }
    if remainder == 0 { whole } else { whole + 1 }
}

#[inline]
fn mask_for(capacity: usize, word: usize) -> (mask: u64)
    requires word < ceil_words(capacity as nat),
    ensures
        mask == prefix_mask(capacity as nat, word as nat),
        forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(mask, bit) <==> word * 64 + bit < capacity),
    opens_invariants none
    no_unwind
{
    proof {
        assert(word * 64 < capacity) by (nonlinear_arith)
            requires
                capacity == 64 * (capacity / 64) + capacity % 64,
                word < ceil_words(capacity as nat),
            ;
    }
    let remaining = capacity - word * 64;
    let width = if remaining < 64 { remaining } else { 64 };
    let mask = u64::MAX >> (64 - width);
    proof {
        assert forall|bit: u32| bit < 64 implies (#[trigger] has_bit(mask, bit) <==> word * 64 + bit < capacity) by {
            assert(has_bit(mask, bit) <==> bit < width) by (bit_vector)
                requires mask == u64::MAX >> ((64 - width) as u64), 0 < width <= 64, bit < 64,;
        }
    }
    mask
}

} // verus!

#[verus_verify]
impl FreeIds {
    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>, Ghost(keys): Ghost<Map<nat, MetadataKey>>,
            Tracked(zeroes): Tracked<Map<nat, MetadataVacancy>>, Tracked(startup): Tracked<IdStart::Instance>,
            Tracked(start): Tracked<IdStart::unstarted>, Ghost(inventory_ns): Ghost<int>,
            Ghost(anchor_budget): Ghost<Option<(InstanceId, int, InstanceId)>>, Ghost(sponsors): Ghost<Option<(InstanceId, InstanceId)>>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires
            pending_zeroes(keys, zeroes, 0, capacity, initial@),
            anchor_budget.is_some() ==> anchor_budget.unwrap().1 >= 0,
            anchor_budget.is_some() != sponsors.is_some(),
            start.instance_id() == startup.id(), registered_keys(keys, startup.id(), capacity), inventory_ns != ns,
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let ids = result.unwrap();
                &&& ids.wf() && ids.capacity() == capacity && ids.namespace() == ns && ids.keys() == keys
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
                &&& ids.start_id() == startup.id() && installed@.1 == Some(start)
                &&& ids.inventory_namespace() == inventory_ns
                &&& ids.anchor_budget().is_some() == anchor_budget.is_some()
                &&& ids.proposal_registry().is_some() == sponsors.is_some()
                &&& ids.claim_catalog() == if sponsors.is_some() { sponsors.unwrap().0 } else { anchor_budget.unwrap().2 }
                &&& sponsors.is_some() ==> {
                    let registration = ids.proposal_registry().unwrap();
                    (registration.0, registration.1) == sponsors.unwrap()
                }
                &&& anchor_budget.is_some() ==> {
                    let registered = ids.anchor_budget().unwrap();
                    (registered.0, registered.1) == (anchor_budget.unwrap().0, anchor_budget.unwrap().1)
                }
            },
    )]
    pub(super) fn new(capacity: usize) -> Result<Self, StorageError> {
        let length = words_for(capacity);
        let mut words = Vec::new();
        if words.try_reserve_exact(length).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut remaining = zeroes;
            let tracked (machine, current, genesis, mut shards) = Inventory::begin(capacity as nat);
            range_set_properties(0nat, length as nat);
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant length == ceil_words(capacity as nat), index <= length,
                words@.len() == index, valid_words(words@, capacity, ns, keys, startup.id(), machine.id()), view@.contains(initial@),
                machine.capacity() == capacity,
                current.instance_id() == machine.id(), current.value() == InventorySnapshot::initial(),
                genesis.instance_id() == machine.id(), genesis.key() == 0, genesis.value() == InventorySnapshot::initial(),
                inventory_ns != ns, anchor_budget.is_some() ==> anchor_budget.unwrap().1 >= 0,
                anchor_budget.is_some() != sponsors.is_some(),
                forall|word: nat| #[trigger] shards.dom().contains(word) <==> index <= word < length,
                forall|word: nat| #[trigger] shards.dom().contains(word) ==> {
                    &&& shards[word].key() == word && shards[word].instance_id() == machine.id()
                    &&& shards[word].value() == (None, prefix_mask(capacity as nat, word), 0nat, 0nat)
                },
                pending_zeroes(keys, remaining, (64 * index) as nat, capacity, initial@),
                start.instance_id() == startup.id(), registered_keys(keys, startup.id(), capacity),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(capacity, index);
            proof_decl! { let ghost before = words@; let tracked updated; }
            let word = {
                proof_decl! {
                    let tracked local = extract_word_zeroes(keys, &mut remaining, index as nat, capacity, mask, initial@, view@);
                    let tracked shard = shards.tracked_remove(index as nat);
                }
                proof_with! { Ghost(ns), Tracked(view), Ghost(word_keys(keys, index as nat)), Tracked(local), Ghost(startup.id()),
                Tracked(&machine), Tracked(shard), Ghost(index as nat) => Tracked(updated) }
                FreeWord::new(mask)
            };
            words.push(word);
            proof! {
                view = updated;
                assert forall|i: int| 0 <= i < words@.len() implies {
                    let word = #[trigger] words@[i];
                    word.wf() && word.namespace() == ns && word.allowed() == prefix_mask(capacity as nat, i as nat)
                        && word.keys() == word_keys(keys, i as nat) && word.start_id() == startup.id()
                        && word.word_index() == i && word.inventory_id() == machine.id() && word.inventory_capacity() == capacity
                } by {
                    if i < index {
                        assert(words@[i] == before[i]);
                    }
                }
            }
            index += 1;
        }
        proof_decl! {
            let tracked inventory = Inventory::new(machine, current, genesis,
                words@.map_values(|word: FreeWord| word.loc()), inventory_ns, anchor_budget, sponsors);
        }
        let ids = verus_exec_expr! { Self { words, capacity: Ghost(capacity), ns: Ghost(ns), keys: Ghost(keys), startup: Tracked(startup), inventory: Tracked(inventory) } };
        proof_with! { |= Tracked((view, Some(start))) }
        Ok(ids)
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>>, Tracked(charge): Tracked<Option<epoch_charges::slots>>,
            Tracked(sponsor): Tracked<BitmapFunding>, Tracked(backing): Tracked<Option<&BackingInvariant>>
            -> scanned: Tracked<(Option<IdLease>, Map<nat, WordObservation>, Option<MetadataVacancy>,
                Option<bitmap_inventory::samples>, Ghost<Option<SweepResult>>, Option<epoch_charges::slots>,
                Option<EpochAnchorNumber>, Option<CandidateLoan>, Option<BitmapFunding>)>
        requires self.wf(), bound <= self.capacity(), self.started(*ready), self.accepts_charge(charge),
            sponsor.0.is_some() == charge.is_none(), backing.is_some() == sponsor.0.is_some(),
            sponsor.1.is_some() == charge.is_some(), sponsor.2.id() == self.claim_catalog(),
            sponsor.1.is_some() ==> sponsor.1.unwrap().count() == 1 && sponsor.1.unwrap().instance_id() == sponsor.2.id(),
            sponsor.0.is_some() ==> {
                    &&& CandidateLoan::accepts(sponsor.0.unwrap().0) && sponsor.0.unwrap().1.count() == 1
                    &&& sponsor.0.unwrap().1.instance_id() == sponsor.0.unwrap().0.instance_id() && self.proposal_registry().is_some()
                    &&& self.proposal_registry().unwrap().0 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().constant().1 == self.proposal_registry().unwrap().1
                    &&& backing.unwrap().constant().2 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().namespace() != self.namespace()
                    &&& backing.unwrap().namespace() != self.inventory_namespace()
                },
            floor.is_some() ==> bound > 0 && floor.unwrap().instance_id() == self.inventory_id(),
        ensures
            final(vs)@.contains(old(vs)@),
            Self::scanned_in(scanned@.1, old(vs)@, final(vs)@),
            charge.is_some() && scanned@.1.dom().contains(0nat) ==> {
                let first = scanned@.1[0nat];
                &&& first.charges.is_some()
                &&& first.charges.unwrap().describes(first.observed(), first.physical(), charge.unwrap(), self.anchor_budget().unwrap().1)
            },
            match out {
                Some(id) => {
                    &&& id < bound
                    &&& scanned@.0.is_some()
                    &&& self.owns(id, scanned@.0.unwrap())
                    &&& self.owns_number(scanned@.0.unwrap(), scanned@.6) &&& scanned@.5.is_none()
                    &&& scanned@.6.is_some() == charge.is_some()
                    &&& scanned@.7.is_some() == sponsor.0.is_some() && scanned@.8.is_none()
                    &&& sponsor.0.is_some() ==> {
                        &&& scanned@.7.unwrap().issued(sponsor.0.unwrap().0, scanned@.0.unwrap(), scanned@.3.unwrap())
                        &&& scanned@.7.unwrap().belongs_to(self.inventory_id(), self.proposal_registry())
                    }
                    &&& charge.is_some() ==> scanned@.6.unwrap().value() == charge.unwrap().element()
                    &&& scanned@.0.unwrap().occupation_id().birth == scanned@.3.unwrap().key()
                    &&& scanned@.3.unwrap().value().changed_birth == Some(scanned@.0.unwrap().occupation_id().birth)
                    &&& final(vs)@.contains(scanned@.0.unwrap().release_view)
                    &&& self.returns_zero(id as nat, scanned@.2, final(vs)@)
                    &&& scanned@.3.is_some() && scanned@.4@.is_none()
                    &&& scanned@.3.unwrap().instance_id() == self.inventory_id()
                    &&& scanned@.3.unwrap().value().valid()
                    &&& scanned@.3.unwrap().key() == scanned@.3.unwrap().value().revision
                    &&& scanned@.3.unwrap().value().occupied.contains(id as nat)
                    &&& scanned@.3.unwrap().value().change.is_some()
                    &&& scanned@.3.unwrap().value().change.unwrap().index() == id
                    &&& scanned@.3.unwrap().value().change.unwrap().before.loc() == self.word_at(id).unwrap().0
                    &&& !scanned@.3.unwrap().value().change.unwrap().available
                    &&& scanned@.3.unwrap().value().change.unwrap().acquired(
                        scanned@.0.unwrap(), old(vs)@, final(vs)@)
                },
                None => {
                    &&& scanned@.0.is_none() && scanned@.2.is_none() && scanned@.3.is_none()
                    &&& scanned@.5 == charge && scanned@.6.is_none()
                    &&& scanned@.7.is_none() && scanned@.8 == Some(sponsor)
                    &&& self.missed(bound, ceil_words(bound as nat), scanned@.1)
                    &&& scanned@.4@.is_some()
                    &&& self.completed(bound, scanned@.1, scanned@.4@.unwrap())
                    &&& scanned@.4@.unwrap().witnessed(self.inventory_id(), bound as nat)
                    &&& floor.is_some() ==> Self::follows_floor(*floor.unwrap(), scanned@.4@.unwrap().first)
                },
            },
    )]
    pub(super) fn take_below(&self, bound: usize) -> Option<usize> {
        let length = words_for(bound);
        let words = &self.words[..length];
        proof_decl! {
            let tracked mut inspected = Map::tracked_empty();
            let tracked mut pending_charge = charge;
            let tracked mut pending_sponsor = sponsor;
            let ghost initial = vs@;
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.wf(), bound <= self.capacity(), length == ceil_words(bound as nat),
                length <= self.words@.len(), index <= length,
                words@ == self.words@.subrange(0, length as int), self.missed(bound, index as nat, inspected),
                self.started(*ready), self.accepts_charge(charge), pending_charge == charge,
                pending_sponsor == sponsor, sponsor.0.is_some() == charge.is_none(), backing.is_some() == sponsor.0.is_some(),
                sponsor.1.is_some() == charge.is_some(), sponsor.2.id() == self.claim_catalog(),
                sponsor.1.is_some() ==> sponsor.1.unwrap().count() == 1 && sponsor.1.unwrap().instance_id() == sponsor.2.id(),
                sponsor.0.is_some() ==> {
                    &&& CandidateLoan::accepts(sponsor.0.unwrap().0) && sponsor.0.unwrap().1.count() == 1
                    &&& sponsor.0.unwrap().1.instance_id() == sponsor.0.unwrap().0.instance_id() && self.proposal_registry().is_some()
                    &&& self.proposal_registry().unwrap().0 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().constant().1 == self.proposal_registry().unwrap().1
                    &&& backing.unwrap().constant().2 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().namespace() != self.namespace()
                    &&& backing.unwrap().namespace() != self.inventory_namespace()
                },
                initial == old(vs)@, vs@.contains(initial),
                Self::scanned_in(inspected, initial, vs@),
                charge.is_some() && index > 0 ==> {
                    let first = inspected[0nat];
                    &&& first.charges.is_some()
                    &&& first.charges.unwrap().describes(first.observed(), first.physical(), charge.unwrap(), self.anchor_budget().unwrap().1)
                },
                floor.is_some() ==> bound > 0 && floor.unwrap().instance_id() == self.inventory_id(),
                floor.is_some() && index > 0 ==> Self::follows_floor(*floor.unwrap(), inspected[0].observed()),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(bound, index);
            let word = &words[index];
            proof! {
                assert(self.inventory@.locations()[index as int] == word.loc());
            }
            proof_decl! {
                let ghost entered = vs@;
                let tracked attempt;
                let tracked previous = if index == 0 { floor } else {
                    let last = (index - 1) as nat;
                    assert(inspected.dom().contains(last));
                    assert(self.masked_zero(bound, last, inspected[last]));
                    let tracked sample = inspected.tracked_borrow(last);
                    assert(sample.snapshot.instance_id() == self.inventory@.id());
                    Some(&sample.snapshot)
                };
            }
            let selected = {
                proof_with! { Tracked(&mut *vs), Tracked(ready), Tracked(self.inventory.borrow()),
                Tracked(previous), Tracked(pending_charge), Tracked(pending_sponsor), Tracked(backing) => Tracked(attempt) }
                Self::claim_word(word, mask)
            };
            proof! {
                assert forall|word: nat| #[trigger] inspected.dom().contains(word)
                    implies vs@.contains(inspected[word].returned) by {
                    assert(entered.contains(inspected[word].returned));
                }
                assert(Self::scanned_in(inspected, initial, vs@));
                let (_, retries, conflict, observed) = attempt.6@;
                let end = if selected.is_some() { attempt.3.unwrap() } else { attempt.1.unwrap().snapshot };
                pending_word(end, charge.is_some(), retries);
                if retries > 0 {
                    assert(conflict.is_some());
                    assert(conflict.unwrap().funded(sponsor, observed, retries));
                    assert(retries <= 2 * conflict.unwrap().observed.value().births.len());
                }
            }
            if let Some(bit) = selected {
                proof! { assert(index * 64 + bit < bound); }
                let id = index * 64 + bit as usize;
                proof! { assert(word.word_index() == index); }
                proof_decl! { let tracked lease = attempt.0; let tracked zero = attempt.2; }
                proof! {
                    assert(word.keys() == word_keys(self.keys(), index as nat));
                    let bits = Seq::new(64, |i: int| i as u32);
                    assert(bits[bit as int] == bit);
                    assert(bits.contains(bit));
                    assert(word.keys().dom().contains(bit) == self.keys().dom().contains(id as nat));
                    if zero.is_some() {
                        assert(word.keys()[bit] == self.keys()[id as nat]);
                    }
                }
                return {
                    proof_decl! { let tracked scanned = (lease, inspected, zero, attempt.3, Ghost(None), attempt.4, attempt.5, attempt.7, attempt.8); }
                    proof_with! { |= Tracked(scanned) }
                    Some(id)
                };
            }
            proof! {
                pending_charge = attempt.4;
                pending_sponsor = attempt.8.tracked_unwrap();
                let tracked missed = attempt.1.tracked_unwrap();
                let ghost earlier = inspected;
                inspected.tracked_insert(index as nat, missed);
                if floor.is_some() {
                    if index == 0 {
                        assert(Self::follows_floor(*floor.unwrap(), missed.observed()));
                    } else {
                        assert(inspected[0] == earlier[0]);
                    }
                }
                self.extend_scan(bound, index as nat, earlier, missed, initial, entered, vs@);
            }
            index += 1;
        }
        proof_decl! {
            let ghost outcome = self.finish_sweep(bound, inspected);
            let tracked scanned = (None, inspected, None, None, Ghost(Some(outcome)), pending_charge, None, None, Some(pending_sponsor));
        }
        proof_with! { |= Tracked(scanned) }
        None
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(inventory): Tracked<&Inventory>, Tracked(prior): Tracked<Option<&bitmap_inventory::samples>>,
            Tracked(charge): Tracked<Option<epoch_charges::slots>>, Tracked(sponsor): Tracked<BitmapFunding>,
            Tracked(backing): Tracked<Option<&BackingInvariant>>
            -> held: Tracked<(Option<IdLease>, Option<WordObservation>, Option<MetadataVacancy>,
                Option<bitmap_inventory::samples>, Option<epoch_charges::slots>, Option<EpochAnchorNumber>,
                Ghost<(nat, nat, Option<WordConflict>, Option<TransferCounts>)>, Option<CandidateLoan>, Option<BitmapFunding>)>
        requires word.wf(), word.matches_inventory(inventory), inventory.accepts_charge(charge),
            sponsor.0.is_some() == charge.is_none(), backing.is_some() == sponsor.0.is_some(),
            sponsor.1.is_some() == charge.is_some(), sponsor.2.id() == inventory.claim_catalog(),
            sponsor.1.is_some() ==> sponsor.1.unwrap().count() == 1 && sponsor.1.unwrap().instance_id() == sponsor.2.id(),
            sponsor.0.is_some() ==> {
                    &&& CandidateLoan::accepts(sponsor.0.unwrap().0) && sponsor.0.unwrap().1.count() == 1
                    &&& sponsor.0.unwrap().1.instance_id() == sponsor.0.unwrap().0.instance_id() && inventory.proposal_registry().is_some()
                    &&& inventory.proposal_registry().unwrap().0 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().constant().1 == inventory.proposal_registry().unwrap().1
                    &&& backing.unwrap().constant().2 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().namespace() != word.namespace()
                    &&& backing.unwrap().namespace() != inventory.namespace()
                },
            ready.instance_id() == word.start_id(),
            prior.is_some() ==> prior.unwrap().instance_id() == inventory.id(),
        ensures
            final(vs)@.contains(old(vs)@),
            {
                let (initial, retries, last, observed) = held@.6@;
                &&& last.is_some() == (retries > 0)
                &&& last.is_some() ==> {
                    let conflict = last.unwrap();
                    &&& conflict.point.loc() == word.loc()
                    &&& conflict.changed()
                    &&& initial + retries <= conflict.at
                    &&& conflict.bounds_prefix(initial, retries)
                    &&& conflict.charged(inventory.id(), retries)
                    &&& conflict.funded(sponsor, observed, retries)
                }
            },
            match out {
                Some(bit) => {
                    &&& bit < 64
                    &&& held@.6@.1 < held@.3.unwrap().key()
                    &&& held@.3.unwrap().value().counted()
                    &&& has_bit(mask, bit)
                    &&& held@.0.is_some()
                    &&& held@.0.unwrap().instance_id() == word.identity()
                    &&& held@.0.unwrap().bit() == bit
                    &&& held@.0.unwrap().census_matches()
                    &&& held@.0.unwrap().occupation_id().inventory == inventory.id()
                    &&& held@.0.unwrap().occupation_id().index == 64 * word.word_index() + bit
                    &&& inventory.owns_number(held@.0.unwrap(), held@.5) &&& held@.4.is_none()
                    &&& held@.7.is_some() == sponsor.0.is_some() && held@.8.is_none()
                    &&& sponsor.0.is_some() ==> {
                        &&& held@.7.unwrap().issued(sponsor.0.unwrap().0, held@.0.unwrap(), held@.3.unwrap())
                        &&& held@.7.unwrap().belongs_to(inventory.id(), inventory.proposal_registry())
                    }
                    &&& charge.is_some() ==> held@.5.unwrap().value() == charge.unwrap().element()
                    &&& held@.0.unwrap().occupation_id().birth == held@.3.unwrap().key()
                    &&& held@.3.unwrap().value().changed_birth == Some(held@.0.unwrap().occupation_id().birth)
                    &&& final(vs)@.contains(held@.0.unwrap().release_view)
                    &&& held@.2.is_some() == word.keys().dom().contains(bit)
                    &&& held@.2.is_some() ==> held@.2.unwrap().ready_at(word.keys()[bit], final(vs)@)
                    &&& held@.3.is_some() && held@.3.unwrap().instance_id() == inventory.id()
                    &&& held@.3.unwrap().value().valid()
                    &&& held@.3.unwrap().key() == held@.3.unwrap().value().revision
                    &&& held@.3.unwrap().value().change.is_some()
                    &&& held@.3.unwrap().value().change.unwrap().word == word.word_index()
                    &&& held@.3.unwrap().value().change.unwrap().bit == bit
                    &&& held@.3.unwrap().value().change.unwrap().before.loc() == word.loc()
                    &&& !held@.3.unwrap().value().change.unwrap().available
                    &&& held@.3.unwrap().value().change.unwrap().acquired(
                        held@.0.unwrap(), old(vs)@, final(vs)@)
                },
                None => {
                    let observed = held@.1.unwrap();
                    &&& held@.6@.1 <= observed.snapshot.key()
                    &&& observed.snapshot.value().counted()
                    &&& held@.0.is_none() && held@.2.is_none() && held@.3.is_none() && held@.1.is_some()
                    &&& held@.4 == charge && held@.5.is_none()
                    &&& held@.7.is_none() && held@.8 == Some(sponsor)
                    &&& observed.witnessed(inventory.id(), inventory.capacity(), inventory.locations(), word.word_index(), word.loc(), word.identity())
                    &&& observed.bits() & mask == 0
                    &&& observed.charges.is_some() == charge.is_some()
                    &&& charge.is_some() ==> observed.charges.unwrap().describes(
                        observed.observed(), observed.physical(), charge.unwrap(), inventory.anchor_budget().unwrap().1)
                    &&& observed.entered.contains(old(vs)@) && observed.returned == final(vs)@
                    &&& prior.is_some() ==> Self::follows_floor(*prior.unwrap(), observed.observed())
                },
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    fn claim_word(word: &FreeWord, mask: u64) -> Option<u32> {
        proof_decl! {
            let ghost initial = vs@;
            let tracked read;
            let tracked mut pending_charge = charge;
            let tracked mut pending_sponsor = sponsor;
        }
        let mut current = {
            proof_with! { Tracked(&mut *vs) => Tracked(read) }
            word.read()
        };
        proof_decl! {
            let ghost first = read.1.at();
            let tracked mut previous = read.1;
            let ghost mut retries = 0nat;
            let ghost mut last: Option<WordConflict> = None;
            let ghost mut totals: Option<TransferCounts> = None;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant word.wf(), word.matches_inventory(inventory), initial == old(vs)@, vs@.contains(initial),
                ready.instance_id() == word.start_id(),
                inventory.accepts_charge(charge), pending_charge == charge,
                pending_sponsor == sponsor, sponsor.0.is_some() == charge.is_none(), backing.is_some() == sponsor.0.is_some(),
                sponsor.1.is_some() == charge.is_some(), sponsor.2.id() == inventory.claim_catalog(),
                sponsor.1.is_some() ==> sponsor.1.unwrap().count() == 1 && sponsor.1.unwrap().instance_id() == sponsor.2.id(),
                sponsor.0.is_some() ==> {
                    &&& CandidateLoan::accepts(sponsor.0.unwrap().0) && sponsor.0.unwrap().1.count() == 1
                    &&& sponsor.0.unwrap().1.instance_id() == sponsor.0.unwrap().0.instance_id() && inventory.proposal_registry().is_some()
                    &&& inventory.proposal_registry().unwrap().0 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().constant().1 == inventory.proposal_registry().unwrap().1
                    &&& backing.unwrap().constant().2 == sponsor.0.unwrap().0.instance_id()
                    &&& backing.unwrap().namespace() != word.namespace()
                    &&& backing.unwrap().namespace() != inventory.namespace()
                },
                previous.witnessed(word.identity(), word.loc()), previous.bits() == current,
                first <= previous.at(), vs@.contains(previous.view), retries <= previous.count(),
                last.is_some() == (retries > 0),
                totals.is_some() == (retries > 0),
                last.is_some() ==> {
                    &&& last.unwrap().point.loc() == word.loc()
                    &&& last.unwrap().changed()
                    &&& first + retries <= last.unwrap().at <= previous.at()
                    &&& last.unwrap().bounds_prefix(first, retries)
                    &&& last.unwrap().charged(inventory.id(), retries)
                    &&& last.unwrap().funded(sponsor, totals, retries)
                },
                prior.is_some() ==> prior.unwrap().instance_id() == inventory.id(),
        ))]
        loop {
            let options = current & mask;
            if options == 0 {
                proof_decl! { let tracked seen; let ghost entered = vs@; }
                current = {
                    proof_with! { Tracked(&mut *vs), Tracked(inventory), Tracked(prior), Tracked(pending_charge), Tracked(&previous) => Tracked(seen) }
                    word.sample()
                };
                proof! { pending_charge = seen.4; }
                if current & mask == 0 {
                    return {
                        proof_decl! {
                            let ghost atomic = seen.1@;
                            let tracked missed = WordObservation {
                                word_sample: seen.0, snapshot: seen.2, charges: seen.3@, entered, returned: vs@,
                                before: atomic.0, after: atomic.1, event: atomic.2,
                            };
                            let tracked held = (None, Some(missed), None, None, pending_charge, None,
                                Ghost((first, retries, last, totals)), None, Some(pending_sponsor));
                        }
                        proof_with! { |= Tracked(held) }
                        None
                    };
                }
                proof! {
                    assert(previous.bits() & mask == 0 && seen.5.bits() & mask != 0);
                    let conflict = word.read_progress(&previous, &seen.5, entered);
                    retries = retries + 1;
                    conflict.bound_prefix(first, retries);
                    pending_word(conflict.observed, charge.is_some(), retries);
                    let tracked calls = &pending_sponsor.2;
                    totals = Some(conflict.bound_worker(&seen.5, inventory, calls, retries, super::trusted::create_open_invariant_credit()));
                    last = Some(conflict);
                    previous = seen.5;
                }
                continue;
            }
            let bit = options.trailing_zeros();
            proof! {
                axiom_u64_trailing_zeros(options);
                assert(has_bit(current, bit) && has_bit(mask, bit)) by (bit_vector)
                    requires has_bit(options, bit), options == current & mask, bit < 64,;
            }
            proof_decl! { let tracked claim; }
            proof_decl! { let ghost entered = vs@; }
            let attempt = {
                proof_with! { Tracked(&mut *vs), Tracked(ready), Tracked(inventory),
                Tracked(pending_charge), Tracked(&previous), Tracked(pending_sponsor), Tracked(backing) => Tracked(claim) }
                word.claim(current, bit)
            };
            match attempt {
                Ok(_) => {
                    proof_decl! { let tracked lease = claim.0; let tracked zero = claim.2; }
                    return {
                        proof! {
                            let change = claim.3.unwrap().value().change.unwrap();
                            assert(change.acquired(lease.unwrap(), entered, vs@));
                        }
                        proof_decl! { let tracked held = (lease, None, zero, claim.3, claim.4, claim.5, Ghost((first, retries, last, totals)), claim.7, claim.8); }
                        proof_with! { |= Tracked(held) }
                        Some(bit)
                    };
                }
                Err(actual) => {
                    proof! {
                        pending_charge = claim.4;
                        pending_sponsor = claim.8.tracked_unwrap();
                        let conflict = word.read_progress(&previous, &claim.6, entered);
                        retries = retries + 1;
                        conflict.bound_prefix(first, retries);
                        pending_word(conflict.observed, charge.is_some(), retries);
                        let tracked calls = &pending_sponsor.2;
                        totals = Some(conflict.bound_worker(&claim.6, inventory, calls, retries, super::trusted::create_open_invariant_credit()));
                        last = Some(conflict);
                        previous = claim.6;
                    }
                    current = actual;
                }
            }
        }
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(token): Tracked<IdLease>,
            Tracked(zero): Tracked<Option<MetadataVacancy>>, Tracked(number): Tracked<Option<EpochAnchorNumber>>,
            Tracked(backing): Tracked<Option<&BackingInvariant>>
            -> released: Tracked<(Ghost<IdRelease>, bitmap_inventory::samples, Option<epoch_charges::slots>,
                Ghost<Option<MetadataVacancy>>, Option<RawActorRight>)>
        requires self.wf(), self.owns(index, token), self.owns_number(token, number),
            zero.is_some() == self.keys().dom().contains(index as nat),
            zero.is_some() ==> zero.unwrap().returnable(self.keys()[index as nat], old(vs)@,
                token.occupation_id(), MetadataVacancy::retirement_registry(backing)),
            backing.is_some() ==> backing.unwrap().namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.released(index, released@.0@, old(vs)@, final(vs)@),
            self.released_at_revision(index, released@.0@, released@.1, old(vs)@, final(vs)@),
            self.accepts_charge(released@.2),
            released@.2.is_some() == number.is_some(),
            number.is_some() ==> released@.2.unwrap().element() == number.unwrap().value(),
            self.returns_zero(index as nat, released@.3@, released@.0@.event.store_message_view),
            released@.1.instance_id() == self.inventory_id() && released@.1.value().valid(),
            released@.1.key() == released@.1.value().revision,
            released@.1.value().change.is_some(),
            released@.1.value().change.unwrap().index() == index,
            released@.0@.occupation == token.occupation_id(),
            released@.4.is_some() == (zero.is_some() && zero.unwrap().rejected_birth().is_some()),
            released@.4.is_some() ==> zero.unwrap().idle_final_right(released@.4.unwrap()),
            zero.is_some() ==> {
                let vacancy = zero.unwrap();
                let returned = released@.3@.unwrap().returned_rejection();
                &&& returned.is_some() == vacancy.rejected_birth().is_some()
                &&& returned.is_some() ==> {
                    let attribution = returned.unwrap();
                    &&& MetadataVacancy::retirement_registry(backing) == Some(attribution.instance_id())
                    &&& attribution.key() == vacancy.rejected_birth().unwrap()
                    &&& vacancy.retiring_actor().is_some()
                    &&& attribution.value() == (released@.0@.occupation, vacancy.retiring_actor().unwrap())
                }
            },
            released@.1.value().changed_birth == Some(token.occupation_id().birth),
            released@.1.value().change.unwrap().available,
            released@.1.value().change.unwrap().event == released@.0@.event,
            released@.1.value().change.unwrap().before == released@.0@.before,
            released@.1.value().change.unwrap().after == released@.0@.after,
            released@.1.value().change.unwrap().entered == old(vs)@,
            released@.1.value().change.unwrap().returned == final(vs)@,
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical release to the unit return"
    )]
    pub(super) fn release(&self, index: usize) {
        let offset = index & 63;
        proof! { assert(offset == index % 64) by (bit_vector) requires offset == index & 63,; }
        let bit = offset as u32;
        let word = &self.words[index / 64];
        proof! {
            assert(index == 64 * (index / 64) + bit) by (nonlinear_arith)
                requires bit == index % 64, index == 64 * (index / 64) + index % 64,;
            assert(self.inventory@.locations()[(index / 64) as int] == word.loc());
            assert(word.keys() == word_keys(self.keys(), (index / 64) as nat));
            let bits = Seq::new(64, |i: int| i as u32);
            assert(bits[bit as int] == bit);
            assert(bits.contains(bit));
        }
        proof_decl! { let tracked released; }
        let before = {
            proof_with! { Tracked(vs), Tracked(token), Tracked(zero), Tracked(self.inventory.borrow()), Tracked(number), Tracked(backing) => Tracked(released) }
            word.release(bit)
        };
        proof! {
            let ghost mask = 1u64 << bit as u64;
            assert(before & mask == 0) by (bit_vector)
                requires !has_bit(before, bit), bit < 64, mask == 1u64 << bit as u64,;
        }
        debug_assert_eq!(before & (1u64 << bit), 0);
        proof_with! { |= Tracked(released) }
        ()
    }
}
