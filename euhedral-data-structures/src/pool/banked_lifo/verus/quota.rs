// verus: proven
//! Record and epoch counts for an authenticated bitmap revision.

use vstd::prelude::*;
use vstd::set_lib::range_set_properties;

use super::super::BankedLifo;
use super::super::free_ids::{FreeIds, ceil_words};
use super::super::tagged::census::{CensusSource, CohortCensus};
use super::CohortRoots;
use super::debt_calls::DebtKey;
use super::epoch_charges::epoch_charges;
use super::id_model::OccupationId;
use super::inventory::{Revision, SweepResult, WordObservation, bitmap_inventory};
use super::rejected_records::RejectedKey;
use vstd::tokens::InstanceId;

verus! {

broadcast use range_set_properties;

pub(in crate::pool::banked_lifo) open spec fn record_positions(actors: Set<nat>) -> Set<(nat, nat)> {
    actors.map(|actor: nat| (actor, 0nat)) + actors.map(|actor: nat| (actor, 1nat))
}

proof fn subset_count<T>(smaller: Set<T>, larger: Set<T>)
    requires smaller.subset_of(larger),
    ensures smaller.len() <= larger.len(),
{
    let membership = |element: T| smaller.contains(element);
    larger.lemma_len_filter(membership);
    assert(larger.filter(membership) =~= smaller);
}

proof fn count_remaining<T>(all: Set<T>, excluded: Set<T>)
    requires excluded.subset_of(all),
    ensures all.difference(excluded).len() + excluded.len() == all.len(),
    decreases excluded.len(),
{
    if excluded.is_empty() {
        assert(all.difference(excluded) =~= all);
    } else {
        let element = excluded.choose();
        let remaining = all.remove(element);
        let excluded_tail = excluded.remove(element);
        count_remaining(remaining, excluded_tail);
        assert(remaining.difference(excluded_tail) =~= all.difference(excluded));
    }
}

proof fn count_record_positions(actors: Set<nat>)
    ensures record_positions(actors).len() == 2 * actors.len(),
    decreases actors.len(),
{
    if actors.is_empty() {
        assert(record_positions(actors) =~= Set::<(nat, nat)>::empty());
    } else {
        let actor = actors.choose();
        let remaining = actors.remove(actor);
        let positions = record_positions(remaining);
        count_record_positions(remaining);
        assert(!positions.contains((actor, 0nat)) && !positions.contains((actor, 1nat)));
        assert(record_positions(actors) =~= positions.insert((actor, 0nat)).insert((actor, 1nat)));
    }
}

proof fn record_position_present(actors: Set<nat>, position: (nat, nat))
    requires actors.contains(position.0), position.1 < 2,
    ensures record_positions(actors).contains(position),
{
    if position.1 == 0 {
        let first = |actor: nat| (actor, 0nat);
        actors.lemma_map_contains(first, position);
        assert(first(position.0) == position);
    } else {
        let second = |actor: nat| (actor, 1nat);
        actors.lemma_map_contains(second, position);
        assert(second(position.0) == position);
    }
}

pub(in crate::pool::banked_lifo) open spec fn record_accounts(
    occupied: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
) -> bool {
    &&& accounts.is_injective()
    &&& if structural.is_some() {
        &&& occupied.contains(structural.unwrap())
        &&& accounts.dom() == occupied.remove(structural.unwrap())
    } else {
        accounts.dom() == occupied
    }
}

/// A rejected row is billable at this revision while its exact bitmap occupation is live.
pub(in crate::pool::banked_lifo) open spec fn sampled_rejection(census: CohortCensus, key: RejectedKey) -> bool {
    census.rejected().dom().contains(key)
        && Revision::of(census.records()).has_occupation(census.rejected()[key].binding.occupation)
}

pub(in crate::pool::banked_lifo) open spec fn sampled_rejected_payer(census: CohortCensus, actor: nat) -> bool {
    let lanes = census.raw_lanes();
    &&& lanes.dom().contains(actor)
    &&& sampled_rejection(census, lanes[actor].origin)
    &&& census.rejected()[lanes[actor].origin].payers().contains(actor)
}

pub(in crate::pool::banked_lifo) proof fn rejected_positions(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages,
) -> (positions: Map<(nat, nat), OccupationId>)
    requires census.at(source, head, capacity, available, root),
    ensures
        positions.dom().subset_of(record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))),
        forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            <==> payer.1 == 1 && sampled_rejected_payer(*census, payer.0),
        forall|payer: (nat, nat)| positions.dom().contains(payer) ==> {
            let key = census.raw_lanes()[payer.0].origin;
            &&& #[trigger] positions[payer] == census.rejected()[key].binding.occupation
            &&& positions[payer] == census.raw_lanes()[payer.0].occupation
            &&& Revision::of(census.records()).has_occupation(positions[payer])
        },
        forall|key: RejectedKey| #[trigger] sampled_rejection(*census, key) ==>
            exists|actor: nat| #[trigger] positions.dom().contains((actor, 1nat))
                && census.raw_lanes().get(actor) == Some(census.rejected()[key].lane())
                && census.rejected()[key].payers().contains(actor)
                && positions[(actor, 1nat)] == census.rejected()[key].binding.occupation,
{
    let lanes = census.raw_lanes();
    let billable = lanes.dom().filter(|actor: nat| sampled_rejected_payer(*census, actor));
    let second = |actor: nat| (actor, 1nat);
    let positions = Map::new(billable.map(second), |payer: (nat, nat)| {
        census.rejected()[lanes[payer.0].origin].binding.occupation
    });
    assert forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
        <==> payer.1 == 1 && sampled_rejected_payer(*census, payer.0) by {
        billable.lemma_map_contains(second, payer);
        if positions.dom().contains(payer) {
            let actor = choose|actor: nat| billable.contains(actor) && #[trigger] second(actor) == payer;
            assert(payer == (actor, 1nat));
            assert(sampled_rejected_payer(*census, actor));
        } else if payer.1 == 1 && sampled_rejected_payer(*census, payer.0) {
            assert(billable.contains(payer.0));
            assert(second(payer.0) == payer);
        }
    }
    let allowed = Set::<nat>::range(0, capacity as nat).difference(census.available());
    assert forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer) implies {
        &&& record_positions(allowed).contains(payer)
        &&& positions[payer] == census.rejected()[lanes[payer.0].origin].binding.occupation
        &&& positions[payer] == lanes[payer.0].occupation
        &&& Revision::of(census.records()).has_occupation(positions[payer])
    } by {
        let actor = payer.0;
        assert(sampled_rejected_payer(*census, actor));
        let key = lanes[actor].origin;
        assert(census.rejected()[key].payers().contains(actor));
        assert(lanes[actor] == census.rejected()[key].lane());
        assert(allowed.contains(actor));
        record_position_present(allowed, payer);
        assert(positions[payer] == census.rejected()[lanes[actor].origin].binding.occupation);
    }
    assert forall|key: RejectedKey| #[trigger] sampled_rejection(*census, key) implies
        exists|actor: nat| #[trigger] positions.dom().contains((actor, 1nat))
            && lanes.get(actor) == Some(census.rejected()[key].lane()) && census.rejected()[key].payers().contains(actor)
            && positions[(actor, 1nat)] == census.rejected()[key].binding.occupation by {
        let row = census.rejected()[key];
        assert(row.valid(key));
        let actor = row.payer(key);
        assert(lanes.get(actor) == Some(census.rejected()[key].lane()));
        assert(sampled_rejected_payer(*census, actor));
        let payer = second(actor);
        assert(positions.dom().contains(payer));
        assert(positions[payer] == row.binding.occupation);
    }
    positions
}

/// A rejected record and a surviving raw reference use the same canonical second position.
pub(in crate::pool::banked_lifo) proof fn rejected_charge_matches_raw_remainder(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages, debt: DebtKey, actor: nat,
)
    requires
        census.at(source, head, capacity, available, root),
        sampled_rejected_payer(*census, actor),
        census.raw_remainder_position(debt, actor).is_some(),
    ensures
        census.raw_remainder_position(debt, actor) == Some(((actor, 1nat),
            census.rejected()[census.raw_lanes()[actor].origin].binding.occupation)),
{
    let charges = rejected_positions(census, source, head, capacity, available, root);
    let position = (actor, 1nat);
    assert(charges.dom().contains(position));
    census.project_raw_remainder(source, head, capacity, available, root, debt, actor);
    assert(charges[position] == census.raw_remainder_position(debt, actor).unwrap().1);
}

/// The paying helper holds its first position through predecessor settlement.
pub(in crate::pool::banked_lifo) proof fn live_payment_position(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages, key: DebtKey,
)
    requires
        census.at(source, head, capacity, available, root),
        census.predecessors().payment_position(key).is_some(),
    ensures
        record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))
            .contains(census.predecessors().payment_position(key).unwrap().0),
        Revision::of(census.records()).has_occupation(census.predecessors().payment_position(key).unwrap().1),
        !census.proposals().dom().contains(census.predecessors().payment_position(key).unwrap().0),
{
    census.payment_position_excludes_proposal(source, head, capacity, available, root, key);
    let predecessors = census.predecessors();
    predecessors.project(root, census.records(), source.debts.constant());
    predecessors.project_payment_position(key, head.0, capacity, census.parked());
    let position = predecessors.payment_position(key).unwrap().0;
    let allowed = Set::<nat>::range(0, capacity as nat).difference(census.available());
    assert(allowed.contains(position.0));
    record_position_present(allowed, position);
}

/// An actor has one proposal or payment position and one raw or member position.
/// The bitmap can already have recycled a position's old generation.
impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn charge(self, payer: (nat, nat)) -> Option<OccupationId> {
        let first = self.predecessors().first_positions();
        let raw = self.raw_lanes();
        let entry = if payer.1 == 0 {
            if first.dom().contains(payer.0) { Some(first[payer.0].occupation) } else { None }
        } else if raw.dom().contains(payer.0) {
            Some(raw[payer.0].occupation)
        } else {
            self.second_position(payer.0)
        };
        if entry.is_some() && Revision::of(self.records()).has_occupation(entry.unwrap()) {
            entry
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn positions(
        self, capacity: u32, excluded: Set<nat>,
    ) -> Map<(nat, nat), OccupationId> {
        let actors = Set::<nat>::range(0, capacity as nat).difference(excluded);
        let positions = record_positions(actors);
        Map::new(positions.filter(|p: (nat, nat)| self.charge(p).is_some()),
            |p: (nat, nat)| self.charge(p).unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn charge_at(
        self, capacity: u32, excluded: Set<nat>, payer: (nat, nat),
    )
        requires payer.0 < capacity, payer.1 < 2, !excluded.contains(payer.0),
        ensures self.positions(capacity, excluded).get(payer) == self.charge(payer),
    {
        let actors = Set::<nat>::range(0, capacity as nat).difference(excluded);
        record_position_present(actors, payer);
    }

    pub(in crate::pool::banked_lifo) proof fn member_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, actor: nat,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.second_position(actor).is_some(),
        ensures
            self.positions(capacity, self.available()).get((actor, 1nat)) == self.second_position(actor),
    {
        self.project_second_position(capacity, actor);
        self.charge_at(capacity, self.available(), (actor, 1nat));
    }

    pub(in crate::pool::banked_lifo) proof fn payment_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, key: DebtKey,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.predecessors().payment_position(key).is_some(),
        ensures ({
            let paid = self.predecessors().payment_position(key).unwrap();
            self.positions(capacity, self.available()).get(paid.0) == Some(paid.1)
        }),
    {
        let bills = self.predecessors();
        bills.project(root, self.records(), source.debts.constant());
        bills.project_payment_position(key, head.0, capacity, self.parked());
        let paid = bills.payment_position(key).unwrap();
        assert(bills.ledger().paying.dom().contains(key));
        assert(bills.ledger().paying[key].units == bills.ledger().origins[key].units.unwrap());
        self.charge_at(capacity, self.available(), paid.0);
    }

    pub(in crate::pool::banked_lifo) proof fn proposal_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, actor: nat,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.proposal_origin().positions().dom().contains((actor, 0nat)),
        ensures
            self.positions(capacity, self.available()).get((actor, 0nat))
                == Some(self.proposal_origin().positions()[(actor, 0nat)]),
    {
        self.project_proposals(self.proposal_book(), capacity);
        self.charge_at(capacity, self.available(), (actor, 0nat));
    }
}

/// The census charges every proposal and every live rejection, including a
/// rejection whose final raw decrement is still returning the bitmap bit.
pub(in crate::pool::banked_lifo) proof fn noninstalled_charges(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, root: CohortRoots::messages,
)
    requires census.at(source, head, capacity, census.available().len() as u32, root),
    ensures
        census.positions(capacity, census.available()).dom().subset_of(
            record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))),
        forall|index: nat| #[trigger] census.records().value().occupied.contains(index)
            && !census.proposal_origin().installed().dom().contains(index) ==> {
            let positions = census.positions(capacity, census.available());
            exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
                && positions[payer] == (OccupationId {
                    inventory: census.records().instance_id(), index, birth: census.records().value().occupations[index],
                })
        },
{
    census.project_proposals(census.proposal_book(), capacity);
    let records = census.records();
    let origin = census.proposal_origin();
    let positions = census.positions(capacity, census.available());
    let rejections = rejected_positions(census, source, head, capacity, census.available().len() as u32, root);
    assert forall|index: nat| #[trigger] records.value().occupied.contains(index)
        && !origin.installed().dom().contains(index) implies {
        exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            && positions[payer] == (OccupationId {
                inventory: records.instance_id(), index, birth: records.value().occupations[index],
            })
    } by {
        let occupation = OccupationId { inventory: records.instance_id(), index, birth: records.value().occupations[index] };
        assert(origin.has_role(index, census.rejected()));
        if exists|actor: nat| #[trigger] origin.positions().dom().contains((actor, 0nat))
            && origin.positions()[(actor, 0nat)] == occupation {
            let actor = choose|actor: nat| #[trigger] origin.positions().dom().contains((actor, 0nat))
                && origin.positions()[(actor, 0nat)] == occupation;
            census.proposal_charge(source, head, capacity, root, actor);
            assert(positions.dom().contains((actor, 0nat)));
        } else {
            let key = choose|key: RejectedKey| #[trigger] census.rejected().dom().contains(key)
                && census.rejected()[key].binding.occupation == occupation;
            assert(sampled_rejection(*census, key));
            let actor = choose|actor: nat| #[trigger] rejections.dom().contains((actor, 1nat))
                && census.raw_lanes().get(actor) == Some(census.rejected()[key].lane())
                && census.rejected()[key].payers().contains(actor)
                && rejections[(actor, 1nat)] == occupation;
            assert(census.raw_lanes().dom().contains(actor));
            assert(census.raw_lanes()[actor].occupation == occupation);
            census.charge_at(capacity, census.available(), (actor, 1nat));
            assert(positions.dom().contains((actor, 1nat)));
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn covers_occupations(
    sample: Revision, structural: Option<nat>, positions: Map<(nat, nat), OccupationId>,
) -> bool {
    &&& structural.is_some() ==> sample.snapshot.occupied.contains(structural.unwrap())
    &&& forall|id: nat| #[trigger] sample.snapshot.occupied.contains(id) && Some(id) != structural ==>
        exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            && positions[payer] == (OccupationId {
                inventory: sample.inventory, index: id, birth: sample.snapshot.occupations[id],
            })
}

/// Choose one payer for each billed occupation at this sampled revision.
pub(in crate::pool::banked_lifo) proof fn account_live_positions(
    tracked sample: &bitmap_inventory::samples, structural: Option<nat>,
    positions: Map<(nat, nat), OccupationId>,
) -> (accounts: Map<nat, (nat, nat)>)
    requires
        sample.value().valid(),
        covers_occupations(Revision::of(*sample), structural, positions),
    ensures
        record_accounts(sample.value().occupied, structural, accounts),
        accounts.values().subset_of(positions.dom()),
        forall|id: nat| #[trigger] accounts.dom().contains(id) ==>
            positions[accounts[id]] == (OccupationId {
                inventory: sample.instance_id(), index: id, birth: sample.value().occupations[id],
            }),
{
    let snapshot = sample.value();
    let billed = if structural.is_some() {
        snapshot.occupied.remove(structural.unwrap())
    } else {
        snapshot.occupied
    };
    let choose_payer = |id: nat| choose|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
        && positions[payer] == (OccupationId { inventory: sample.instance_id(), index: id, birth: snapshot.occupations[id] });
    let accounts = Map::new(billed, choose_payer);
    assert(accounts.dom() =~= billed);
    assert forall|id: nat| #[trigger] accounts.dom().contains(id) implies {
        &&& positions.dom().contains(accounts[id])
        &&& positions[accounts[id]] == (OccupationId {
            inventory: sample.instance_id(), index: id, birth: snapshot.occupations[id],
        })
    } by {
        assert(snapshot.occupied.contains(id) && Some(id) != structural);
        assert(accounts[id] == choose_payer(id));
    }
    assert forall|a: nat, b: nat| accounts.dom().contains(a) && accounts.dom().contains(b)
        && #[trigger] accounts[a] == #[trigger] accounts[b] implies a == b by {
        assert(positions[accounts[a]].index == a && positions[accounts[b]].index == b);
    }
    assert(accounts.values().subset_of(positions.dom())) by {
        assert forall|payer: (nat, nat)| #[trigger] accounts.values().contains(payer)
            implies positions.dom().contains(payer) by {
            let id = choose|id: nat| accounts.dom().contains(id) && #[trigger] accounts[id] == payer;
            assert(positions.dom().contains(accounts[id]));
        }
    }
    accounts
}

proof fn count_records(
    occupied: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    positions: Set<(nat, nat)>,
)
    requires record_accounts(occupied, structural, accounts), accounts.values().subset_of(positions),
    ensures occupied.len() <= positions.len() + if structural.is_some() { 1nat } else { 0nat },
{
    accounts.lemma_injective_values_len();
    subset_count(accounts.values(), positions);
}

pub(in crate::pool::banked_lifo) open spec fn occupied_prefix(
    occupied: Set<nat>, cutoff: nat,
) -> Set<nat> {
    occupied.intersect(Set::<nat>::range(0, cutoff))
}

proof fn prefix_has_room(occupied: Set<nat>, cutoff: nat)
    requires occupied.len() < cutoff,
    ensures
        occupied_prefix(occupied, cutoff).len() < cutoff,
        exists|id: nat| id < cutoff && !#[trigger] occupied.contains(id),
{
    subset_count(occupied_prefix(occupied, cutoff), occupied);
    if forall|id: nat| id < cutoff ==> #[trigger] occupied.contains(id) {
        let prefix = Set::<nat>::range(0, cutoff);
        assert(prefix.subset_of(occupied));
        subset_count(prefix, occupied);
        assert(prefix.len() == cutoff);
    }
}

pub(in crate::pool::banked_lifo) open spec fn authenticated(
    ids: &FreeIds, sample: bitmap_inventory::samples,
) -> bool {
    &&& sample.instance_id() == ids.inventory_id()
    &&& sample.key() == sample.value().revision
    &&& sample.value().valid()
}

/// Gets the physical first sample underlying a completed, unchanged revision.
pub(in crate::pool::banked_lifo) proof fn stable_sample(
    ids: &FreeIds, bound: usize, tracked checks: &Map<nat, WordObservation>, sweep: SweepResult,
) -> (tracked sample: bitmap_inventory::samples)
    requires
        ids.wf(), 0 < bound <= ids.capacity(),
        ids.missed(bound, ceil_words(bound as nat), *checks), ids.completed(bound, *checks, sweep),
        sweep.later.is_none(),
    ensures authenticated(ids, sample), Revision::of(sample) == sweep.first,
{
    assert(ceil_words(bound as nat) > 0);
    ids.missed_word(bound, ceil_words(bound as nat), *checks, 0);
    let tracked first = checks.tracked_borrow(0);
    first.snapshot.clone()
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn quota_layout_facts(&self, capacity: u32) -> bool {
        let size = capacity as nat;
        &&& self.encoding.wf() && self.encoding.capacity() == capacity
        &&& self.records@.len() == 2 * size
        &&& self.epochs@.len() == 3 * size
        &&& self.free_records.wf() && self.free_records.capacity() == self.records@.len()
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == self.epochs@.len()
    }

    pub(in crate::pool) closed spec fn quota_layout(&self, capacity: u32) -> bool {
        self.quota_layout_facts(capacity)
    }

    pub(in crate::pool::banked_lifo) proof fn project_quota_layout(&self, capacity: u32)
        ensures self.quota_layout(capacity) == self.quota_layout_facts(capacity),
    {
    }

    /// A stable bounded miss contradicts the quota at the same bitmap revision
    /// when the head's checked positions cover the live occupations.
    pub(in crate::pool::banked_lifo) proof fn no_stable_record_miss(
        &self, available: u32, tracked census: &CohortCensus,
        source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), root: CohortRoots::messages,
        excluded: Set<nat>, structural: Option<nat>, positions: Map<(nat, nat), OccupationId>,
        tracked checks: &Map<nat, WordObservation>, sweep: SweepResult,
    )
        requires
            self.quota_layout(self.capacity()), 0 < available <= self.capacity(),
            source.records == &self.free_records,
            census.at(source, head, self.capacity(), census.available().len() as u32, root),
            census.available().subset_of(excluded) && excluded.len() == available,
            excluded.subset_of(Set::<nat>::range(0, self.capacity() as nat)),
            positions.dom().subset_of(record_positions(
                Set::<nat>::range(0, self.capacity() as nat).difference(excluded))),
            covers_occupations(Revision::of(census.records()), structural, positions),
            Revision::of(census.records()) == sweep.first && sweep.later.is_none(),
            {
                let bound = self.encoding.physical_bound(available) as usize;
                &&& self.free_records.missed(bound, ceil_words(bound as nat), *checks)
                &&& self.free_records.completed(bound, *checks, sweep)
                &&& sweep.witnessed(self.free_records.inventory_id(), bound as nat)
            },
        ensures false,
    {
        self.project_quota_layout(self.capacity());
        let bound = self.encoding.physical_bound(available) as usize;
        let tracked sample = stable_sample(&self.free_records, bound, checks, sweep);
        let accounts = account_live_positions(&sample, structural, positions);
        self.record_prefix_has_room(available, &sample, excluded, structural, accounts);
        let vacant = choose|id: nat| id < bound && !#[trigger] sample.value().occupied.contains(id);
        assert(sweep.first.snapshot.occupied.contains(vacant));
    }

    /// Counts the records for a positive availability row at the sampled revision.
    pub(in crate::pool::banked_lifo) proof fn record_prefix_has_room(
        &self, available: u32, tracked sample: &bitmap_inventory::samples,
        excluded: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    )
        requires
            self.quota_layout(self.encoding.capacity()), 0 < available <= self.encoding.capacity(),
            authenticated(&self.free_records, *sample),
            excluded.subset_of(Set::<nat>::range(0, self.encoding.capacity() as nat)),
            excluded.len() == available,
            record_accounts(sample.value().occupied, structural, accounts),
            accounts.values().subset_of(record_positions(
                Set::<nat>::range(0, self.encoding.capacity() as nat).difference(excluded))),
        ensures
            sample.value().occupied.len() <= 2 * (self.encoding.capacity() - available) + 1,
            occupied_prefix(sample.value().occupied, self.encoding.physical_bound(available) as nat).len()
                < self.encoding.physical_bound(available),
            exists|id: nat| id < self.encoding.physical_bound(available)
                && !#[trigger] sample.value().occupied.contains(id),
    {
        let size = self.encoding.capacity() as nat;
        let slots = Set::<nat>::range(0, size);
        let actors = slots.difference(excluded);
        count_remaining(slots, excluded);
        count_record_positions(actors);
        count_records(sample.value().occupied, structural, accounts, record_positions(actors));
        prefix_has_room(sample.value().occupied, self.encoding.physical_bound(available) as nat);
    }

    /// Counts the records for the zero row with the requester's position still unused.
    pub(in crate::pool::banked_lifo) proof fn record_zero_row_has_room(
        &self, tracked sample: &bitmap_inventory::samples, requester: (nat, nat),
        structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    )
        requires
            self.quota_layout(self.encoding.capacity()),
            authenticated(&self.free_records, *sample),
            requester.0 < self.encoding.capacity() && requester.1 < 2,
            record_accounts(sample.value().occupied, structural, accounts),
            accounts.values().subset_of(record_positions(Set::<nat>::range(0, self.encoding.capacity() as nat))),
            !accounts.values().contains(requester),
            structural.is_some() ==> !accounts.values().contains((requester.0, (1 - requester.1) as nat)),
        ensures
            sample.value().occupied.len() < 2 * self.encoding.capacity(),
            occupied_prefix(sample.value().occupied, self.encoding.physical_bound(0) as nat).len()
                < self.encoding.physical_bound(0),
            exists|id: nat| id < self.encoding.physical_bound(0)
                && !#[trigger] sample.value().occupied.contains(id),
    {
        let slots = Set::<nat>::range(0, self.encoding.capacity() as nat);
        let positions = record_positions(slots);
        count_record_positions(slots);
        assert(slots.contains(requester.0));
        record_position_present(slots, requester);
        let available_positions = positions.remove(requester);
        if structural.is_some() {
            let other = (requester.0, (1 - requester.1) as nat);
            record_position_present(slots, other);
            assert(available_positions.contains(other));
            count_records(sample.value().occupied, structural, accounts, available_positions.remove(other));
        } else {
            count_records(sample.value().occupied, structural, accounts, available_positions);
        }
        prefix_has_room(sample.value().occupied, self.encoding.physical_bound(0) as nat);
    }

    /// Counts epochs while the requester still holds its direct charge.
    pub(in crate::pool::banked_lifo) proof fn epoch_prefix_has_room(
        &self, tracked sample: &bitmap_inventory::samples, requester: nat,
        tracked direct: &epoch_charges::slots, charges: Map<nat, nat>,
    )
        requires
            self.quota_layout(self.encoding.capacity()),
            authenticated(&self.free_epochs, *sample),
            requester < self.encoding.capacity(),
            direct.instance_id() == self.backing_budget(),
            direct.element() == 2 * self.encoding.capacity() + requester,
            charges.dom() == sample.value().occupied && charges.is_injective(),
            charges.values().subset_of(Set::<nat>::range(0, self.epochs@.len())),
            !charges.values().contains(direct.element() as nat),
        ensures
            sample.value().occupied.len() < self.epochs@.len() == 3 * self.encoding.capacity(),
            charges.values().intersect(Set::<nat>::range(0, (2 * self.encoding.capacity()) as nat)).len()
                <= 2 * self.encoding.capacity(),
            charges.values().intersect(Set::<nat>::range(
                (2 * self.encoding.capacity()) as nat, self.epochs@.len())).len() < self.encoding.capacity(),
            occupied_prefix(sample.value().occupied, self.epochs@.len()).len() < self.epochs@.len(),
            exists|id: nat| id < self.epochs@.len() && !#[trigger] sample.value().occupied.contains(id),
    {
        let size = self.encoding.capacity() as nat;
        let record_positions = Set::<nat>::range(0, (2 * size) as nat);
        let direct_positions = Set::<nat>::range((2 * size) as nat, self.epochs@.len());
        let positions = Set::<nat>::range(0, self.epochs@.len());
        let reserved = direct.element() as nat;
        assert(direct_positions.contains(reserved) && positions.contains(reserved));
        assert(record_positions.len() == 2 * size && direct_positions.len() == size);
        subset_count(charges.values().intersect(record_positions), record_positions);
        subset_count(charges.values().intersect(direct_positions), direct_positions.remove(reserved));
        charges.lemma_injective_values_len();
        subset_count(charges.values(), positions.remove(reserved));
        prefix_has_room(sample.value().occupied, self.epochs@.len());
    }
}

} // verus!
