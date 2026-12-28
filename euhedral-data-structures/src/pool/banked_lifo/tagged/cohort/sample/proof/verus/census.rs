// verus: proven
//! Bitmap occupations and the actor roster at a cohort head sample.

use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, CountDebit, MemberKey, ReleaseRight,
    same_member_units,
};
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtInvariant, DebtKey, DebtPayment,
};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::proposal_custody::{ProposalSample, SponsoredProposal};
use crate::pool::banked_lifo::trusted::refs_model::{DebtAcknowledgment, ReferenceUnits};
use crate::pool::banked_lifo::trusted::rejected_records::{
    RejectedKey, RejectedRecord, RejectedRow, rejected_lanes_match,
};
use crate::pool::banked_lifo::trusted::root_records::exact_debt;
use crate::pool::banked_lifo::trusted::slot_actor_custody::{
    RosterCustody, StoredRoster, head_actor_storage,
};
use crate::pool::banked_lifo::trusted::slot_actor_roster::{RosterInvariant, registered_roster};
use crate::pool::banked_lifo::trusted::slot_actors::{
    ActorPhase, ParkedActors, RawActorRight, RawLane, SlotActor, SlotActorCatalog, members_of,
};
use crate::pool::banked_lifo::trusted::{
    CohortRoots, MetadataKey, UniqueKeyValueToken, lemma_len_subset,
};

pub(in crate::pool::banked_lifo) use super::member_census::{HeldMember, MemberCensus};
pub(in crate::pool::banked_lifo) use super::outstanding::{
    OutstandingLane, OutstandingPosition, OutstandingSponsor,
};
pub(in crate::pool::banked_lifo) use super::payment_history::PaymentHistory;
use super::predecessors::PredecessorCensus;
use super::raw_lanes::RawLaneSnapshot;
pub(in crate::pool::banked_lifo) use super::survivors::{MemberPosition, MemberSurvivor};

verus! {

pub(in crate::pool::banked_lifo) type ActivePin<'a> = (
    &'a ReferenceCount, &'a ReferenceUnits, Ghost<ThreadView>, OpenInvariantCredit,
);

pub(in crate::pool::banked_lifo) tracked struct CensusSource<'a> {
    pub tracked records: &'a FreeIds,
    pub tracked epochs: &'a FreeIds,
    pub tracked roster: &'a RosterInvariant,
    pub tracked backing: &'a BackingInvariant,
    pub tracked debts: &'a DebtInvariant,
    pub tracked sponsor: Option<OutstandingSponsor<'a>>,
    pub tracked survivor: Option<MemberSurvivor<'a>>,
    pub tracked history: Option<PaymentHistory<'a>>,
    pub tracked floor: Option<&'a bitmap_inventory::samples>,
    pub tracked previous_scan: Option<&'a bitmap_inventory::samples>,
    pub tracked completed: Option<&'a ReleaseRight>,
    pub tracked holder: Option<HeldMember<'a>>,
    pub tracked candidate: Option<&'a SlotActor>,
    pub tracked raw: Option<&'a RawActorRight>,
    pub tracked rejected: Option<&'a RejectedRow>,
    pub tracked proposal: Option<&'a SponsoredProposal>,
    pub tracked payment: Option<&'a DebtPayment>,
    pub tracked winner: Option<&'a DebtAcknowledgment>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortCensus {
    tracked epochs: bitmap_inventory::samples,
    ghost head: (InstanceId, nat, InstanceId),
    ghost root: CohortRoots::messages,
    tracked actors: RawLaneSnapshot,
    ghost available: Set<nat>,
    tracked proposals: ProposalSample,
    tracked predecessors: PredecessorCensus,
    ghost outstanding: Option<OutstandingPosition>,
    ghost member: Option<MemberPosition>,
    ghost memberships: MemberCensus,
}

impl CensusSource<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        iset![self.records.inventory_namespace(), self.epochs.inventory_namespace(), self.roster.namespace(),
            self.backing.namespace(), self.debts.namespace()]
    }

    pub(in crate::pool::banked_lifo) open spec fn pin_spaces(self, pin: Option<ActivePin<'_>>) -> ISet<int> {
        self.namespaces().union(if pin.is_some() { iset![pin.unwrap().0.namespace()] } else { iset![] })
    }

    pub(in crate::pool::banked_lifo) open spec fn allows_pin(self, pin: Option<ActivePin<'_>>, catalog: InstanceId) -> bool {
        pin.is_some() ==> {
            let (record, unit, view, _) = pin.unwrap();
            &&& record.wf() && record.slot_catalog().0 == catalog
            &&& record.namespace() != self.backing.namespace()
            &&& unit.acquired(record, view@, 1) && unit.raw_actor().is_some()
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_proposal(self, claim: SponsoredProposal) -> bool {
        &&& self.records.proposal_registry().is_some()
        &&& claim.custody() == self.records.proposal_registry().unwrap().2
        &&& claim.occupation().inventory == self.records.inventory_id()
    }

    pub(in crate::pool::banked_lifo) open spec fn authority_visible(self, entered: ThreadView) -> bool {
        &&& self.sponsor.is_some() ==> entered.contains(self.sponsor.unwrap().view())
        &&& self.survivor.is_some() ==> entered.contains(self.survivor.unwrap().view())
        &&& self.holder.is_some() ==> entered.contains(self.holder.unwrap().view())
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(
        self, records: InstanceId, epoch_keys: Map<nat, MetadataKey>,
        catalog: InstanceId, capacity: u32, head_ns: int, backing: InstanceId, debts: InstanceId,
    ) -> bool {
        let record_ns = self.records.inventory_namespace();
        let epoch_ns = self.epochs.inventory_namespace();
        let roster_ns = self.roster.namespace();
        &&& self.records.wf() && self.records.start_id() == records
        &&& self.records.proposal_registry().is_some()
        &&& (self.records.proposal_registry().unwrap().0, self.records.proposal_registry().unwrap().1) == (catalog, backing)
        &&& self.epochs.wf() && self.epochs.keys() == epoch_keys
        &&& self.roster.constant() == (catalog, capacity)
        &&& self.backing.constant().1 == backing && self.backing.constant().2 == catalog
        &&& self.backing.namespace() != record_ns && self.backing.namespace() != epoch_ns
        &&& self.backing.namespace() != roster_ns && self.backing.namespace() != head_ns
        &&& record_ns != epoch_ns && record_ns != roster_ns && epoch_ns != roster_ns
        &&& head_ns != record_ns && head_ns != epoch_ns && head_ns != roster_ns
        &&& self.sponsor.is_some() ==> self.sponsor.unwrap().registered(records, backing, catalog)
        &&& self.survivor.is_some() ==> self.survivor.unwrap().registered(records, backing, catalog)
        &&& self.holder.is_some() ==> self.holder.unwrap().registered(backing, catalog)
        &&& self.completed.is_some() ==> self.completed.unwrap().instance_id() == backing
        &&& self.history.is_some() ==> self.history.unwrap().registered(debts, self.records.inventory_id())
        &&& self.previous_scan.is_some() ==> self.previous_scan.unwrap().instance_id() == self.records.inventory_id()
        &&& self.floor.is_some() ==> self.history.is_none() && self.floor.unwrap().instance_id() == self.records.inventory_id()
        &&& self.candidate.is_some() ==> self.candidate.unwrap().instance_id() == catalog
            && self.candidate.unwrap().value().can_sponsor_record()
        &&& self.raw.is_some() ==> self.raw.unwrap().instance_id() == catalog
        &&& self.rejected.is_some() ==> self.rejected.unwrap().instance_id() == backing
        &&& self.proposal.is_some() ==> self.owns_proposal(*self.proposal.unwrap())
        &&& self.payment.is_some() ==> self.payment.unwrap().instance_id() == debts
        &&& self.debts.constant() == (records, debts, backing)
        &&& self.debts.namespace() != head_ns
        &&& self.debts.namespace() != roster_ns && self.debts.namespace() != self.backing.namespace()
    }

    /// Match the bitmap sample to the same predecessor ledger and any
    /// earlier authenticated floor before projecting per-actor positions.
    proof fn read_records(
        tracked &self, tracked backing: &BackingState, tracked catalog: &SlotActorCatalog,
        tracked parked: &ParkedActors, tracked anchor: &CensusAnchor,
        tracked debt: Option<&DebtCommitted>, tracked debt_credit: OpenInvariantCredit,
        tracked record_credit: OpenInvariantCredit,
    ) -> (tracked observed: (ProposalSample, PredecessorCensus))
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            self.records.wf(), self.records.proposal_registry().is_some(),
            self.records.proposal_registry().unwrap().0 == catalog.id(), parked.instance_id() == catalog.id(),
            self.records.proposal_registry().unwrap().1 == backing.0.id(),
            backing.0.id() == self.debts.constant().2, backing.1.0.instance_id() == backing.0.id(),
            backing.0.catalog() == catalog.id(),
            backing.1.1.1.1.0.instance_id() == backing.0.id(),
            BackingPred::accounted_raw(BackingPred::lane_accounts(*backing)),
            self.history.is_some() ==> self.history.unwrap().registered(self.debts.constant().1, self.records.inventory_id()),
            self.previous_scan.is_some() ==> self.previous_scan.unwrap().instance_id() == self.records.inventory_id(),
            self.floor.is_some() ==> self.history.is_none() && self.floor.unwrap().instance_id() == self.records.inventory_id(),
            self.proposal.is_some() ==> self.owns_proposal(*self.proposal.unwrap()),
            self.payment.is_some() ==> self.payment.unwrap().instance_id() == self.debts.constant().1,
            exact_debt(if debt.is_some() { Some(*debt.unwrap()) } else { None }, anchor.root().value(), self.debts.constant().1),
        ensures
            forall|key: MemberKey| #[trigger] backing.1.0.value().assigned.dom().contains(key) ==> {
                let rows = backing.1.0.value();
                let original = rows.assigned[key];
                Revision::of(observed.0.records()).has_occupation(original.occupation()) ==> {
                    if rows.unit_of(key).is_some() {
                        &&& rows.counted_units().dom().contains(key)
                        &&& same_member_units(original, rows.counted_units()[key])
                    } else {
                        backing.1.1.1.1.0.value().covered(CountDebit::member_only(key, original))
                    }
                }
            },
            forall|key: DebtKey| #[trigger] observed.1.ledger().discharged.dom().contains(key) ==> {
                let done = observed.1.ledger().discharged[key];
                Revision::of(observed.0.records()).has_occupation(done.units().occupation()) ==>
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
            },
            observed.0.records().instance_id() == self.records.inventory_id(),
            observed.0.records().key() == observed.0.records().value().revision,
            observed.0.records().value().valid(),
            observed.0.records().value().registered_claims(self.records.capacity() as nat, self.records.locations()),
            observed.0.book() == self.records.proposal_registry().unwrap().2,
            observed.0.parked() == parked.value(), observed.0.projects(catalog.capacity()),
            observed.0.in_first_positions(observed.1.first_positions()),
            observed.0.complete(backing.1.0.value().rejected),
            observed.0.accounts_raw(backing.1.1.1.0.value()),
            observed.0.accounts() == backing.1.1.1.1.0.value().accounts,
            forall|index: nat| #[trigger] observed.0.installed().dom().contains(index)
                ==> backing.1.1.1.1.0.value().identifies(observed.0.installed()[index].identity),
            backing.1.1.1.1.0.value().retirements_at(Revision::of(observed.0.records())),
            PredecessorCensus::witnessed_replacements(observed.1.ledger(), backing.1.1.1.1.0.value()),
            self.previous_scan.is_some() ==> self.previous_scan.unwrap().key() <= observed.0.records().key(),
            self.floor.is_some() ==> FreeIds::follows_floor(*self.floor.unwrap(), Revision::of(observed.0.records())),
            self.floor.is_some() ==> self.floor.unwrap().key() == self.floor.unwrap().value().revision,
            self.proposal.is_some() ==> observed.0.holds(*self.proposal.unwrap()),
            observed.1.at(anchor.root(), observed.0.records(), self.debts.constant()),
            observed.1.payers_at(catalog.id(), catalog.capacity(), parked.value()),
            observed.1.first_positions() == backing.1.0.value().first_positions,
            self.payment.is_some() ==> observed.1.holds_payment(*self.payment.unwrap()),
            observed.1.confirms(self.winner, anchor.root()),
            self.history.is_some() ==> self.history.unwrap().seen(observed.1.ledger(), Revision::of(observed.0.records())),
        opens_invariants [self.records.inventory_namespace(), self.debts.namespace()]
    {
        let tracked records = self.records.inventory();
        let root = anchor.root();
        let tracked (floor, history) = if self.history.is_some() {
            let tracked earlier = self.history.tracked_borrow();
            earlier.project_registry(self.debts.constant().1, self.records.inventory_id());
            (earlier.floor(), Some(earlier.evidence()))
        } else { (self.floor, None) };
        let tracked (selected, receipts) = PredecessorCensus::read(anchor, self.debts, debt,
            history, self.payment, self.winner, backing, catalog, parked, debt_credit);
        let tracked proposals = records.sample_proposals(record_credit, backing, catalog, parked, floor, self.previous_scan, self.proposal,
            selected.ledger(), &receipts);
        let tracked predecessors = selected.attach(proposals.records(), self.winner);
        if self.history.is_some() {
            let earlier = self.history.unwrap();
            predecessors.project(root, proposals.records(), self.debts.constant());
            earlier.observe(predecessors.ledger(), Revision::of(proposals.records()), self.debts.constant().0);
        }
        (proposals, predecessors)
    }

    /// Match every member row and any completion handed to this caller
    /// while the same backing and roster are open.
    proof fn read_members(
        tracked &self, tracked records: &bitmap_inventory::samples, tracked catalog: &SlotActorCatalog,
        tracked backing: &BackingState, tracked parked: &ParkedActors,
    ) -> (memberships: MemberCensus)
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            backing.0.catalog() == catalog.id(), parked.instance_id() == catalog.id(),
            self.holder.is_some() ==> self.holder.unwrap().registered(backing.0.id(), catalog.id()),
            self.completed.is_some() ==> self.completed.unwrap().instance_id() == backing.0.id(),
        ensures
            memberships.projects(*records, catalog.capacity(), parked.value()), memberships.covered(),
            memberships.enrolled() == backing.1.1.0.1.value(),
            memberships.ledger() == backing.1.0.value().counted_units(),
            memberships.members().dom().disjoint(backing.1.1.1.0.value().dom()),
            self.completed.is_some() ==> memberships.ledger().get(self.completed.unwrap().key()) == self.completed.unwrap().value(),
            self.holder.is_some() ==> memberships.holds(self.holder.unwrap())
                && !backing.1.1.1.0.value().dom().contains(self.holder.unwrap().actor().key()),
    {
        let memberships = MemberCensus::read(records, catalog, backing, parked);
        if self.completed.is_some() {
            memberships.hold_completed(self.completed.tracked_unwrap(), backing);
        }
        if self.holder.is_some() {
            memberships.hold(self.holder.tracked_borrow(), catalog, backing);
        }
        memberships
    }

    proof fn read_pin(tracked &self, tracked backing: &BackingState, tracked pin: Option<ActivePin<'_>>)
        requires
            self.allows_pin(pin, backing.1.1.0.0.id()),
            backing.1.1.1.0.instance_id() == backing.1.1.0.0.id(),
        ensures
            pin.is_some() ==> {
                let unit = pin.unwrap().1;
                backing.1.1.1.0.value().get(unit.raw_actor().unwrap()) == Some(RawLane::of(unit.publication.value().binding, unit.birth))
            },
        opens_invariants (if pin.is_some() { iset![pin.unwrap().0.namespace()] } else { iset![] })
    {
        if pin.is_some() {
            let tracked (record, unit, view, credit) = pin.tracked_unwrap();
            record.pin_in_census(backing, unit, view@, credit);
        }
    }

    proof fn read_positions(
        tracked &self, predecessors: PredecessorCensus, root: CohortRoots::messages,
        tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, tracked backing: &BackingState,
    ) -> (positions: (Option<OutstandingPosition>, Option<MemberPosition>))
        requires
            self.sponsor.is_some() ==> self.sponsor.unwrap().registered(
                self.records.start_id(), self.backing.constant().1, catalog.id()),
            self.survivor.is_some() ==> self.survivor.unwrap().registered(
                self.records.start_id(), self.backing.constant().1, catalog.id()),
            parked.instance_id() == catalog.id(), backing.1.1.1.0.instance_id() == catalog.id(),
        ensures
            positions.0.is_some() == (predecessors.root_outstanding(root.value()).is_some()
                && self.sponsor.is_some() && self.sponsor.unwrap().lane(root.value()).is_some()),
            positions.0.is_some() ==> {
                let charge = positions.0.unwrap();
                &&& charge.position == (self.sponsor.unwrap().actor().key(), 0nat)
                &&& charge.position.0 < catalog.capacity() && !parked.value().dom().contains(charge.position.0)
                &&& Some((charge.key, charge.occupation)) == predecessors.root_outstanding(root.value())
                &&& Some(charge.lane) == self.sponsor.unwrap().lane(root.value())
            },
            positions.1 == if self.survivor.is_some() { self.survivor.unwrap().position(predecessors) } else { None },
            positions.1.is_some() ==> {
                let actor = positions.1.unwrap().actor;
                &&& actor < catalog.capacity() && !parked.value().dom().contains(actor)
                &&& !backing.1.1.1.0.value().dom().contains(actor)
            },
    {
        let outstanding = if self.sponsor.is_some() {
            self.sponsor.tracked_borrow().project(predecessors, root.value(), catalog, parked)
        } else {
            None
        };
        let member = if self.survivor.is_some() {
            self.survivor.tracked_borrow().project(predecessors, self.records.start_id(),
                self.backing.constant().1, catalog, parked, &backing.1.1.1.0)
        } else { None };
        (outstanding, member)
    }

    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn sample(
        tracked &self, tracked storage: &head_actor_storage::Instance, tracked roster: &mut RosterCustody, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, tracked anchor: CensusAnchor,
        tracked debt: Option<&DebtCommitted>, tracked debt_credit: OpenInvariantCredit,
        tracked actor_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
        tracked epoch_credit: OpenInvariantCredit, tracked backing_credit: OpenInvariantCredit,
        tracked applicant: Option<SlotActor>, tracked pin: Option<ActivePin<'_>>,
    ) -> (tracked result: (CohortCensus, Option<SlotActor>))
        requires
            self.allows_pin(pin, head.0),
            applicant.is_some() ==> applicant.unwrap().instance_id() == head.0 && applicant.unwrap().value().can_sponsor_record(),
            self.records.wf(), self.epochs.wf(),
            self.roster.constant() == (head.0, capacity),
            self.backing.constant().2 == head.0, self.debts.constant().2 == self.backing.constant().1,
            self.records.proposal_registry().is_some(), self.records.proposal_registry().unwrap().0 == head.0,
            self.records.proposal_registry().unwrap().1 == self.backing.constant().1,
            self.backing.namespace() != self.records.inventory_namespace(),
            self.backing.namespace() != self.epochs.inventory_namespace(),
            self.backing.namespace() != self.roster.namespace(),
            self.records.inventory_namespace() != self.epochs.inventory_namespace(),
            self.roster.namespace() != self.records.inventory_namespace(),
            self.roster.namespace() != self.epochs.inventory_namespace(),
            self.sponsor.is_some() ==> self.sponsor.unwrap().registered(
                self.records.start_id(), self.backing.constant().1, head.0),
            self.survivor.is_some() ==> self.survivor.unwrap().registered(
                self.records.start_id(), self.backing.constant().1, head.0),
            self.holder.is_some() ==> self.holder.unwrap().registered(self.backing.constant().1, head.0),
            self.completed.is_some() ==> self.completed.unwrap().instance_id() == self.backing.constant().1,
            self.history.is_some() ==> self.history.unwrap().registered(self.debts.constant().1, self.records.inventory_id()),
            self.previous_scan.is_some() ==> self.previous_scan.unwrap().instance_id() == self.records.inventory_id(),
            self.floor.is_some() ==> self.history.is_none() && self.floor.unwrap().instance_id() == self.records.inventory_id(),
            self.candidate.is_some() ==> self.candidate.unwrap().instance_id() == head.0
                && self.candidate.unwrap().value().can_sponsor_record(),
            self.raw.is_some() ==> self.raw.unwrap().instance_id() == head.0,
            self.rejected.is_some() ==> self.rejected.unwrap().instance_id() == self.backing.constant().1,
            self.proposal.is_some() ==> self.owns_proposal(*self.proposal.unwrap()),
            self.payment.is_some() ==> self.payment.unwrap().instance_id() == self.debts.constant().1,
            old(roster).instance_id() == storage.id(), old(roster).roster().is_some(),
            old(roster).covers(self.backing.constant().1, head.1, anchor.root().value().identity, anchor.root().value().publication),
            ({
                let held = old(roster).roster().unwrap();
                &&& held.0.id() == head.0 && held.0.capacity() == capacity
                &&& registered_roster(held.0, head.1, head.2, held.1, held.2)
                &&& held.1.dom().len() == available
            }),
            self.debts.namespace() != self.roster.namespace() && self.debts.namespace() != self.backing.namespace(),
            exact_debt(if debt.is_some() { Some(*debt.unwrap()) } else { None }, anchor.root().value(), self.debts.constant().1),
        ensures
            *final(roster) == *old(roster),
            result.0.at(*self, head, capacity, available, anchor.root()),
            result.1 == applicant, applicant.is_some() ==> result.0.requester_free(applicant.unwrap(), capacity),
            result.0.observes_pin(pin),
            result.0.ready_to_allocate() ==> result.0.witnessed_roles(capacity),
        opens_invariants self.pin_spaces(pin)
    {
        let tracked epochs = self.epochs.inventory();
        let tracked sampled;
        let tracked returned;
        let root = anchor.root();
        open_atomic_invariant_in_proof!(backing_credit => self.backing.inner() => backing => {
            BackingPred::opened(self.backing.constant(), &backing);
            storage.current_root(roster, &backing, head.1, head.2, root.value().identity, root.value().publication);
            let tracked held = storage.read(roster);
            self.read_pin(&backing, pin);
            open_atomic_invariant_in_proof!(actor_credit => self.roster.inner() => current => {
                let tracked (proposals, predecessors) = self.read_records(&backing, &held.0, &current.1,
                    &anchor, debt, debt_credit, record_credit);
                let tracked epochs = epochs.sample_current(epoch_credit);
                let (outstanding, member) = self.read_positions(predecessors, root, &held.0, &current.1, &backing);
                let memberships = self.read_members(proposals.borrow_records(), &held.0, &backing, &current.1);
                returned = inspect_applicant(applicant, &held.0, &current.1, &backing,
                    memberships, proposals.records());
                let tracked actors = RawLaneSnapshot::read(anchor, &held.0, &backing, &current.1, self.raw, self.rejected);
                sampled = CohortCensus { epochs, head, root, actors, available: held.1.actors().dom(), proposals, predecessors, outstanding, member, memberships };
                reveal(CohortCensus::members_lane_free);
                reveal(CohortCensus::holder_lane_free);
                assert(sampled.proposal_positions_match(capacity));
                assert(sampled.observes_pin(pin));
                sampled.confirm_roster(held, &current.1, self.candidate, capacity);
                assert(sampled.raw_lanes().dom().disjoint(sampled.available())) by {
                    assert forall|id: nat| #[trigger] sampled.available().contains(id) implies !sampled.raw_lanes().dom().contains(id) by {
                        assert(sampled.parked().dom().contains(id));
                    }
                }
                assert(applicant.is_some() ==> sampled.requester_free(applicant.unwrap(), capacity));
                assert(sampled.member_remainder_at(self.survivor, capacity));
                assert(sampled.outstanding_at(self.sponsor, capacity));
                assert(sampled.members_lane_free());
                assert(sampled.holder_lane_free(*self));
                assert(sampled.at(*self, head, capacity, available, root));
                if sampled.ready_to_allocate() {
                    BackingPred::authenticate_roles(&backing, &held.0, &current.1);
                    let book = backing.1.1.1.1.0.value();
                    let ledger = backing.1.0.value();
                    sampled.predecessors().project(root, sampled.records(), self.debts.constant());
                    sampled.project_proposals(sampled.proposal_book(), capacity);
                    assert(sampled.roles_at(book, ledger, capacity));
                    assert(sampled.payments_at(*self, book));
                    sampled.bill_records(*self, book, ledger, capacity);
                }
            });
        });
        (sampled, returned)
    }
}

/// Inspect the applicant's own affine position while both ledgers are open.
proof fn inspect_applicant(
    tracked applicant: Option<SlotActor>, tracked catalog: &SlotActorCatalog,
    tracked parked: &ParkedActors, tracked backing: &BackingState,
    memberships: MemberCensus, records: bitmap_inventory::samples,
) -> (tracked returned: Option<SlotActor>)
    requires
        applicant.is_some() ==> applicant.unwrap().instance_id() == catalog.id()
            && applicant.unwrap().value().can_sponsor_record(),
        parked.instance_id() == catalog.id(),
        BackingPred::well_formed(*backing, backing.0.id()), backing.0.catalog() == catalog.id(),
        memberships.projects(records, catalog.capacity(), parked.value()),
        memberships.enrolled() == backing.1.1.0.1.value(),
    ensures
        returned == applicant,
        applicant.is_some() ==> {
            let actor = applicant.unwrap();
            let id = actor.key();
            &&& id < catalog.capacity() && !parked.value().dom().contains(id)
            &&& !backing.1.0.value().first_positions.dom().contains(id)
            &&& matches!(actor.value(), ActorPhase::Reserved(_)) ==> !memberships.enrolled().dom().contains(id)
                && memberships.second_position(id).is_none()
        },
{
    if applicant.is_some() {
        let tracked mut actor = applicant.tracked_unwrap();
        let id = actor.key();
        catalog.candidate_unparked(id, actor.value(), &actor, parked);
        if matches!(actor.value(), ActorPhase::Reserved(_)) {
            catalog.requester_unenrolled(id, actor.value(), &actor, &backing.1.1.0.1);
            assert(!memberships.enrolled().dom().contains(id));
            if memberships.second_position(id).is_some() {
                memberships.project_second_position(records, catalog.capacity(), parked.value(), id);
                assert(false);
            }
        }
        if backing.1.0.value().first_positions.dom().contains(id) {
            let tracked stored = backing.0.borrow_first_actor(id, &backing.1.0);
            actor.unique(stored);
            assert(false);
        }
        Some(actor)
    } else { None }
}

impl CohortCensus {
    /// A candidate is not available and cannot be reserved from a full roster.
    proof fn confirm_roster(
        self, tracked held: &StoredRoster, tracked parked: &ParkedActors,
        tracked candidate: Option<&SlotActor>, capacity: u32,
    )
        requires
            self.parked() == parked.value(), self.available() == held.1.actors().dom(),
            held.0.capacity() == capacity, parked.instance_id() == held.0.id(),
            registered_roster(held.0, self.head().1, self.head().2, held.1.actors(), held.2),
            candidate.is_some() ==> candidate.unwrap().instance_id() == held.0.id()
                && candidate.unwrap().value().can_sponsor_record(),
        ensures
            self.available() == members_of(self.parked(), self.head().1),
            self.available().subset_of(Set::<nat>::range(0, capacity as nat)),
            candidate.is_some() ==> self.available().len() < capacity
                && !self.parked().dom().contains(candidate.unwrap().key()),
    {
        held.0.project_roster(self.head().1, self.head().2, held.1.actors(), &held.2, parked);
        let actors = Set::<nat>::range(0, capacity as nat);
        range_set_properties(0nat, capacity as nat);
        assert forall|actor: nat| #[trigger] self.available().contains(actor)
            implies actors.contains(actor) by {
            assert(held.1.actors().dom().contains(actor));
            assert(actor < capacity);
        }
        if candidate.is_some() {
            let tracked actor = candidate.tracked_unwrap();
            held.0.candidate_unparked(actor.key(), actor.value(), actor, parked);
            lemma_len_subset(self.available(), actors);
            if self.available().len() == capacity {
                self.full_roster(capacity);
                assert(self.parked().get(actor.key()) == Some(self.head().1));
                assert(false);
            }
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn observes_pin(self, pin: Option<ActivePin<'_>>) -> bool {
        pin.is_some() ==> {
            let unit = pin.unwrap().1;
            self.raw_lanes().get(unit.raw_actor().unwrap()) == Some(RawLane::of(unit.publication.value().binding, unit.birth))
        }
    }

    /// The linear applicant excludes an occupied proposal or payment row.
    /// A reserved push slot also excludes any enrolled member.
    pub(in crate::pool::banked_lifo) open spec fn requester_free(self, applicant: SlotActor, capacity: u32) -> bool {
        let id = applicant.key();
        &&& id < capacity && !self.parked().dom().contains(id)
        &&& !self.predecessors().first_positions().dom().contains(id)
        &&& matches!(applicant.value(), ActorPhase::Reserved(_)) ==> !self.memberships().enrolled().dom().contains(id)
            && self.second_position(id).is_none()
    }
}

impl CohortCensus {
    pub(in crate::pool::banked_lifo) closed spec fn head(self) -> (InstanceId, nat, InstanceId) { self.head }

    pub(in crate::pool::banked_lifo) closed spec fn root(self) -> CohortRoots::messages { self.root }

    pub(in crate::pool::banked_lifo) closed spec fn records(self) -> bitmap_inventory::samples { self.proposals.records() }

    pub(in crate::pool::banked_lifo) closed spec fn epochs(self) -> bitmap_inventory::samples { self.epochs }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.actors.parked() }

    pub(in crate::pool::banked_lifo) closed spec fn memberships(self) -> MemberCensus { self.memberships }

    pub(in crate::pool::banked_lifo) closed spec fn available(self) -> Set<nat> { self.available }

    pub(in crate::pool::banked_lifo) proof fn full_roster(self, capacity: u32)
        requires
            self.available() == members_of(self.parked(), self.head().1),
            self.available().subset_of(Set::<nat>::range(0, capacity as nat)),
            self.available().len() == capacity,
        ensures
            forall|actor: nat| actor < capacity ==>
                #[trigger] self.parked().get(actor) == Some(self.head().1),
    {
        let actors = Set::<nat>::range(0, capacity as nat);
        let available = self.available();
        range_set_properties(0nat, capacity as nat);
        if !(available =~= actors) {
            let missing = choose|actor: nat| #[trigger] actors.contains(actor) && !available.contains(actor);
            let larger = available.insert(missing);
            assert(larger.subset_of(actors));
            lemma_len_subset(larger, actors);
            assert(larger.len() == available.len() + 1);
        }
        assert forall|actor: nat| actor < capacity implies
            #[trigger] self.parked().get(actor) == Some(self.head().1) by {
            assert(actors.contains(actor));
            assert(available.contains(actor));
            assert(members_of(self.parked(), self.head().1).contains(actor));
            assert(self.parked().dom().contains(actor));
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn proposals(self) -> Map<(nat, nat), OccupationId> { self.proposals.positions() }

    pub(in crate::pool::banked_lifo) closed spec fn raw_lanes(self) -> Map<nat, RawLane> { self.actors.lanes() }

    pub(in crate::pool::banked_lifo) closed spec fn rejected(self) -> Map<RejectedKey, RejectedRecord> { self.actors.rejected() }

    pub(in crate::pool::banked_lifo) closed spec fn lanes_at(self, root: CohortRoots::messages, catalog: InstanceId) -> bool {
        self.actors.at(root, catalog)
    }

    pub(in crate::pool::banked_lifo) closed spec fn holds_lane(self, right: RawActorRight) -> bool {
        self.actors.holds_lane(right)
    }

    pub(in crate::pool::banked_lifo) closed spec fn holds_row(self, row: RejectedRow) -> bool {
        self.actors.holds_row(row)
    }

    pub(in crate::pool::banked_lifo) closed spec fn holds_proposal(self, proposal: SponsoredProposal) -> bool {
        self.proposals.holds(proposal)
    }

    pub(in crate::pool::banked_lifo) closed spec fn holds_payment(self, payment: DebtPayment) -> bool {
        self.predecessors.holds_payment(payment)
    }

    pub(in crate::pool::banked_lifo) closed spec fn pending_proposals(self) -> Map<nat, OccupationId> {
        self.proposals.pending()
    }

    pub(in crate::pool::banked_lifo) closed spec fn predecessors(self) -> PredecessorCensus { self.predecessors }

    pub(in crate::pool::banked_lifo) closed spec fn member_remainder_position(self) -> Option<MemberPosition> {
        self.member
    }

    pub(in crate::pool::banked_lifo) closed spec fn member_remainder_at(
        self, authority: Option<MemberSurvivor<'_>>, capacity: u32,
    ) -> bool {
        self.member_remainder_projection(authority, capacity)
    }

    pub(in crate::pool::banked_lifo) proof fn project_member_authority(
        self, authority: Option<MemberSurvivor<'_>>, capacity: u32,
    )
        requires self.member_remainder_at(authority, capacity),
        ensures self.member_remainder_projection(authority, capacity),
    {}

    pub(in crate::pool::banked_lifo) open spec fn member_remainder_projection(
        self, authority: Option<MemberSurvivor<'_>>, capacity: u32,
    ) -> bool {
        let position = self.member_remainder_position();
        &&& position == if authority.is_some() { authority.unwrap().position(self.predecessors()) } else { None }
        &&& position.is_some() ==> {
            let actor = position.unwrap().actor;
            &&& actor < capacity && !self.parked().dom().contains(actor)
            &&& !self.raw_lanes().dom().contains(actor)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn outstanding_position(self) -> Option<OutstandingPosition> {
        self.outstanding
    }

    pub(in crate::pool::banked_lifo) open spec fn outstanding_at(
        self, sponsor: Option<OutstandingSponsor<'_>>, capacity: u32,
    ) -> bool {
        let root = self.root().value();
        let pending = self.predecessors().root_outstanding(root);
        let position = self.outstanding_position();
        &&& position.is_some() == (pending.is_some() && sponsor.is_some() && sponsor.unwrap().lane(root).is_some())
        &&& position.is_some() ==> {
            let charge = position.unwrap();
            &&& Some((charge.key, charge.occupation)) == pending
            &&& charge.position == (sponsor.unwrap().actor().key(), 0nat)
            &&& charge.position.0 < capacity && !self.parked().dom().contains(charge.position.0)
            &&& Some(charge.lane) == sponsor.unwrap().lane(root)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn proposal_origin(self) -> ProposalSample { self.proposals }

    pub(in crate::pool::banked_lifo) open spec fn proposal_book(self) -> InstanceId {
        self.proposal_origin().book()
    }

    pub(in crate::pool::banked_lifo) open spec fn proposal_position_domain(self, position: (nat, nat)) -> bool {
        self.proposal_origin().billable(position)
    }

    pub(in crate::pool::banked_lifo) closed spec fn proposal_positions_match(self, capacity: u32) -> bool {
        self.proposals.parked() == self.parked() && self.proposals.projects(capacity)
    }

    pub(in crate::pool::banked_lifo) proof fn project_proposals(self, book: InstanceId, capacity: u32)
        requires self.proposal_book() == book, self.proposal_positions_match(capacity),
        ensures
            self.proposal_origin().book() == book, self.proposal_origin().records() == self.records(),
            self.proposal_origin().installed_at_revision(),
            self.proposal_origin().pending() == self.pending_proposals(), self.proposal_origin().positions() == self.proposals(),
            forall|position: (nat, nat)| #[trigger] self.proposals().dom().contains(position)
                <==> self.proposal_position_domain(position),
            forall|position: (nat, nat)| #[trigger] self.proposals().dom().contains(position) ==> {
                &&& position.0 < capacity && !self.parked().dom().contains(position.0)
                &&& self.proposals()[position] == self.pending_proposals()[position.0]
                &&& Revision::of(self.records()).has_occupation(self.proposals()[position])
            },
    {}

    pub(in crate::pool::banked_lifo) proof fn record_snapshot(tracked &self) -> (tracked snapshot: &bitmap_inventory::samples)
        ensures *snapshot == self.records(),
    {
        self.proposals.borrow_records()
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_snapshot(tracked &self) -> (tracked snapshot: &bitmap_inventory::samples)
        ensures *snapshot == self.epochs(),
    {
        &self.epochs
    }

    pub(in crate::pool::banked_lifo) open spec fn at(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        available: u32, root: CohortRoots::messages,
    ) -> bool {
        &&& self.head() == head && self.root() == root && self.lanes_at(root, head.0)
        &&& self.predecessors().at(root, self.records(), source.debts.constant())
        &&& self.predecessors().payers_at(head.0, capacity, self.parked())
        &&& self.outstanding_at(source.sponsor, capacity)
        &&& self.member_remainder_at(source.survivor, capacity)
        &&& self.memberships().projects(self.records(), capacity, self.parked())
        &&& self.memberships().covered()
        &&& source.completed.is_some() ==> {
            let right = source.completed.unwrap();
            self.memberships().ledger().get(right.key()) == right.value()
        }
        &&& source.holder.is_some() ==> self.memberships().holds(source.holder.unwrap())
        &&& self.members_lane_free()
        &&& self.holder_lane_free(source)
        &&& source.candidate.is_some() ==> available < capacity
            && !self.parked().dom().contains(source.candidate.unwrap().key())
        &&& source.raw.is_some() ==> self.holds_lane(*source.raw.unwrap())
        &&& source.raw.is_some() ==> self.raw_lanes().get(source.raw.unwrap().key()) == source.raw.unwrap().value()
        &&& source.rejected.is_some() ==> self.holds_row(*source.rejected.unwrap())
        &&& source.proposal.is_some() ==> self.holds_proposal(*source.proposal.unwrap())
        &&& source.payment.is_some() ==> self.holds_payment(*source.payment.unwrap())
        &&& self.predecessors().confirms(source.winner, root)
        &&& source.previous_scan.is_some() ==> source.previous_scan.unwrap().key() <= self.records().key()
        &&& source.floor.is_some() ==> {
            let floor = source.floor.unwrap();
            &&& floor.key() == floor.value().revision
            &&& FreeIds::follows_floor(*floor, Revision::of(self.records()))
        }
        &&& source.history.is_some() ==> source.history.unwrap().seen(
            self.predecessors().ledger(), Revision::of(self.records()))
        &&& self.records().instance_id() == source.records.inventory_id()
        &&& self.records().key() == self.records().value().revision && self.records().value().valid()
        &&& self.records().value().registered_claims(source.records.capacity() as nat, source.records.locations())
        &&& self.epochs().instance_id() == source.epochs.inventory_id()
        &&& self.epochs().key() == self.epochs().value().revision && self.epochs().value().valid()
        &&& self.epochs().value().registered_claims(source.epochs.capacity() as nat, source.epochs.locations())
        &&& self.available() == members_of(self.parked(), head.1)
        &&& self.available().len() == available
        &&& self.available().subset_of(Set::<nat>::range(0, capacity as nat))
        &&& source.records.proposal_registry().is_some()
        &&& self.proposal_book() == source.records.proposal_registry().unwrap().2
        &&& self.proposal_positions_match(capacity)
        &&& self.proposal_origin().complete(self.rejected())
        &&& self.proposal_origin().accounts_raw(self.raw_lanes())
        &&& self.proposal_origin().in_first_positions(self.predecessors().first_positions())
        &&& rejected_lanes_match(self.rejected(), self.raw_lanes())
        &&& forall|key: RejectedKey| #[trigger] self.rejected().dom().contains(key)
            ==> self.rejected()[key].valid(key) && self.rejected()[key].catalog == head.0
                && self.rejected()[key].binding.key.budget.0 == source.backing.constant().0
        &&& self.raw_lanes().dom().disjoint(self.parked().dom())
        &&& self.raw_lanes().dom().subset_of(Set::<nat>::range(0, capacity as nat))
        &&& self.raw_lanes().dom().disjoint(self.available())
    }
}

} // verus!
