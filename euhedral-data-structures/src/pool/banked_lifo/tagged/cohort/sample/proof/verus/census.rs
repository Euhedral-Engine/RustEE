// verus: proven
//! Bitmap occupations and the actor roster at a cohort head sample.

use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::backings::{BackingInvariant, BackingPred, ReleaseRight};
use crate::pool::banked_lifo::trusted::debt_calls::{DebtCommitted, DebtInvariant, DebtPayment};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::proposal_custody::{ProposalSample, SponsoredProposal};
use crate::pool::banked_lifo::trusted::rejected_records::{
    RejectedKey, RejectedRecord, RejectedRow, rejected_lanes_match,
};
use crate::pool::banked_lifo::trusted::root_records::exact_debt;
use crate::pool::banked_lifo::trusted::slot_actor_roster::{
    HeadActorState, RosterInvariant, registered_roster,
};
use crate::pool::banked_lifo::trusted::slot_actors::{
    RawActorRight, RawLane, SlotActor, members_of,
};
use crate::pool::banked_lifo::trusted::{CohortRoots, MetadataKey, lemma_len_subset};

pub(in crate::pool::banked_lifo) use super::member_census::{HeldMember, MemberCensus};
pub(in crate::pool::banked_lifo) use super::outstanding::{
    OutstandingLane, OutstandingPosition, OutstandingSponsor,
};
pub(in crate::pool::banked_lifo) use super::payment_history::PaymentHistory;
use super::predecessors::PredecessorCensus;
use super::raw_lanes::RawLaneSnapshot;
pub(in crate::pool::banked_lifo) use super::survivors::{MemberPosition, MemberSurvivor};

verus! {

pub(in crate::pool::banked_lifo) tracked struct CensusSource<'a> {
    pub tracked records: &'a FreeIds,
    pub tracked epochs: &'a FreeIds,
    pub tracked roster: &'a RosterInvariant,
    pub tracked backing: &'a BackingInvariant,
    pub tracked debts: &'a DebtInvariant,
    pub tracked sponsor: Option<OutstandingSponsor<'a>>,
    pub tracked survivor: Option<MemberSurvivor<'a>>,
    pub tracked history: Option<PaymentHistory<'a>>,
    pub tracked completed: Option<&'a ReleaseRight>,
    pub tracked holder: Option<HeldMember<'a>>,
    pub tracked candidate: Option<&'a SlotActor>,
    pub tracked raw: Option<&'a RawActorRight>,
    pub tracked rejected: Option<&'a RejectedRow>,
    pub tracked proposal: Option<&'a SponsoredProposal>,
    pub tracked payment: Option<&'a DebtPayment>,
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

    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn sample(
        tracked &self, tracked held: &HeadActorState, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, tracked anchor: CensusAnchor,
        tracked debt: Option<&DebtCommitted>, tracked debt_credit: OpenInvariantCredit,
        tracked actor_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
        tracked epoch_credit: OpenInvariantCredit, tracked backing_credit: OpenInvariantCredit,
    ) -> (tracked census: CohortCensus)
        requires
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
            self.candidate.is_some() ==> self.candidate.unwrap().instance_id() == head.0
                && self.candidate.unwrap().value().can_sponsor_record(),
            self.raw.is_some() ==> self.raw.unwrap().instance_id() == head.0,
            self.rejected.is_some() ==> self.rejected.unwrap().instance_id() == self.backing.constant().1,
            self.proposal.is_some() ==> self.owns_proposal(*self.proposal.unwrap()),
            self.payment.is_some() ==> self.payment.unwrap().instance_id() == self.debts.constant().1,
            held.0.id() == head.0 && held.0.capacity() == capacity,
            registered_roster(held.0, head.1, head.2, held.1, held.2),
            held.1.dom().len() == available,
            self.debts.namespace() != self.roster.namespace() && self.debts.namespace() != self.backing.namespace(),
            exact_debt(if debt.is_some() { Some(*debt.unwrap()) } else { None }, anchor.root().value(), self.debts.constant().1),
        ensures census.at(*self, head, capacity, available, anchor.root()),
        opens_invariants self.namespaces()
    {
        let tracked records = self.records.inventory();
        let tracked epochs = self.epochs.inventory();
        let tracked sampled;
        let root = anchor.root();
        open_atomic_invariant_in_proof!(actor_credit => self.roster.inner() => current => {
            held.0.project_roster(head.1, head.2, held.1, &held.2, &current.1);
            open_atomic_invariant_in_proof!(backing_credit => self.backing.inner() => backing => {
                BackingPred::opened(self.backing.constant(), &backing);
                let tracked (floor, history) = if self.history.is_some() {
                    let tracked earlier = self.history.tracked_borrow();
                    earlier.project_registry(self.debts.constant().1, self.records.inventory_id());
                    (earlier.floor(), Some(earlier.evidence()))
                } else { (None, None) };
                let tracked proposals = records.sample_proposals(record_credit, &backing, &held.0, &current.1, floor, self.proposal);
                let tracked epochs = epochs.sample_current(epoch_credit);
                let tracked predecessors = PredecessorCensus::read(&anchor, proposals.borrow_records(), self.debts, debt,
                    history, self.payment, &backing, &held.0, &current.1, debt_credit);
                if self.history.is_some() {
                    let earlier = self.history.unwrap();
                    predecessors.project(root, proposals.records(), self.debts.constant());
                    earlier.observe(predecessors.ledger(), Revision::of(proposals.records()), self.debts.constant().0);
                }
                let outstanding = if self.sponsor.is_some() {
                    self.sponsor.tracked_borrow().project(predecessors, root.value(), &held.0, &current.1)
                } else {
                    None
                };
                let member = if self.survivor.is_some() {
                    self.survivor.tracked_borrow().project(predecessors, self.records.start_id(),
                        self.backing.constant().1, &held.0, &current.1, &backing.1.1.1)
                } else { None };
                let memberships = MemberCensus::read(proposals.borrow_records(), &held.0, &backing, &current.1);
                if self.completed.is_some() {
                    memberships.hold_completed(self.completed.tracked_unwrap(), &backing);
                }
                if self.holder.is_some() {
                    memberships.hold(self.holder.tracked_borrow(), &held.0, &backing);
                }
                let tracked actors = RawLaneSnapshot::read(anchor, &held.0, &backing, &current.1, self.raw, self.rejected);
                sampled = CohortCensus { epochs, head, root, actors, available: held.1.dom(), proposals, predecessors, outstanding, member, memberships };
                reveal(CohortCensus::members_lane_free);
                reveal(CohortCensus::holder_lane_free);
            });
            if self.candidate.is_some() {
                let tracked actor = *self.candidate.tracked_borrow();
                held.0.candidate_unparked(actor.key(), actor.value(), actor, &current.1);
            }
            assert(sampled.parked() == current.1.value());
            assert(sampled.available == held.1.dom());
            assert(sampled.proposal_positions_match(capacity));
        });
        range_set_properties(0nat, capacity as nat);
        assert forall|actor: nat| #[trigger] sampled.available.contains(actor)
            implies Set::<nat>::range(0, capacity as nat).contains(actor) by {
            assert(held.1.dom().contains(actor));
            assert(actor < capacity);
        }
        if self.candidate.is_some() {
            let actor = self.candidate.unwrap();
            assert(!sampled.parked().dom().contains(actor.key()));
            lemma_len_subset(sampled.available(), Set::<nat>::range(0, capacity as nat));
            if available == capacity {
                sampled.full_roster(capacity);
                assert(sampled.parked().get(actor.key()) == Some(head.1));
                assert(false);
            }
        }
        sampled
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
        &&& source.rejected.is_some() ==> self.holds_row(*source.rejected.unwrap())
        &&& source.proposal.is_some() ==> self.holds_proposal(*source.proposal.unwrap())
        &&& source.payment.is_some() ==> self.holds_payment(*source.payment.unwrap())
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
