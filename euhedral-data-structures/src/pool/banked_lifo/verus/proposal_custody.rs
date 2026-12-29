// verus: proven
//! Actor custody for a record proposal through its settlement.

use super::super::free_ids::{CandidateLoan, FreeIds};
use super::super::tagged::TaggedHead;
use super::CohortRoots;
use super::backings::{
    AccountIdentity, BackingPred, BackingState, FirstPosition, FirstPositionKind,
    FirstPositionTicket, RecordAccount,
};
use super::id_model::{IdRelease, OccupationId};
use super::inventory::{InventorySnapshot, Revision, bitmap_inventory};
use super::refs_model::{RawRetainer, RecordDecrement};
use super::rejected_records::{RejectedHandoff, RejectedKey, RejectedRecord, covers_handoff};
use super::root_records::CohortCas;
use super::slot_actors::{ParkedActors, RawLane, SlotActorCatalog};
use super::{SlotActor, UniqueKeyValueToken};
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(record_proposals {
    Instance,
    live,
    installed,
    tickets
});

verus! {

/// The published root that took over an occupied record's proposal.
pub ghost struct InstalledOccupation {
    pub occupation: OccupationId,
    pub publication: CohortRoots::messages,
    pub claim: bitmap_inventory::proposal_claims,
    pub identity: AccountIdentity,
}

impl InstalledOccupation {
    pub open spec fn names(self, inventory: InstanceId, index: nat) -> bool {
        &&& self.occupation.inventory == inventory && self.occupation.index == index
        &&& self.publication.value().publication.is_some()
        &&& self.publication.value().publication.unwrap().binding.occupation == self.occupation
        &&& self.identity.value().0 == self.occupation
        &&& self.publication.value().identity == Some(self.identity.value().1)
    }
}

} // verus!

tokenized_state_machine! {
    record_proposals {
        fields {
            #[sharding(constant)]
            pub inventory: InstanceId,
            #[sharding(constant)]
            pub catalog: InstanceId,
            #[sharding(constant)]
            pub backing: InstanceId,
            #[sharding(variable)]
            pub live: Map<nat, (OccupationId, (FirstPositionTicket, bitmap_inventory::proposal_claims))>,
            #[sharding(map)]
            pub tickets: Map<nat, (OccupationId, SlotActor)>,
            #[sharding(storage_map)]
            pub sponsors: Map<nat, (FirstPositionTicket, bitmap_inventory::proposal_claims)>,
            #[sharding(variable)]
            pub installed: Map<nat, InstalledOccupation>,
            #[sharding(storage_map)]
            pub installed_rights: Map<nat, (bitmap_inventory::proposal_claims, AccountIdentity)>,
        }

        #[invariant]
        pub fn registration(&self) -> bool {
            &&& self.tickets.dom() == self.live.dom()
            &&& self.sponsors.dom() == self.live.dom()
            &&& forall|id: nat| #[trigger] self.live.dom().contains(id) ==> {
                let (occupation, sponsor) = self.live[id];
                let (position, authority) = sponsor;
                let actor = position.value().actor;
                &&& occupation.inventory == self.inventory
                &&& position.instance_id() == self.backing && position.key() == id
                &&& position.value().kind == FirstPositionKind::Proposal && position.value().occupation == occupation
                &&& self.tickets[id] == (occupation, actor)
                &&& self.sponsors[id] == sponsor
                &&& actor.key() == id && actor.instance_id() == self.catalog
                &&& actor.value().can_sponsor_record()
                &&& authority.instance_id() == self.inventory && authority.key() == occupation.birth
                &&& authority.value() == (occupation.index, self.catalog, id)
            }
        }

        #[invariant]
        pub fn distinct_claims(&self) -> bool {
            forall|id: nat, other: nat|
                #![trigger self.live[id], self.live[other]]
                self.live.dom().contains(id) && self.live.dom().contains(other)
                && self.live[id].0.birth == self.live[other].0.birth ==> id == other
        }

        #[invariant]
        pub fn installed_registration(&self) -> bool {
            &&& self.installed_rights.dom() == self.installed.dom()
            &&& forall|index: nat| #[trigger] self.installed.dom().contains(index) ==> {
                let (right, identity) = self.installed_rights[index];
                let root = self.installed[index];
                &&& root.names(self.inventory, index) && root.claim == right
                &&& root.identity == identity && identity.instance_id() == self.backing
                &&& right.instance_id() == self.inventory && right.key() == root.occupation.birth
                &&& right.value().0 == root.occupation.index && right.value().1 == self.catalog
            }
        }

        init! {
            start(inventory: InstanceId, catalog: InstanceId, backing: InstanceId) {
                init inventory = inventory;
                init catalog = catalog;
                init backing = backing;
                init live = Map::empty();
                init tickets = Map::empty();
                init sponsors = Map::empty();
                init installed = Map::empty();
                init installed_rights = Map::empty();
            }
        }

        transition! {
            lodge(occupation: OccupationId, sponsor: (FirstPositionTicket, bitmap_inventory::proposal_claims)) {
                let (position, authority) = sponsor;
                let actor = position.value().actor;
                let id = actor.key();
                require(occupation.inventory == pre.inventory && actor.instance_id() == pre.catalog);
                require(actor.value().can_sponsor_record());
                require(position.instance_id() == pre.backing && position.key() == id);
                require(position.value().kind == FirstPositionKind::Proposal && position.value().occupation == occupation);
                require(authority.instance_id() == pre.inventory && authority.key() == occupation.birth);
                require(authority.value() == (occupation.index, pre.catalog, id));
                require(!pre.live.dom().contains(id));
                require(forall|other: nat| pre.live.dom().contains(other) ==> #[trigger] pre.live[other].0.birth != occupation.birth);
                add tickets += [id => (occupation, actor)];
                deposit sponsors += [id => sponsor];
                update live = pre.live.insert(id, (occupation, sponsor));
            }
        }

        property! {
            sponsor_at(id: nat) {
                require(pre.live.dom().contains(id));
                let sponsor = pre.live[id].1;
                assert(sponsor.0.key() == id && sponsor.0.instance_id() == pre.backing);
                assert(sponsor.0.value().actor.key() == id && sponsor.0.value().actor.instance_id() == pre.catalog);
                assert(sponsor.0.value().actor.value().can_sponsor_record());
                assert(sponsor.0.value().kind == FirstPositionKind::Proposal && sponsor.0.value().occupation == pre.live[id].0);
                assert(pre.live[id].0.inventory == pre.inventory);
                assert(sponsor.1.key() == pre.live[id].0.birth && sponsor.1.instance_id() == pre.live[id].0.inventory);
                assert(sponsor.1.value() == (pre.live[id].0.index, pre.catalog, id));
                guard sponsors >= [id => sponsor];
            }
        }

        property! {
            current_ticket(id: nat, owner: (OccupationId, SlotActor)) {
                have tickets >= [id => owner];
                assert(pre.live.dom().contains(id) && (pre.live[id].0, pre.live[id].1.0.value().actor) == owner);
                assert(owner.1.key() == id);
            }
        }

        transition! {
            collect(id: nat, owner: (OccupationId, SlotActor)) {
                remove tickets -= [id => owner];
                assert(pre.live.dom().contains(id) && (pre.live[id].0, pre.live[id].1.0.value().actor) == owner);
                withdraw sponsors -= [id => pre.live[id].1];
                update live = pre.live.remove(id);
            }
        }

        property! {
            installed_at(index: nat) {
                require(pre.installed.dom().contains(index));
                let right = pre.installed[index].claim;
                assert(right.instance_id() == pre.inventory && right.key() == pre.installed[index].occupation.birth);
                let identity = pre.installed[index].identity;
                assert(identity.instance_id() == pre.backing);
                guard installed_rights >= [index => (right, identity)];
            }
        }

        transition! {
            install_root(root: InstalledOccupation, right: bitmap_inventory::proposal_claims) {
                let index = root.occupation.index;
                require(!pre.installed.dom().contains(index));
                require(root.names(pre.inventory, index) && root.claim == right);
                require(right.instance_id() == pre.inventory && right.key() == root.occupation.birth);
                require(right.value().0 == index && right.value().1 == pre.catalog);
                require(root.identity.instance_id() == pre.backing);
                deposit installed_rights += [index => (right, root.identity)];
                update installed = pre.installed.insert(index, root);
            }
        }

        transition! {
            retire_root(occupation: OccupationId) {
                let index = occupation.index;
                require(pre.installed.dom().contains(index) && pre.installed[index].occupation == occupation);
                withdraw installed_rights -= [index => (pre.installed[index].claim, pre.installed[index].identity)];
                update installed = pre.installed.remove(index);
            }
        }

        #[inductive(install_root)]
        fn install_root_inductive(pre: Self, post: Self, root: InstalledOccupation, right: bitmap_inventory::proposal_claims) {
            assert(post.installed_rights.dom() =~= post.installed.dom());
        }

        #[inductive(retire_root)]
        fn retire_root_inductive(pre: Self, post: Self, occupation: OccupationId) {
            assert(post.installed_rights.dom() =~= post.installed.dom());
        }

        #[inductive(start)]
        fn start_inductive(post: Self, inventory: InstanceId, catalog: InstanceId, backing: InstanceId) {}

        #[inductive(lodge)]
        fn lodge_inductive(pre: Self, post: Self, occupation: OccupationId,
            sponsor: (FirstPositionTicket, bitmap_inventory::proposal_claims)) {
            assert(post.sponsors.dom() =~= post.live.dom());
            assert(post.tickets.dom() =~= post.live.dom());
        }

        #[inductive(collect)]
        fn collect_inductive(pre: Self, post: Self, id: nat, owner: (OccupationId, SlotActor)) {
            assert(post.sponsors.dom() =~= post.live.dom());
            assert(post.tickets.dom() =~= post.live.dom());
        }
    }
}

verus! {

pub type ProposalState = (
    record_proposals::Instance, (record_proposals::live, record_proposals::installed),
);

pub struct ProposalCustody;

pub(in crate::pool::banked_lifo) tracked struct SponsoredProposal {
    tracked ticket: record_proposals::tickets,
    ghost authority: bitmap_inventory::proposal_claims,
}

impl SponsoredProposal {
    pub(in crate::pool::banked_lifo) closed spec fn custody(self) -> InstanceId { self.ticket.instance_id() }

    pub(in crate::pool::banked_lifo) closed spec fn claim_right(self) -> bitmap_inventory::proposal_claims { self.authority }

    pub(in crate::pool::banked_lifo) closed spec fn occupation(self) -> OccupationId { self.ticket.value().0 }

    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { self.ticket.value().1 }
}

pub(in crate::pool::banked_lifo) tracked struct ProposalSample {
    tracked records: bitmap_inventory::samples,
    ghost book: InstanceId,
    ghost parked: Map<nat, nat>,
    ghost pending: Map<nat, OccupationId>,
    ghost positions: Map<(nat, nat), OccupationId>,
    ghost installed: Map<nat, InstalledOccupation>,
    ghost accounts: Map<nat, RecordAccount>,
}

impl ProposalSample {
    pub(in crate::pool::banked_lifo) open spec fn has_role(
        self, index: nat, rejected: Map<RejectedKey, RejectedRecord>,
    ) -> bool {
        let records = self.records();
        let occupation = OccupationId {
            inventory: records.instance_id(), index, birth: records.value().occupations[index],
        };
        ||| self.installed().dom().contains(index) && self.installed()[index].occupation == occupation
        ||| exists|key: RejectedKey| #[trigger] rejected.dom().contains(key)
            && rejected[key].binding.occupation == occupation
        ||| exists|actor: nat| #[trigger] self.positions().dom().contains((actor, 0nat))
            && self.positions()[(actor, 0nat)] == occupation
    }

    pub(in crate::pool::banked_lifo) open spec fn complete(self, rejected: Map<RejectedKey, RejectedRecord>) -> bool {
        forall|index: nat| #[trigger] self.records().value().occupied.contains(index) ==> self.has_role(index, rejected)
    }

    pub(in crate::pool::banked_lifo) closed spec fn records(self) -> bitmap_inventory::samples { self.records }

    pub(in crate::pool::banked_lifo) closed spec fn book(self) -> InstanceId { self.book }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn pending(self) -> Map<nat, OccupationId> { self.pending }

    pub(in crate::pool::banked_lifo) closed spec fn positions(self) -> Map<(nat, nat), OccupationId> { self.positions }

    pub(in crate::pool::banked_lifo) closed spec fn installed(self) -> Map<nat, InstalledOccupation> { self.installed }

    pub(in crate::pool::banked_lifo) closed spec fn accounts(self) -> Map<nat, RecordAccount> { self.accounts }

    pub(in crate::pool::banked_lifo) open spec fn lane_at(
        self, index: nat, actor: nat, lanes: Map<nat, RawLane>,
    ) -> bool {
        let role = self.installed()[index];
        &&& lanes.dom().contains(actor)
        &&& lanes[actor].occupation == role.occupation
        &&& Some(lanes[actor].origin) == role.publication.value().identity
    }

    pub(in crate::pool::banked_lifo) open spec fn accounts_raw(self, lanes: Map<nat, RawLane>) -> bool {
        forall|index: nat| #[trigger] self.installed().dom().contains(index) ==> {
            let serial = self.installed()[index].identity.value().2;
            forall|actor: nat| #[trigger] self.accounts()[serial].raw.contains(actor) ==> self.lane_at(index, actor, lanes)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn installed_at_revision(self) -> bool {
        forall|index: nat| #[trigger] self.installed().dom().contains(index) ==> {
            let role = self.installed()[index];
            &&& role.names(self.records().instance_id(), index)
            &&& Revision::of(self.records()).has_occupation(role.occupation)
            &&& self.accounts().dom().contains(role.identity.value().2)
            &&& self.accounts()[role.identity.value().2].occupation == role.occupation
            &&& Some(self.accounts()[role.identity.value().2].publication) == role.publication.value().identity
        }
    }

    /// A held proposal is the sampled pending row of its actor.
    pub(in crate::pool::banked_lifo) closed spec fn holds(self, proposal: SponsoredProposal) -> bool {
        self.pending.get(proposal.actor().key()) == Some(proposal.occupation())
    }

    pub(in crate::pool::banked_lifo) open spec fn billable(self, position: (nat, nat)) -> bool {
        &&& position.1 == 0 && self.pending().dom().contains(position.0)
        &&& Revision::of(self.records()).has_occupation(self.pending()[position.0])
    }

    pub(in crate::pool::banked_lifo) open spec fn projects(self, capacity: u32) -> bool {
        &&& self.installed_at_revision()
        &&& forall|position: (nat, nat)| #[trigger] self.positions().dom().contains(position) <==> self.billable(position)
        &&& forall|position: (nat, nat)| #[trigger] self.positions().dom().contains(position) ==> {
            &&& position.0 < capacity && !self.parked().dom().contains(position.0)
            &&& self.positions()[position] == self.pending()[position.0]
            &&& Revision::of(self.records()).has_occupation(self.positions()[position])
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn in_first_positions(self, positions: Map<nat, FirstPosition>) -> bool {
        forall|position: (nat, nat)| #[trigger] self.positions().dom().contains(position) ==> {
            &&& positions.dom().contains(position.0)
            &&& positions[position.0].kind == FirstPositionKind::Proposal
            &&& positions[position.0].occupation == self.positions()[position]
        }
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_records(tracked &self) -> (tracked records: &bitmap_inventory::samples)
        ensures *records == self.records(),
    {
        &self.records
    }
}

impl ProposalCustody {
    pub closed spec fn registry(state: ProposalState) -> (InstanceId, InstanceId, InstanceId) {
        (state.0.inventory(), state.0.catalog(), state.0.backing())
    }

    pub(in crate::pool::banked_lifo) closed spec fn active(state: ProposalState) -> Map<nat, (OccupationId, (FirstPositionTicket, bitmap_inventory::proposal_claims))> {
        state.1.0.value()
    }

    pub closed spec fn id(state: ProposalState) -> InstanceId { state.0.id() }

    pub closed spec fn wf(state: ProposalState) -> bool {
        state.1.0.instance_id() == state.0.id() && state.1.1.instance_id() == state.0.id()
    }

    pub closed spec fn installed(state: ProposalState) -> Map<nat, InstalledOccupation> {
        state.1.1.value()
    }

    pub open spec fn installed_live(
        state: ProposalState, snapshot: InventorySnapshot,
    ) -> bool {
        forall|index: nat| #[trigger] Self::installed(state).dom().contains(index) ==> {
            let role = Self::installed(state)[index];
            &&& role.names(Self::registry(state).0, index)
            &&& snapshot.occupations.get(index) == Some(role.occupation.birth)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn owns(state: ProposalState, proposal: SponsoredProposal) -> bool {
        proposal.custody() == Self::id(state)
    }

    pub(in crate::pool::banked_lifo) proof fn observe(tracked state: &ProposalState, tracked proposal: &SponsoredProposal)
        requires Self::wf(*state), Self::owns(*state, *proposal),
        ensures
            Self::active(*state).dom().contains(proposal.actor().key()),
            Self::active(*state)[proposal.actor().key()].0 == proposal.occupation(),
            Self::active(*state)[proposal.actor().key()].1.0.value().actor == proposal.actor(),
    {
        state.0.current_ticket(proposal.ticket.key(), proposal.ticket.value(), &state.1.0, &proposal.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn new(inventory: InstanceId, catalog: InstanceId, backing: InstanceId)
        -> (tracked ledger: ProposalState)
        ensures
            Self::wf(ledger), Self::active(ledger).is_empty(), Self::installed(ledger).is_empty(),
            Self::registry(ledger) == (inventory, catalog, backing),
    {
        let tracked (Tracked(book), Tracked(live), _, Tracked(installed)) =
            record_proposals::Instance::start(inventory, catalog, backing, Map::tracked_empty(), Map::tracked_empty());
        (book, (live, installed))
    }

    pub(in crate::pool::banked_lifo) proof fn lodge(
        tracked state: &mut ProposalState, tracked backing: &mut BackingState,
        occupation: OccupationId, tracked mut actor: SlotActor,
        tracked mut authority: bitmap_inventory::proposal_claims,
    ) -> (tracked proposal: SponsoredProposal)
        requires
            Self::wf(*old(state)), actor.value().can_sponsor_record(),
            BackingPred::well_formed(*old(backing), Self::registry(*old(state)).2),
            actor.instance_id() == old(backing).0.catalog(),
            occupation.inventory == Self::registry(*old(state)).0 && actor.instance_id() == Self::registry(*old(state)).1,
            authority.instance_id() == occupation.inventory && authority.key() == occupation.birth,
            authority.value() == (occupation.index, actor.instance_id(), actor.key()),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)).remove(actor.key()) == Self::active(*old(state)),
            BackingPred::well_formed(*final(backing), Self::registry(*old(state)).2),
            final(backing).0 == old(backing).0,
            Self::owns(*final(state), proposal), proposal.occupation() == occupation, proposal.actor() == actor,
            proposal.claim_right() == authority,
            Self::installed(*final(state)) == Self::installed(*old(state)),
    {
        let id = actor.key();
        if state.1.0.value().dom().contains(id) {
            let tracked earlier = state.0.sponsor_at(id, &state.1.0);
            backing.0.check_first_ticket(earlier.0.key(), earlier.0.value(), &backing.1.0, &earlier.0);
            let tracked occupied = backing.0.borrow_first_actor(id, &backing.1.0);
            actor.unique(occupied);
            assert(false);
        }
        if exists|other: nat| state.1.0.value().dom().contains(other) && #[trigger] state.1.0.value()[other].0.birth == occupation.birth {
            let other = choose|other: nat| state.1.0.value().dom().contains(other) && #[trigger] state.1.0.value()[other].0.birth == occupation.birth;
            let tracked earlier = state.0.sponsor_at(other, &state.1.0);
            authority.unique(&earlier.1);
            assert(false);
        }
        BackingPred::project_rejected_census(*backing);
        let tracked position = backing.0.reserve_first_position(&mut backing.1.0, occupation, FirstPositionKind::Proposal, actor);
        BackingPred::seal_rejected_census(*backing);
        let tracked sponsor = (position, authority);
        let tracked ticket = state.0.lodge(occupation, sponsor, &mut state.1.0, sponsor);
        SponsoredProposal { ticket, authority: sponsor.1 }
    }

    proof fn sponsor_scope(
        tracked state: &ProposalState, tracked backing: &BackingState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, ids: Set<nat>,
    )
        requires
            Self::wf(*state), Self::registry(*state).1 == catalog.id(), parked.instance_id() == catalog.id(),
            backing.0.id() == Self::registry(*state).2 && backing.1.0.instance_id() == backing.0.id(),
            ids.subset_of(Self::active(*state).dom()),
        ensures forall|actor: nat| #[trigger] ids.contains(actor) ==> {
            let booked = backing.1.0.value().first_positions;
            &&& actor < catalog.capacity() && !parked.value().dom().contains(actor)
            &&& booked.dom().contains(actor) && booked[actor].kind == FirstPositionKind::Proposal
            &&& booked[actor].occupation == Self::active(*state)[actor].0
        },
        decreases ids.len(),
    {
        if !ids.is_empty() {
            let id = ids.choose();
            let tracked sponsor = state.0.sponsor_at(id, &state.1.0);
            backing.0.check_first_ticket(id, sponsor.0.value(), &backing.1.0, &sponsor.0);
            let tracked actor = backing.0.borrow_first_actor(id, &backing.1.0);
            catalog.candidate_unparked(id, actor.value(), actor, parked);
            let booked = backing.1.0.value().first_positions;
            assert(booked.get(id) == Some(sponsor.0.value()));
            assert(booked[id].occupation == Self::active(*state)[id].0);
            let remaining = ids.remove(id);
            Self::sponsor_scope(state, backing, catalog, parked, remaining);
            assert forall|actor: nat| #[trigger] ids.contains(actor) implies {
                &&& actor < catalog.capacity() && !parked.value().dom().contains(actor)
                &&& booked.dom().contains(actor) && booked[actor].kind == FirstPositionKind::Proposal
                &&& booked[actor].occupation == Self::active(*state)[actor].0
            } by {
                if actor != id {
                    assert(remaining.contains(actor));
                }
            }
        }
    }

    /// The claim still held by the physical bitmap identifies the same
    /// publication in the backing ledger, even if the payer has stalled.
    proof fn installed_accounts(
        tracked state: &ProposalState, tracked backing: &BackingState, ids: Set<nat>,
    )
        requires
            Self::wf(*state), backing.0.id() == Self::registry(*state).2,
            backing.1.0.instance_id() == backing.0.id(),
            backing.1.1.1.1.0.instance_id() == backing.0.id(), ids.subset_of(Self::installed(*state).dom()),
        ensures forall|index: nat| #[trigger] ids.contains(index) ==> {
            let role = Self::installed(*state)[index];
            let rows = backing.1.1.1.1.0.value().accounts;
            &&& backing.1.1.1.1.0.value().identifies(role.identity)
            &&& rows.dom().contains(role.identity.value().2)
            &&& rows[role.identity.value().2].occupation == role.identity.value().0
            &&& rows[role.identity.value().2].publication == role.identity.value().1
        },
        decreases ids.len(),
    {
        if !ids.is_empty() {
            let id = ids.choose();
            let tracked held = state.0.installed_at(id, &state.1.1);
            backing.0.account_at(held.1.key(), held.1.value(), &backing.1.0, &backing.1.1.1.1.0, &held.1);
            let rest = ids.remove(id);
            Self::installed_accounts(state, backing, rest);
            assert forall|index: nat| #[trigger] ids.contains(index) implies {
                let role = Self::installed(*state)[index];
                let rows = backing.1.1.1.1.0.value().accounts;
                &&& backing.1.1.1.1.0.value().identifies(role.identity)
            &&& rows.dom().contains(role.identity.value().2)
                &&& rows[role.identity.value().2].occupation == role.identity.value().0
                &&& rows[role.identity.value().2].publication == role.identity.value().1
            } by {
                if index != id { assert(rest.contains(index)); }
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn sampled_positions(
        tracked state: &ProposalState, tracked backing: &BackingState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        tracked sample: bitmap_inventory::samples, tracked proposal: Option<&SponsoredProposal>,
    ) -> (tracked sampled: ProposalSample)
        requires
            Self::wf(*state), Self::registry(*state).1 == catalog.id(), parked.instance_id() == catalog.id(),
            proposal.is_some() ==> Self::owns(*state, *proposal.unwrap()),
            backing.0.id() == Self::registry(*state).2 && backing.1.0.instance_id() == backing.0.id(),
            sample.instance_id() == Self::registry(*state).0,
            backing.1.1.1.1.0.instance_id() == backing.0.id(),
            Self::installed_live(*state, sample.value()),
        ensures
            sampled.records() == sample,
            sampled.book() == Self::id(*state), sampled.parked() == parked.value(),
            sampled.pending() == Self::active(*state).map_values(|row: (OccupationId, (FirstPositionTicket, bitmap_inventory::proposal_claims))| row.0),
            sampled.projects(catalog.capacity()),
            sampled.installed() == Self::installed(*state),
            sampled.accounts() == backing.1.1.1.1.0.value().accounts,
            forall|index: nat| #[trigger] sampled.installed().dom().contains(index)
                ==> backing.1.1.1.1.0.value().identifies(sampled.installed()[index].identity),
            sampled.in_first_positions(backing.1.0.value().first_positions),
            proposal.is_some() ==> sampled.holds(*proposal.unwrap()),
    {
        if proposal.is_some() {
            Self::observe(state, proposal.tracked_unwrap());
        }
        Self::installed_accounts(state, backing, Self::installed(*state).dom());
        let active = Self::active(*state);
        Self::sponsor_scope(state, backing, catalog, parked, active.dom());
        let billable = active.dom().filter(|actor: nat| Revision::of(sample).has_occupation(active[actor].0));
        let first = |actor: nat| (actor, 0nat);
        let positions = Map::new(billable.map(first), |position: (nat, nat)| active[position.0].0);
        assert forall|position: (nat, nat)| #[trigger] positions.dom().contains(position) <==>
            position.1 == 0 && active.dom().contains(position.0)
                && Revision::of(sample).has_occupation(active[position.0].0) by {
            billable.lemma_map_contains(first, position);
            if positions.dom().contains(position) {
                let actor = choose|actor: nat| billable.contains(actor) && #[trigger] first(actor) == position;
                assert(position == (actor, 0nat));
            } else if position.1 == 0 && active.dom().contains(position.0)
                && Revision::of(sample).has_occupation(active[position.0].0) {
                assert(billable.contains(position.0));
                assert(first(position.0) == position);
            }
        }
        let booked = backing.1.0.value().first_positions;
        assert forall|position: (nat, nat)| #[trigger] positions.dom().contains(position) implies {
            &&& booked.dom().contains(position.0)
            &&& booked[position.0].kind == FirstPositionKind::Proposal
            &&& booked[position.0].occupation == positions[position]
        } by {
            assert(billable.contains(position.0));
            assert(active.dom().contains(position.0));
        }
        let occupations = active.map_values(|row: (OccupationId, (FirstPositionTicket, bitmap_inventory::proposal_claims))| row.0);
        assert(occupations.dom() == active.dom());
        ProposalSample {
            records: sample, book: Self::id(*state), parked: parked.value(), pending: occupations, positions,
            installed: Self::installed(*state), accounts: backing.1.1.1.1.0.value().accounts,
        }
    }

    proof fn collect(tracked state: &mut ProposalState, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal)
        -> (tracked sponsor: (SlotActor, bitmap_inventory::proposal_claims))
        requires Self::wf(*old(state)), Self::owns(*old(state), proposal),
            BackingPred::moving_well(*old(backing), Self::registry(*old(state)).2),
        ensures
            final(backing).1.1.1.1.0.value().moving == old(backing).1.1.1.1.0.value().moving,
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            sponsor.0 == proposal.actor(), sponsor.0.instance_id() == Self::registry(*old(state)).1,
            sponsor.0.instance_id() == old(backing).0.catalog(), sponsor.0.value().can_pay_debt(),
            sponsor.0.value().can_sponsor_record(),
            BackingPred::moving_well(*final(backing), Self::registry(*old(state)).2), final(backing).0 == old(backing).0,
            sponsor.1.instance_id() == Self::registry(*old(state)).0,
            sponsor.1.instance_id() == proposal.occupation().inventory,
            sponsor.1.key() == proposal.occupation().birth,
            sponsor.1.value() == (proposal.occupation().index, proposal.actor().instance_id(), proposal.actor().key()),
            Self::installed(*final(state)) == Self::installed(*old(state)),
    {
        let id = proposal.ticket.key();
        let owner = proposal.ticket.value();
        state.0.current_ticket(id, owner, &state.1.0, &proposal.ticket);
        let tracked guarded = state.0.sponsor_at(id, &state.1.0);
        assert(guarded.0.instance_id() == Self::registry(*state).2);
        assert(guarded.1.instance_id() == proposal.occupation().inventory);
        assert(guarded.1.value() == (proposal.occupation().index, proposal.actor().instance_id(), id));
        let tracked (position, authority) = state.0.collect(id, owner, &mut state.1.0, proposal.ticket);
        BackingPred::project_rejected_census(*backing);
        let tracked actor = backing.0.return_first_position(&mut backing.1.0, position);
        BackingPred::seal_rejected_census(*backing);
        (actor, authority)
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked state: &mut ProposalState, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal, tracked identity: AccountIdentity, head: &TaggedHead,
        cas: CohortCas, entered: ThreadView, returned: ThreadView, snapshot: InventorySnapshot,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            BackingPred::moving_well(*old(backing), Self::registry(*old(state)).2),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
            identity.instance_id() == old(backing).0.id(), identity.value().0 == proposal.occupation(),
            cas.roots.unwrap().1.value().identity == Some(identity.value().1),
            Self::installed_live(*old(state), snapshot),
            snapshot.occupations.get(proposal.occupation().index) == Some(proposal.occupation().birth),
        ensures
            final(backing).1.1.1.1.0.value().moving == old(backing).1.1.1.1.0.value().moving,
            Self::installed_live(*final(state), snapshot),
            Self::installed(*final(state)).dom() ==
                Self::installed(*old(state)).dom().insert(proposal.occupation().index),
            Self::installed(*final(state))[proposal.occupation().index].occupation == proposal.occupation(),
            Self::installed(*final(state))[proposal.occupation().index].publication == cas.roots.unwrap().1,
            Self::installed(*final(state)).remove(proposal.occupation().index) ==
                Self::installed(*old(state)).remove(proposal.occupation().index),
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor.instance_id() == old(backing).0.catalog(), actor.value().can_pay_debt(),
            actor.value().can_sponsor_record(),
            actor == proposal.actor(), BackingPred::moving_well(*final(backing), Self::registry(*old(state)).2),
            final(backing).0 == old(backing).0,
    {
        let ghost occupation = proposal.occupation();
        let tracked (actor, mut right) = Self::collect(state, backing, proposal);
        let index = occupation.index;
        if state.1.1.value().dom().contains(index) {
            let installed = Self::installed(*state)[index];
            assert(installed.names(Self::registry(*state).0, index));
            assert(snapshot.occupations.get(index) == Some(installed.occupation.birth));
            assert(installed.occupation == occupation);
            let tracked prior = state.0.installed_at(index, &state.1.1);
            assert(prior.0.instance_id() == right.instance_id() && prior.0.key() == right.key());
            right.unique(&prior.0);
            assert(false);
        }
        let root = InstalledOccupation { occupation, publication: cas.roots.unwrap().1, claim: right, identity };
        assert(root.names(state.0.inventory(), index));
        assert(right.instance_id() == state.0.inventory());
        assert(right.key() == root.occupation.birth);
        assert(right.value().0 == index && right.value().1 == state.0.catalog());
        state.0.install_root(root, right, &mut state.1.1, (right, identity));
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn retire_installed(
        tracked state: &mut ProposalState, occupation: OccupationId, tracked receipt: &bitmap_inventory::samples,
    )
        requires
            Self::wf(*old(state)), occupation.inventory == Self::registry(*old(state)).0,
            receipt.instance_id() == occupation.inventory && receipt.value().changed_birth == Some(occupation.birth),
            receipt.value().change.is_some() && receipt.value().change.unwrap().available,
            receipt.value().change.unwrap().index() == occupation.index,
            Self::installed(*old(state)).dom().contains(occupation.index)
                ==> Self::installed(*old(state))[occupation.index].occupation == occupation,
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)),
            Self::installed(*final(state)) == Self::installed(*old(state)).remove(occupation.index),
    {
        if state.1.1.value().dom().contains(occupation.index) {
            let tracked _right = state.0.retire_root(occupation, &mut state.1.1);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn transfer_rejected(
        tracked state: &mut ProposalState, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal,
        tracked handoff: &RejectedHandoff, decrement: RecordDecrement, retained: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            BackingPred::well_formed(*old(backing), Self::registry(*old(state)).2),
            covers_handoff(*handoff, Self::registry(*old(state)).2, decrement, retained),
            decrement.subject.1.binding.occupation == proposal.occupation(),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(), BackingPred::well_formed(*final(backing), Self::registry(*old(state)).2),
            final(backing).0 == old(backing).0,
            Self::installed(*final(state)) == Self::installed(*old(state)),
    {
        Self::collect(state, backing, proposal).0
    }

    pub(in crate::pool::banked_lifo) proof fn retire(
        tracked state: &mut ProposalState, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal, ids: &FreeIds, id: usize,
        release: IdRelease, tracked revision: &bitmap_inventory::samples, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            BackingPred::well_formed(*old(backing), Self::registry(*old(state)).2),
            release.occupation == proposal.occupation(), proposal.occupation().index == id,
            ids.released_at_revision(id, release, *revision, entered, returned),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(), BackingPred::well_formed(*final(backing), Self::registry(*old(state)).2),
            final(backing).0 == old(backing).0,
            Self::installed(*final(state)) == Self::installed(*old(state)),
    {
        Self::collect(state, backing, proposal).0
    }
}

} // verus!
