// verus: proven
//! Actor custody for a record proposal through its settlement.

use super::super::free_ids::{CandidateLoan, FreeIds};
use super::super::tagged::TaggedHead;
use super::id_model::{IdRelease, OccupationId};
use super::inventory::{Revision, bitmap_inventory};
use super::refs_model::{RawRetainer, RecordDecrement};
use super::rejected_records::{RejectedHandoff, covers_handoff};
use super::root_records::CohortCas;
use super::slot_actors::{ParkedActors, SlotActorCatalog};
use super::{SlotActor, UniqueKeyValueToken};
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(record_proposals {
    Instance,
    live,
    tickets
});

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
            pub live: Map<nat, (OccupationId, (SlotActor, bitmap_inventory::proposal_claims))>,
            #[sharding(map)]
            pub tickets: Map<nat, (OccupationId, SlotActor)>,
            #[sharding(storage_map)]
            pub sponsors: Map<nat, (SlotActor, bitmap_inventory::proposal_claims)>,
        }

        #[invariant]
        pub fn registration(&self) -> bool {
            &&& self.tickets.dom() == self.live.dom()
            &&& self.sponsors.dom() == self.live.dom()
            &&& forall|id: nat| #[trigger] self.live.dom().contains(id) ==> {
                let (occupation, sponsor) = self.live[id];
                let (actor, authority) = sponsor;
                &&& occupation.inventory == self.inventory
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

        init! {
            start(inventory: InstanceId, catalog: InstanceId, backing: InstanceId) {
                init inventory = inventory;
                init catalog = catalog;
                init backing = backing;
                init live = Map::empty();
                init tickets = Map::empty();
                init sponsors = Map::empty();
            }
        }

        transition! {
            lodge(occupation: OccupationId, sponsor: (SlotActor, bitmap_inventory::proposal_claims)) {
                let (actor, authority) = sponsor;
                let id = actor.key();
                require(occupation.inventory == pre.inventory && actor.instance_id() == pre.catalog);
                require(actor.value().can_sponsor_record());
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
                assert(sponsor.0.key() == id && sponsor.0.instance_id() == pre.catalog);
                assert(sponsor.0.value().can_sponsor_record());
                assert(sponsor.1.key() == pre.live[id].0.birth && sponsor.1.instance_id() == pre.inventory);
                guard sponsors >= [id => sponsor];
            }
        }

        property! {
            current_ticket(id: nat, owner: (OccupationId, SlotActor)) {
                have tickets >= [id => owner];
                assert(pre.live.dom().contains(id) && (pre.live[id].0, pre.live[id].1.0) == owner);
                assert(owner.1.key() == id);
            }
        }

        transition! {
            collect(id: nat, owner: (OccupationId, SlotActor)) {
                remove tickets -= [id => owner];
                assert(pre.live.dom().contains(id) && (pre.live[id].0, pre.live[id].1.0) == owner);
                withdraw sponsors -= [id => pre.live[id].1];
                update live = pre.live.remove(id);
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, inventory: InstanceId, catalog: InstanceId, backing: InstanceId) {}

        #[inductive(lodge)]
        fn lodge_inductive(pre: Self, post: Self, occupation: OccupationId,
            sponsor: (SlotActor, bitmap_inventory::proposal_claims)) {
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

pub type ProposalState = (record_proposals::Instance, record_proposals::live);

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
}

impl ProposalSample {
    pub(in crate::pool::banked_lifo) closed spec fn records(self) -> bitmap_inventory::samples { self.records }

    pub(in crate::pool::banked_lifo) closed spec fn book(self) -> InstanceId { self.book }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn pending(self) -> Map<nat, OccupationId> { self.pending }

    pub(in crate::pool::banked_lifo) closed spec fn positions(self) -> Map<(nat, nat), OccupationId> { self.positions }

    pub(in crate::pool::banked_lifo) open spec fn billable(self, position: (nat, nat)) -> bool {
        &&& position.1 == 0 && self.pending().dom().contains(position.0)
        &&& Revision::of(self.records()).has_occupation(self.pending()[position.0])
    }

    pub(in crate::pool::banked_lifo) open spec fn projects(self, capacity: u32) -> bool {
        &&& forall|position: (nat, nat)| #[trigger] self.positions().dom().contains(position) <==> self.billable(position)
        &&& forall|position: (nat, nat)| #[trigger] self.positions().dom().contains(position) ==> {
            &&& position.0 < capacity && !self.parked().dom().contains(position.0)
            &&& self.positions()[position] == self.pending()[position.0]
            &&& Revision::of(self.records()).has_occupation(self.positions()[position])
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

    pub(in crate::pool::banked_lifo) closed spec fn active(state: ProposalState) -> Map<nat, (OccupationId, (SlotActor, bitmap_inventory::proposal_claims))> {
        state.1.value()
    }

    pub closed spec fn id(state: ProposalState) -> InstanceId { state.0.id() }

    pub closed spec fn wf(state: ProposalState) -> bool { state.1.instance_id() == state.0.id() }

    pub(in crate::pool::banked_lifo) open spec fn owns(state: ProposalState, proposal: SponsoredProposal) -> bool {
        proposal.custody() == Self::id(state)
    }

    pub(in crate::pool::banked_lifo) proof fn observe(tracked state: &ProposalState, tracked proposal: &SponsoredProposal)
        requires Self::wf(*state), Self::owns(*state, *proposal),
        ensures
            Self::active(*state).dom().contains(proposal.actor().key()),
            Self::active(*state)[proposal.actor().key()].0 == proposal.occupation(),
            Self::active(*state)[proposal.actor().key()].1.0 == proposal.actor(),
    {
        state.0.current_ticket(proposal.ticket.key(), proposal.ticket.value(), &state.1, &proposal.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn new(inventory: InstanceId, catalog: InstanceId, backing: InstanceId)
        -> (tracked ledger: ProposalState)
        ensures Self::wf(ledger), Self::active(ledger).is_empty(), Self::registry(ledger) == (inventory, catalog, backing),
    {
        let tracked (Tracked(book), Tracked(live), _) = record_proposals::Instance::start(inventory, catalog, backing, Map::tracked_empty());
        (book, live)
    }

    pub(in crate::pool::banked_lifo) proof fn lodge(
        tracked state: &mut ProposalState, occupation: OccupationId, tracked mut actor: SlotActor,
        tracked mut authority: bitmap_inventory::proposal_claims,
    ) -> (tracked proposal: SponsoredProposal)
        requires
            Self::wf(*old(state)), actor.value().can_sponsor_record(),
            occupation.inventory == Self::registry(*old(state)).0 && actor.instance_id() == Self::registry(*old(state)).1,
            authority.instance_id() == occupation.inventory && authority.key() == occupation.birth,
            authority.value() == (occupation.index, actor.instance_id(), actor.key()),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).insert(actor.key(), (occupation, (actor, authority))),
            Self::owns(*final(state), proposal), proposal.occupation() == occupation, proposal.actor() == actor,
            proposal.claim_right() == authority,
    {
        let id = actor.key();
        if state.1.value().dom().contains(id) {
            let tracked earlier = state.0.sponsor_at(id, &state.1);
            actor.unique(&earlier.0);
            assert(false);
        }
        if exists|other: nat| state.1.value().dom().contains(other) && #[trigger] state.1.value()[other].0.birth == occupation.birth {
            let other = choose|other: nat| state.1.value().dom().contains(other) && #[trigger] state.1.value()[other].0.birth == occupation.birth;
            let tracked earlier = state.0.sponsor_at(other, &state.1);
            authority.unique(&earlier.1);
            assert(false);
        }
        let tracked sponsor = (actor, authority);
        let tracked ticket = state.0.lodge(occupation, sponsor, &mut state.1, sponsor);
        SponsoredProposal { ticket, authority: sponsor.1 }
    }

    proof fn sponsor_scope(
        tracked state: &ProposalState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, ids: Set<nat>,
    )
        requires
            Self::wf(*state), Self::registry(*state).1 == catalog.id(), parked.instance_id() == catalog.id(),
            ids.subset_of(Self::active(*state).dom()),
        ensures forall|actor: nat| #[trigger] ids.contains(actor) ==>
            actor < catalog.capacity() && !parked.value().dom().contains(actor),
        decreases ids.len(),
    {
        if !ids.is_empty() {
            let id = ids.choose();
            let tracked sponsor = state.0.sponsor_at(id, &state.1);
            catalog.candidate_unparked(id, sponsor.0.value(), &sponsor.0, parked);
            let remaining = ids.remove(id);
            Self::sponsor_scope(state, catalog, parked, remaining);
            assert forall|actor: nat| #[trigger] ids.contains(actor) && actor != id
                implies actor < catalog.capacity() && !parked.value().dom().contains(actor) by {
                assert(remaining.contains(actor));
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn sampled_positions(
        tracked state: &ProposalState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        tracked sample: bitmap_inventory::samples,
    ) -> (tracked sampled: ProposalSample)
        requires
            Self::wf(*state), Self::registry(*state).1 == catalog.id(), parked.instance_id() == catalog.id(),
            sample.instance_id() == Self::registry(*state).0,
        ensures
            sampled.records() == sample,
            sampled.book() == Self::id(*state), sampled.parked() == parked.value(),
            sampled.pending() == Self::active(*state).map_values(|row: (OccupationId, (SlotActor, bitmap_inventory::proposal_claims))| row.0),
            sampled.projects(catalog.capacity()),
    {
        let active = Self::active(*state);
        Self::sponsor_scope(state, catalog, parked, active.dom());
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
        let occupations = active.map_values(|row: (OccupationId, (SlotActor, bitmap_inventory::proposal_claims))| row.0);
        assert(occupations.dom() == active.dom());
        ProposalSample { records: sample, book: Self::id(*state), parked: parked.value(), pending: occupations, positions }
    }

    proof fn collect(tracked state: &mut ProposalState, tracked proposal: SponsoredProposal) -> (tracked actor: SlotActor)
        requires Self::wf(*old(state)), Self::owns(*old(state), proposal),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        let id = proposal.ticket.key();
        let owner = proposal.ticket.value();
        state.0.current_ticket(id, owner, &state.1, &proposal.ticket);
        let tracked (actor, _) = state.0.collect(id, owner, &mut state.1, proposal.ticket);
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked state: &mut ProposalState, tracked proposal: SponsoredProposal, head: &TaggedHead,
        cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        Self::collect(state, proposal)
    }

    pub(in crate::pool::banked_lifo) proof fn transfer_rejected(
        tracked state: &mut ProposalState, tracked proposal: SponsoredProposal,
        tracked handoff: &RejectedHandoff, decrement: RecordDecrement, retained: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            covers_handoff(*handoff, Self::registry(*old(state)).2, decrement, retained),
            decrement.subject.1.binding.occupation == proposal.occupation(),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        Self::collect(state, proposal)
    }

    pub(in crate::pool::banked_lifo) proof fn retire(
        tracked state: &mut ProposalState, tracked proposal: SponsoredProposal, ids: &FreeIds, id: usize,
        release: IdRelease, tracked revision: &bitmap_inventory::samples, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            Self::wf(*old(state)), Self::owns(*old(state), proposal),
            release.occupation == proposal.occupation(), proposal.occupation().index == id,
            ids.released_at_revision(id, release, *revision, entered, returned),
        ensures
            Self::wf(*final(state)), Self::registry(*final(state)) == Self::registry(*old(state)),
            Self::id(*final(state)) == Self::id(*old(state)),
            Self::active(*final(state)) == Self::active(*old(state)).remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        Self::collect(state, proposal)
    }
}

} // verus!
