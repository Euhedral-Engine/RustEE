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

pub(in crate::pool::banked_lifo) tracked struct ProposalCustody {
    tracked book: record_proposals::Instance,
    tracked live: record_proposals::live,
}

pub(in crate::pool::banked_lifo) tracked struct SponsoredProposal {
    tracked ticket: record_proposals::tickets,
}

impl SponsoredProposal {
    pub(in crate::pool::banked_lifo) closed spec fn occupation(self) -> OccupationId { self.ticket.value().0 }

    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { self.ticket.value().1 }
}

impl ProposalCustody {
    pub(in crate::pool::banked_lifo) closed spec fn registry(self) -> (InstanceId, InstanceId, InstanceId) {
        (self.book.inventory(), self.book.catalog(), self.book.backing())
    }

    pub(in crate::pool::banked_lifo) closed spec fn active(self) -> Map<nat, (OccupationId, (SlotActor, bitmap_inventory::proposal_claims))> {
        self.live.value()
    }

    pub(in crate::pool::banked_lifo) closed spec fn wf(self) -> bool { self.live.instance_id() == self.book.id() }

    pub(in crate::pool::banked_lifo) closed spec fn owns(self, proposal: SponsoredProposal) -> bool {
        proposal.ticket.instance_id() == self.book.id()
    }

    pub(in crate::pool::banked_lifo) proof fn observe(tracked &self, tracked proposal: &SponsoredProposal)
        requires self.wf(), self.owns(*proposal),
        ensures
            self.active().dom().contains(proposal.actor().key()),
            self.active()[proposal.actor().key()].0 == proposal.occupation(),
            self.active()[proposal.actor().key()].1.0 == proposal.actor(),
    {
        self.book.current_ticket(proposal.ticket.key(), proposal.ticket.value(), &self.live, &proposal.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn new(inventory: InstanceId, catalog: InstanceId, backing: InstanceId)
        -> (tracked ledger: Self)
        ensures ledger.wf(), ledger.active().is_empty(), ledger.registry() == (inventory, catalog, backing),
    {
        let tracked (Tracked(book), Tracked(live), _) = record_proposals::Instance::start(inventory, catalog, backing, Map::tracked_empty());
        Self { book, live }
    }

    pub(in crate::pool::banked_lifo) proof fn lodge(
        tracked &mut self, occupation: OccupationId, tracked mut actor: SlotActor,
        tracked mut authority: bitmap_inventory::proposal_claims,
    ) -> (tracked proposal: SponsoredProposal)
        requires
            old(self).wf(), actor.value().can_sponsor_record(),
            occupation.inventory == old(self).registry().0 && actor.instance_id() == old(self).registry().1,
            authority.instance_id() == occupation.inventory && authority.key() == occupation.birth,
            authority.value() == (occupation.index, actor.instance_id(), actor.key()),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().insert(actor.key(), (occupation, (actor, authority))),
            final(self).owns(proposal), proposal.occupation() == occupation, proposal.actor() == actor,
    {
        let id = actor.key();
        if self.live.value().dom().contains(id) {
            let tracked earlier = self.book.sponsor_at(id, &self.live);
            actor.unique(&earlier.0);
            assert(false);
        }
        if exists|other: nat| self.live.value().dom().contains(other) && #[trigger] self.live.value()[other].0.birth == occupation.birth {
            let other = choose|other: nat| self.live.value().dom().contains(other) && #[trigger] self.live.value()[other].0.birth == occupation.birth;
            let tracked earlier = self.book.sponsor_at(other, &self.live);
            authority.unique(&earlier.1);
            assert(false);
        }
        let tracked sponsor = (actor, authority);
        let tracked ticket = self.book.lodge(occupation, sponsor, &mut self.live, sponsor);
        SponsoredProposal { ticket }
    }

    proof fn sponsor_scope(
        tracked &self, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, ids: Set<nat>,
    )
        requires
            self.wf(), self.registry().1 == catalog.id(), parked.instance_id() == catalog.id(),
            ids.subset_of(self.active().dom()),
        ensures forall|actor: nat| #[trigger] ids.contains(actor) ==>
            actor < catalog.capacity() && !parked.value().dom().contains(actor),
        decreases ids.len(),
    {
        if !ids.is_empty() {
            let id = ids.choose();
            let tracked sponsor = self.book.sponsor_at(id, &self.live);
            catalog.candidate_unparked(id, sponsor.0.value(), &sponsor.0, parked);
            let remaining = ids.remove(id);
            self.sponsor_scope(catalog, parked, remaining);
            assert forall|actor: nat| #[trigger] ids.contains(actor) && actor != id
                implies actor < catalog.capacity() && !parked.value().dom().contains(actor) by {
                assert(remaining.contains(actor));
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn sampled_positions(
        tracked &self, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        tracked sample: &bitmap_inventory::samples,
    ) -> (positions: Map<(nat, nat), OccupationId>)
        requires
            self.wf(), self.registry().1 == catalog.id(), parked.instance_id() == catalog.id(),
            sample.instance_id() == self.registry().0,
        ensures
            forall|position: (nat, nat)| #[trigger] positions.dom().contains(position) <==>
                position.1 == 0 && self.active().dom().contains(position.0)
                    && Revision::of(*sample).has_occupation(self.active()[position.0].0),
            forall|position: (nat, nat)| #[trigger] positions.dom().contains(position) ==> {
                &&& position.0 < catalog.capacity()
                &&& !parked.value().dom().contains(position.0)
                &&& positions[position] == self.active()[position.0].0
                &&& Revision::of(*sample).has_occupation(positions[position])
            },
    {
        let active = self.active();
        self.sponsor_scope(catalog, parked, active.dom());
        let billable = active.dom().filter(|actor: nat| Revision::of(*sample).has_occupation(active[actor].0));
        let first = |actor: nat| (actor, 0nat);
        let positions = Map::new(billable.map(first), |position: (nat, nat)| active[position.0].0);
        assert forall|position: (nat, nat)| #[trigger] positions.dom().contains(position) <==>
            position.1 == 0 && active.dom().contains(position.0)
                && Revision::of(*sample).has_occupation(active[position.0].0) by {
            billable.lemma_map_contains(first, position);
            if positions.dom().contains(position) {
                let actor = choose|actor: nat| billable.contains(actor) && #[trigger] first(actor) == position;
                assert(position == (actor, 0nat));
            } else if position.1 == 0 && active.dom().contains(position.0)
                && Revision::of(*sample).has_occupation(active[position.0].0) {
                assert(billable.contains(position.0));
                assert(first(position.0) == position);
            }
        }
        positions
    }

    proof fn collect(tracked &mut self, tracked proposal: SponsoredProposal) -> (tracked actor: SlotActor)
        requires old(self).wf(), old(self).owns(proposal),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        let id = proposal.ticket.key();
        let owner = proposal.ticket.value();
        self.book.current_ticket(id, owner, &self.live, &proposal.ticket);
        let tracked (actor, _) = self.book.collect(id, owner, &mut self.live, proposal.ticket);
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked &mut self, tracked proposal: SponsoredProposal, head: &TaggedHead,
        cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            old(self).wf(), old(self).owns(proposal),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        self.collect(proposal)
    }

    pub(in crate::pool::banked_lifo) proof fn transfer_rejected(
        tracked &mut self, tracked proposal: SponsoredProposal,
        tracked handoff: &RejectedHandoff, decrement: RecordDecrement, retained: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            old(self).wf(), old(self).owns(proposal),
            covers_handoff(*handoff, old(self).registry().2, decrement, retained),
            decrement.subject.1.binding.occupation == proposal.occupation(),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        self.collect(proposal)
    }

    pub(in crate::pool::banked_lifo) proof fn retire(
        tracked &mut self, tracked proposal: SponsoredProposal, ids: &FreeIds,
        release: IdRelease, tracked revision: &bitmap_inventory::samples, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            old(self).wf(), old(self).owns(proposal),
            release.occupation == proposal.occupation(),
            ids.released_at_revision(proposal.occupation().index as usize, release, *revision, entered, returned),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().remove(proposal.actor().key()),
            actor == proposal.actor(),
    {
        self.collect(proposal)
    }
}

} // verus!
