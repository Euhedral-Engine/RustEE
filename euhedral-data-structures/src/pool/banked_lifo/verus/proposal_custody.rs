// verus: proven
//! Actor custody for a record proposal through its settlement.

use super::super::free_ids::{CandidateLoan, FreeIds};
use super::super::tagged::TaggedHead;
use super::id_model::{IdRelease, OccupationId};
use super::inventory::bitmap_inventory;
use super::refs_model::{RawRetainer, RecordDecrement};
use super::rejected_records::{RejectedHandoff, covers_handoff};
use super::root_records::CohortCas;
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
            pub live: Map<nat, (OccupationId, SlotActor)>,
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
                let (occupation, actor) = self.live[id];
                let (stored, authority) = self.sponsors[id];
                &&& occupation.inventory == self.inventory
                &&& self.tickets[id] == (occupation, actor)
                &&& actor == stored && actor.key() == id && actor.instance_id() == self.catalog
                &&& CandidateLoan::accepts(actor)
                &&& authority.instance_id() == self.inventory && authority.key() == occupation.birth
                &&& authority.value() == (occupation.index, self.catalog, id)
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
            }
        }

        transition! {
            lodge(occupation: OccupationId, sponsor: (SlotActor, bitmap_inventory::proposal_claims)) {
                let (actor, authority) = sponsor;
                let id = actor.key();
                require(occupation.inventory == pre.inventory && actor.instance_id() == pre.catalog);
                require(CandidateLoan::accepts(actor));
                require(authority.instance_id() == pre.inventory && authority.key() == occupation.birth);
                require(authority.value() == (occupation.index, pre.catalog, id));
                require(!pre.live.dom().contains(id));
                add tickets += [id => (occupation, actor)];
                deposit sponsors += [id => sponsor];
                update live = pre.live.insert(id, (occupation, actor));
            }
        }

        property! {
            sponsor_at(id: nat) {
                require(pre.live.dom().contains(id));
                let sponsor = pre.sponsors[id];
                assert(sponsor.0.key() == id && sponsor.0.instance_id() == pre.catalog);
                guard sponsors >= [id => sponsor];
            }
        }

        property! {
            current_ticket(id: nat, owner: (OccupationId, SlotActor)) {
                have tickets >= [id => owner];
                assert(pre.live.get(id) == Some(owner));
                assert(owner.1.key() == id);
            }
        }

        transition! {
            collect(id: nat, owner: (OccupationId, SlotActor)) {
                remove tickets -= [id => owner];
                assert(pre.live.get(id) == Some(owner));
                withdraw sponsors -= [id => pre.sponsors[id]];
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

    pub(in crate::pool::banked_lifo) closed spec fn active(self) -> Map<nat, (OccupationId, SlotActor)> { self.live.value() }

    pub(in crate::pool::banked_lifo) closed spec fn wf(self) -> bool { self.live.instance_id() == self.book.id() }

    pub(in crate::pool::banked_lifo) closed spec fn owns(self, proposal: SponsoredProposal) -> bool {
        proposal.ticket.instance_id() == self.book.id()
    }

    pub(in crate::pool::banked_lifo) proof fn observe(tracked &self, tracked proposal: &SponsoredProposal)
        requires self.wf(), self.owns(*proposal),
        ensures self.active().get(proposal.actor().key()) == Some((proposal.occupation(), proposal.actor())),
    {
        self.book.current_ticket(proposal.ticket.key(), proposal.ticket.value(), &self.live, &proposal.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn new(inventory: InstanceId, catalog: InstanceId, backing: InstanceId)
        -> (tracked ledger: Self)
        ensures ledger.wf(), ledger.active().is_empty(), ledger.registry() == (inventory, catalog, backing),
    {
        let tracked (Tracked(book), Tracked(live), _) = record_proposals::Instance::start(inventory, catalog, backing);
        Self { book, live }
    }

    pub(in crate::pool::banked_lifo) proof fn lodge(
        tracked &mut self, occupation: OccupationId, tracked mut actor: SlotActor,
        tracked authority: bitmap_inventory::proposal_claims,
    ) -> (tracked proposal: SponsoredProposal)
        requires
            old(self).wf(), CandidateLoan::accepts(actor),
            occupation.inventory == old(self).registry().0 && actor.instance_id() == old(self).registry().1,
            authority.instance_id() == occupation.inventory && authority.key() == occupation.birth,
            authority.value() == (occupation.index, actor.instance_id(), actor.key()),
        ensures
            final(self).wf(), final(self).registry() == old(self).registry(),
            final(self).active() == old(self).active().insert(actor.key(), (occupation, actor)),
            final(self).owns(proposal), proposal.occupation() == occupation, proposal.actor() == actor,
    {
        let id = actor.key();
        if self.live.value().dom().contains(id) {
            let tracked earlier = self.book.sponsor_at(id, &self.live);
            actor.unique(&earlier.0);
            assert(false);
        }
        let tracked sponsor = (actor, authority);
        let tracked ticket = self.book.lodge(occupation, sponsor, &mut self.live, sponsor);
        SponsoredProposal { ticket }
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
