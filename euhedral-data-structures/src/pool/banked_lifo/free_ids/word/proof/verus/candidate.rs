// verus: proven
//! Exclusive slot actor while its proposed record remains uninstalled.

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::backings::{AccountIdentity, BackingPred, BackingState};
use crate::pool::banked_lifo::trusted::id_model::{IdLease, IdRelease, OccupationId};
use crate::pool::banked_lifo::trusted::inventory::{Inventory, bitmap_inventory};
use crate::pool::banked_lifo::trusted::proposal_custody::SponsoredProposal;
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::PaidActor;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement};
use crate::pool::banked_lifo::trusted::rejected_records::{RejectedHandoff, covers_handoff};
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool::banked_lifo) tracked struct CandidateLoan {
    tracked proposal: SponsoredProposal,
    tracked claim: bitmap_inventory::samples,
}

impl CandidateLoan {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { self.proposal.actor() }

    pub(in crate::pool::banked_lifo) closed spec fn occupation(self) -> OccupationId { self.proposal.occupation() }

    pub(in crate::pool::banked_lifo) closed spec fn custody(self) -> InstanceId { self.proposal.custody() }

    pub(in crate::pool::banked_lifo) closed spec fn claim(self) -> bitmap_inventory::samples { self.claim }

    pub(in crate::pool::banked_lifo) closed spec fn claim_right(self) -> bitmap_inventory::proposal_claims {
        self.proposal.claim_right()
    }

    pub(in crate::pool::banked_lifo) open spec fn belongs_to(self, inventory: InstanceId, registry: Option<(InstanceId, InstanceId, InstanceId)>) -> bool {
        &&& registry.is_some()
        &&& self.occupation().inventory == inventory
        &&& self.custody() == registry.unwrap().2
    }

    pub(in crate::pool::banked_lifo) open spec fn has_claim_right(self) -> bool {
        let occupation = self.occupation();
        let actor = self.actor();
        let authority = self.claim_right();
        &&& authority.instance_id() == occupation.inventory
        &&& authority.key() == occupation.birth
        &&& authority.value() == (occupation.index, actor.instance_id(), actor.key())
    }

    pub(in crate::pool::banked_lifo) open spec fn accepts(actor: SlotActor) -> bool {
        actor.value().can_sponsor_record()
    }

    pub(in crate::pool::banked_lifo::free_ids) open spec fn sponsor_origin(actor: Option<PaidActor>) -> Option<(InstanceId, nat)> {
        if actor.is_some() {
            let sponsor = actor.unwrap().0;
            Some((sponsor.instance_id(), sponsor.key()))
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn issued(
        self, actor: SlotActor, bit: IdLease, revision: bitmap_inventory::samples,
    ) -> bool {
        &&& self.actor() == actor && self.claim() == revision
        &&& self.occupation() == bit.occupation_id()
        &&& self.has_claim_right()
        &&& revision.value().change.is_some()
        &&& revision.value().change.unwrap().record_sponsor == Some((actor.instance_id(), actor.key()))
    }

    pub(in crate::pool::banked_lifo::free_ids::word) proof fn reserve(
        actor: SlotActor, bit: IdLease, tracked sampled: bitmap_inventory::samples,
        tracked proposal: SponsoredProposal,
    ) -> (tracked loan: Self)
        requires
            Self::accepts(actor),
            sampled.instance_id() == bit.occupation_id().inventory,
            sampled.key() == bit.occupation_id().birth,
            sampled.value().valid(), sampled.value().occupations.get(bit.occupation_id().index) == Some(sampled.key()),
            sampled.value().change.is_some(),
            sampled.value().change.unwrap().record_sponsor == Some((actor.instance_id(), actor.key())),
            proposal.occupation() == bit.occupation_id() && proposal.actor() == actor,
            proposal.claim_right().instance_id() == bit.occupation_id().inventory,
            proposal.claim_right().key() == bit.occupation_id().birth,
            proposal.claim_right().value() == (bit.occupation_id().index, actor.instance_id(), actor.key()),
        ensures loan.issued(actor, bit, sampled), loan.custody() == proposal.custody(),
    {
        Self { proposal, claim: sampled }
    }

    pub(in crate::pool::banked_lifo) open spec fn installed_occupation(
        occupation: OccupationId, head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& cas.roots.is_some()
        &&& {
            let (previous, next) = cas.roots.unwrap();
            let event = cas.event;
            &&& cas.before.loc() == head.cohort_loc() && cas.after.loc() == head.cohort_loc()
            &&& previous.instance_id() == head.record_log_id() && next.instance_id() == head.record_log_id()
            &&& next.value().publication.is_some()
            &&& next.value().publication.unwrap().binding.occupation == occupation
            &&& previous.key() == event.load_timestamp && next.key() == previous.key() + 1
            &&& previous.value().word != next.value().word
            &&& previous.value().view == event.load_message_view && next.value().view == event.store_message_view
            &&& event.success_order == AcqRel && event.failure_order == Some(Acquire) && event.weak == Some(false)
            &&& update_success(cas.before, cas.after, entered, returned,
                previous.value().word, next.value().word, AcqRel, event)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn installation_witness(
        occupation: OccupationId, head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        Self::installed_occupation(occupation, head, cas, entered, returned)
    }

    pub(in crate::pool::banked_lifo) proof fn project_installation(
        occupation: OccupationId, head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    )
        requires Self::installation_witness(occupation, head, cas, entered, returned),
        ensures Self::installed_occupation(occupation, head, cas, entered, returned),
    {}

    pub(in crate::pool::banked_lifo) proof fn installed(
        tracked self, tracked inventory: &Inventory, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState,
        tracked live: &bitmap_inventory::census, tracked identity: AccountIdentity, head: &TaggedHead, cas: CohortCas,
        entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            identity.instance_id() == old(backing).0.id(),
            identity.value().0 == self.occupation(),
            cas.roots.is_some() && cas.roots.unwrap().1.value().identity == Some(identity.value().1),
            inventory.valid(), self.belongs_to(inventory.id(), inventory.proposal_registry()),
            BackingPred::moving_well(*old(backing), inventory.proposal_registry().unwrap().1),
            (live.instance_id(), live.key(), live.value()) == (
                self.occupation().inventory, self.occupation().index, self.occupation().birth,
            ),
            Self::installed_occupation(self.occupation(), head, cas, entered, returned),
        ensures
            final(backing).1.1.1.1.0.value().moving == old(backing).1.1.1.1.0.value().moving,
            actor.instance_id() == old(backing).0.catalog(), actor.value().can_pay_debt(),
            actor.value().can_sponsor_record(),
            actor == self.actor(),
            BackingPred::moving_well(*final(backing), inventory.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
            Self::installation_witness(self.occupation(), head, cas, entered, returned),
        opens_invariants [inventory.namespace()]
    {
        inventory.install_proposal(credit, backing, self.proposal, live, identity, head, cas, entered, returned)
    }

    pub(in crate::pool::banked_lifo) proof fn transferred(
        tracked self, tracked inventory: &Inventory, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState,
        tracked handoff: &RejectedHandoff, registry: InstanceId,
        decrement: RecordDecrement, retained: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            inventory.valid(), self.belongs_to(inventory.id(), inventory.proposal_registry()),
            BackingPred::well_formed(*old(backing), inventory.proposal_registry().unwrap().1), inventory.proposal_registry().unwrap().1 == registry,
            covers_handoff(*handoff, registry, decrement, retained),
            decrement.subject.1.binding.occupation == self.occupation(),
        ensures actor == self.actor(),
            BackingPred::well_formed(*final(backing), inventory.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
        opens_invariants [inventory.namespace()]
    {
        inventory.transfer_proposal(credit, backing, self.proposal, handoff, decrement, retained)
    }

    pub(in crate::pool::banked_lifo) proof fn retired(
        tracked self, tracked inventory: &Inventory, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState, ids: &FreeIds, id: usize,
        returned: IdRelease, tracked revision: &bitmap_inventory::samples,
        invoked: ThreadView, finished: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            inventory.valid(), self.belongs_to(inventory.id(), inventory.proposal_registry()),
            BackingPred::well_formed(*old(backing), inventory.proposal_registry().unwrap().1),
            returned.occupation == self.occupation(), self.occupation().index == id,
            ids.released_at_revision(id, returned, *revision, invoked, finished),
        ensures actor == self.actor(),
            BackingPred::well_formed(*final(backing), inventory.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
            revision.value().changed_birth == Some(self.occupation().birth),
        opens_invariants [inventory.namespace()]
    {
        inventory.retire_proposal(credit, backing, self.proposal, ids, id, returned, revision, invoked, finished)
    }
}

} // verus!
