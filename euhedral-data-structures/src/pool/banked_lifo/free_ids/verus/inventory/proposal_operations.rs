// verus: proven
//! Sampling and settling ordinary proposals in the record bitmap.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use crate::pool::banked_lifo::free_ids::{CandidateLoan, FreeIds};
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState};
use crate::pool::banked_lifo::trusted::id_model::{IdRelease, OccupationId};
use crate::pool::banked_lifo::trusted::proposal_custody::{
    ProposalCustody, ProposalSample, SponsoredProposal,
};
use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement};
use crate::pool::banked_lifo::trusted::rejected_records::{RejectedHandoff, covers_handoff};
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};
use euhedral_weak_memory::thread_view::ThreadView;

use super::{Inventory, Revision, bitmap_inventory};

verus! {

impl Inventory {
    /// Match a held record generation against the inventory at its current revision.
    pub(in crate::pool::banked_lifo) proof fn match_live_occupation(
        tracked &self, tracked current: &bitmap_inventory::current,
        tracked live: &bitmap_inventory::census,
    )
        requires
            current.instance_id() == self.id(),
            live.instance_id() == self.id(),
        ensures current.value().occupations.get(live.key()) == Some(live.value()),
    {
        self.machine.census_at(live.key(), live.value(), live, current);
    }

    pub(in crate::pool::banked_lifo) proof fn sample_proposals(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked backing: &BackingState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        tracked floor: Option<&bitmap_inventory::samples>,
    ) -> (tracked observed: ProposalSample)
        requires
            self.valid(), self.proposal_registry().is_some(),
            self.proposal_registry().unwrap().0 == catalog.id(), parked.instance_id() == catalog.id(),
            backing.0.id() == self.proposal_registry().unwrap().1 && backing.1.0.instance_id() == backing.0.id(),
            floor.is_some() ==> floor.unwrap().instance_id() == self.id(),
        ensures
            observed.records().instance_id() == self.id(),
            observed.records().key() == observed.records().value().revision,
            observed.records().value().valid(),
            observed.records().value().registered_claims(self.capacity(), self.locations()),
            observed.book() == self.proposal_registry().unwrap().2,
            observed.parked() == parked.value(), observed.projects(catalog.capacity()),
            observed.in_first_positions(backing.1.0.value().first_positions),
            floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), Revision::of(observed.records())),
        opens_invariants [self.namespace()]
    {
        let tracked observed;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            if floor.is_some() {
                let tracked prior = floor.tracked_unwrap();
                self.machine.earlier_sample(prior.key(), prior.value(), &state.0, prior);
            }
            let tracked sample = self.machine.sample_current(&state.0);
            let tracked proposals = state.1.1.tracked_borrow();
            observed = ProposalCustody::sampled_positions(proposals, backing, catalog, parked, sample);
        });
        observed
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_proposal(&self, claim: SponsoredProposal) -> bool {
        &&& self.proposal_registry().is_some()
        &&& claim.custody() == self.proposal_registry().unwrap().2
        &&& claim.occupation().inventory == self.id()
    }

    pub(in crate::pool::banked_lifo) proof fn install_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal,
        tracked live: &bitmap_inventory::census,
        head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal),
            BackingPred::well_formed(*old(backing), self.proposal_registry().unwrap().1),
            (live.instance_id(), live.key(), live.value()) == (
                proposal.occupation().inventory, proposal.occupation().index, proposal.occupation().birth,
            ),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
        ensures actor == proposal.actor(),
            BackingPred::well_formed(*final(backing), self.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            self.match_live_occupation(&state.0, live);
            actor = ProposalCustody::install(&mut book, backing, proposal, head, cas, entered, returned, state.0.value());
            state.1.1 = Some(book);
        });
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn transfer_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal,
        tracked handoff: &RejectedHandoff, decrement: RecordDecrement, retainer: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal),
            BackingPred::well_formed(*old(backing), self.proposal_registry().unwrap().1),
            covers_handoff(*handoff, self.proposal_registry().unwrap().1, decrement, retainer),
            decrement.subject.1.binding.occupation == proposal.occupation(),
        ensures actor == proposal.actor(),
            BackingPred::well_formed(*final(backing), self.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            actor = ProposalCustody::transfer_rejected(&mut book, backing, proposal, handoff, decrement, retainer);
            state.1.1 = Some(book);
        });
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn retire_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked backing: &mut BackingState, tracked proposal: SponsoredProposal, ids: &FreeIds, id: usize,
        returned: IdRelease, tracked revision: &bitmap_inventory::samples, entered: ThreadView, finished: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal),
            BackingPred::well_formed(*old(backing), self.proposal_registry().unwrap().1), returned.occupation == proposal.occupation(),
            proposal.occupation().index == id, ids.released_at_revision(id, returned, *revision, entered, finished),
        ensures actor == proposal.actor(),
            BackingPred::well_formed(*final(backing), self.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            actor = ProposalCustody::retire(&mut book, backing, proposal, ids, id, returned, revision, entered, finished);
            state.1.1 = Some(book);
        });
        actor
    }
}

} // verus!
