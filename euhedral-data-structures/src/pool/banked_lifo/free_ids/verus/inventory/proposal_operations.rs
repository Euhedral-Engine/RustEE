// verus: proven
//! Sampling and settling ordinary proposals in the record bitmap.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use crate::pool::banked_lifo::free_ids::{CandidateLoan, FreeIds};
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::id_model::{IdRelease, OccupationId};
use crate::pool::banked_lifo::trusted::proposal_custody::{ProposalCustody, SponsoredProposal};
use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement};
use crate::pool::banked_lifo::trusted::rejected_records::{RejectedHandoff, covers_handoff};
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};
use euhedral_weak_memory::thread_view::ThreadView;

use super::{Inventory, Revision, bitmap_inventory};

verus! {

impl Inventory {
    pub(in crate::pool::banked_lifo) proof fn sample_proposals(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
    ) -> (tracked observed: (bitmap_inventory::samples, Ghost<(Map<(nat, nat), OccupationId>, Map<nat, OccupationId>)>))
        requires
            self.valid(), self.proposal_registry().is_some(),
            self.proposal_registry().unwrap().0 == catalog.id(), parked.instance_id() == catalog.id(),
        ensures
            observed.0.instance_id() == self.id(),
            observed.0.key() == observed.0.value().revision,
            observed.0.value().valid(),
            observed.0.value().registered_claims(self.capacity(), self.locations()),
            forall|position: (nat, nat)| #[trigger] observed.1@.0.dom().contains(position) <==> {
                &&& position.1 == 0 && observed.1@.1.dom().contains(position.0)
                &&& Revision::of(observed.0).has_occupation(observed.1@.1[position.0])
            },
            forall|position: (nat, nat)| #[trigger] observed.1@.0.dom().contains(position) ==> {
                &&& position.0 < catalog.capacity() && !parked.value().dom().contains(position.0)
                &&& observed.1@.0[position] == observed.1@.1[position.0]
                &&& Revision::of(observed.0).has_occupation(observed.1@.0[position])
            },
        opens_invariants [self.namespace()]
    {
        let tracked observed;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked sample = self.machine.sample_current(&state.0);
            let tracked proposals = state.1.1.tracked_borrow();
            let positioned = ProposalCustody::sampled_positions(proposals, catalog, parked, &sample);
            observed = (sample, Ghost(positioned));
        });
        observed
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_proposal(&self, claim: SponsoredProposal) -> bool {
        &&& self.proposal_registry().is_some()
        &&& claim.custody() == self.proposal_registry().unwrap().2
        &&& claim.occupation().inventory == self.id()
    }

    pub(in crate::pool::banked_lifo) proof fn install_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked proposal: SponsoredProposal,
        head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
        ensures actor == proposal.actor(),
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            actor = ProposalCustody::install(&mut book, proposal, head, cas, entered, returned);
            state.1.1 = Some(book);
        });
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn transfer_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked proposal: SponsoredProposal,
        tracked handoff: &RejectedHandoff, decrement: RecordDecrement, retainer: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal),
            covers_handoff(*handoff, self.proposal_registry().unwrap().1, decrement, retainer),
            decrement.subject.1.binding.occupation == proposal.occupation(),
        ensures actor == proposal.actor(),
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            actor = ProposalCustody::transfer_rejected(&mut book, proposal, handoff, decrement, retainer);
            state.1.1 = Some(book);
        });
        actor
    }

    pub(in crate::pool::banked_lifo) proof fn retire_proposal(
        tracked &self, tracked credit: OpenInvariantCredit, tracked proposal: SponsoredProposal, ids: &FreeIds, id: usize,
        returned: IdRelease, tracked revision: &bitmap_inventory::samples, entered: ThreadView, finished: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            self.valid(), self.owns_proposal(proposal), returned.occupation == proposal.occupation(),
            proposal.occupation().index == id, ids.released_at_revision(id, returned, *revision, entered, finished),
        ensures actor == proposal.actor(),
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.1.tracked_take();
            actor = ProposalCustody::retire(&mut book, proposal, ids, id, returned, revision, entered, finished);
            state.1.1 = Some(book);
        });
        actor
    }
}

} // verus!
