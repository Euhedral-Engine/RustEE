// verus: proven
//! Sampling and settling ordinary proposals in the record bitmap.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use crate::pool::banked_lifo::free_ids::{CandidateLoan, FreeIds, prefix_mask_bits};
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
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ThreadView;

use super::{Inventory, InventoryChange, Revision, bitmap_inventory};

verus! {

broadcast use group_view_history;

impl Inventory {
    pub(in crate::pool::banked_lifo) proof fn reserve(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        change: InventoryChange, tracked actor: SlotActor, tracked backing: &mut BackingState,
    ) -> (tracked result: (
        bitmap_inventory::words, bitmap_inventory::samples, bitmap_inventory::occupations, bitmap_inventory::census,
        SponsoredProposal,
    ))
        requires
            self.valid(), self.anchor_budget().is_none(), change.valid(), !change.available, change.registered(self.capacity(), self.locations()),
            self.proposal_registry().is_some(), self.proposal_registry().unwrap().0 == actor.instance_id(),
            BackingPred::well_formed(*old(backing), self.proposal_registry().unwrap().1),
            actor.instance_id() == old(backing).0.catalog(),
            change.record_sponsor == Some((actor.instance_id(), actor.key())), actor.value().can_sponsor_record(),
            word.instance_id() == self.id(), word.key() == change.word,
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp),
        ensures
            result.0.instance_id() == self.id(), result.0.key() == change.word,
            result.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1),
            result.1.instance_id() == self.id(), result.1.value().valid(),
            result.1.value().revision == result.1.key(),
            result.1.value().change == Some(change),
            result.2.instance_id() == self.id() && result.2.key() == change.index(),
            result.2.value() == result.1.key(),
            result.1.value().occupations[change.index()] == result.2.value(),
            result.3.instance_id() == self.id() && result.3.key() == result.2.key(),
            result.3.value() == result.2.value(),
            result.4.custody() == self.proposal_registry().unwrap().2,
            result.4.occupation() == (OccupationId { inventory: self.id(), index: result.2.key(), birth: result.2.value() }),
            result.4.actor() == actor,
            BackingPred::well_formed(*final(backing), self.proposal_registry().unwrap().1),
            final(backing).0 == old(backing).0,
            result.4.claim_right().instance_id() == self.id() && result.4.claim_right().key() == result.2.value(),
            result.4.claim_right().value() == (change.index(), actor.instance_id(), actor.key()),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            state.0.value().advance_directory(change, self.capacity(), self.locations());
            let before = state.0.value();
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            prefix_mask_bits(self.capacity(), change.word, change.bit);
            assert(!before.occupied.contains(change.index()));
            let tracked (Tracked(word), Tracked(occupation), Tracked(census), Tracked(observed), Tracked(mut claims)) =
                self.machine.reserve(change, word, &mut state.0);
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            let tracked authority = claims.remove(observed.key());
            let origin = OccupationId { inventory: self.id(), index: occupation.key(), birth: occupation.value() };
            let tracked mut book = state.1.1.tracked_take();
            let roles = ProposalCustody::installed(book);
            let tracked proposal = ProposalCustody::lodge(&mut book, backing, origin, actor, authority);
            assert(!roles.dom().contains(change.index())) by {
                if roles.dom().contains(change.index()) {
                    assert(before.occupations.get(change.index()) == Some(roles[change.index()].occupation.birth));
                    assert(before.occupations.dom().contains(change.index()));
                }
            }
            assert(ProposalCustody::installed_live(book, state.0.value()));
            state.1.1 = Some(book);
            result = (word, observed, occupation, census, proposal);
        });
        result
    }

    pub proof fn retire(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        change: InventoryChange, tracked occupation: bitmap_inventory::occupations, tracked census: bitmap_inventory::census,
    ) -> (tracked result: (bitmap_inventory::words, bitmap_inventory::samples))
        requires
            self.valid(), self.anchor_budget().is_none(), change.valid(), change.available, change.registered(self.capacity(), self.locations()),
            word.instance_id() == self.id(), word.key() == change.word,
            occupation.instance_id() == self.id() && occupation.key() == change.index(),
            census.instance_id() == self.id() && census.key() == occupation.key() && census.value() == occupation.value(),
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp),
        ensures
            result.0.instance_id() == self.id(), result.0.key() == change.word,
            result.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1),
            result.1.instance_id() == self.id(), result.1.value().valid(),
            result.1.value().revision == result.1.key(),
            result.1.value().change == Some(change),
            result.1.value().changed_birth == Some(occupation.value()),
            !result.1.value().occupied.contains(change.index()),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            state.0.value().advance_directory(change, self.capacity(), self.locations());
            self.machine.census_at(census.key(), census.value(), &census, &state.0);
            let prior = state.0.value();
            let retired = OccupationId { inventory: self.id(), index: occupation.key(), birth: occupation.value() };
            let tracked (Tracked(word), Tracked(observed)) =
                self.machine.retire(change, occupation.value(), word, occupation, census, &mut state.0);
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            if state.1.1.is_some() {
                let tracked mut book = state.1.1.tracked_take();
                let roles = ProposalCustody::installed(book);
                if roles.dom().contains(retired.index) {
                    assert(roles[retired.index].names(self.id(), retired.index));
                    assert(prior.occupations.get(retired.index) == Some(roles[retired.index].occupation.birth));
                    assert(roles[retired.index].occupation == retired);
                }
                ProposalCustody::retire_installed(&mut book, retired, &observed);
                state.1.1 = Some(book);
            }
            result = (word, observed);
        });
        result
    }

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
        tracked floor: Option<&bitmap_inventory::samples>, tracked proposal: Option<&SponsoredProposal>,
    ) -> (tracked observed: ProposalSample)
        requires
            self.valid(), self.proposal_registry().is_some(),
            proposal.is_some() ==> self.owns_proposal(*proposal.unwrap()),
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
            proposal.is_some() ==> observed.holds(*proposal.unwrap()),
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
            observed = ProposalCustody::sampled_positions(proposals, backing, catalog, parked, sample, proposal);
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
