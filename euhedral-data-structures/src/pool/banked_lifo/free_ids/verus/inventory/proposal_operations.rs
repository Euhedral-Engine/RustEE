// verus: proven
//! Sampling and settling ordinary proposals in the record bitmap.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use crate::pool::banked_lifo::free_ids::{CandidateLoan, FreeIds, prefix_mask_bits};
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::backings::{
    AccountIdentity, BackingPred, BackingState, CountDebit, MemberKey, same_member_units,
};
use crate::pool::banked_lifo::trusted::debt_calls::{DebtKey, DebtLedger};
use crate::pool::banked_lifo::trusted::id_model::{IdRelease, OccupationId};
use crate::pool::banked_lifo::trusted::proposal_custody::{
    ProposalCustody, ProposalSample, ProposalState, SponsoredProposal,
};
use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement};
use crate::pool::banked_lifo::trusted::rejected_records::{RejectedHandoff, covers_handoff};
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, RecordGrant, SlotActorCatalog};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ThreadView;

use super::{Inventory, InventoryChange, InventorySnapshot, Revision, bitmap_inventory, covered};

verus! {

broadcast use group_view_history;

/// Settlement only removes one sponsor. Any still-live generation must
/// pass to the installed book or to the surviving raw holders.
proof fn preserve_coverage(
    before: ProposalState, book: ProposalState,
    before_handoffs: Map<nat, RejectedHandoff>, handed: Map<nat, RejectedHandoff>,
    snapshot: InventorySnapshot, proposal: SponsoredProposal,
)
    requires
        covered(before, before_handoffs, snapshot),
        ProposalCustody::registry(before) == ProposalCustody::registry(book),
        ProposalCustody::registry(book).0 == proposal.occupation().inventory,
        ProposalCustody::active(before).dom().contains(proposal.actor().key()),
        ProposalCustody::active(before)[proposal.actor().key()].0 == proposal.occupation(),
        ProposalCustody::active(book) == ProposalCustody::active(before).remove(proposal.actor().key()),
        {
            let target = proposal.occupation();
            let installed = ProposalCustody::installed(book);
            let live = snapshot.occupations.get(target.index) == Some(target.birth);
            &&& installed == ProposalCustody::installed(before) || (live
                && installed.remove(target.index) == ProposalCustody::installed(before).remove(target.index))
            &&& handed == before_handoffs || (live
                && handed.remove(target.index) == before_handoffs.remove(target.index))
            &&& live ==> {
                ||| installed.dom().contains(target.index) && installed[target.index].occupation == target
                ||| handed.dom().contains(target.index)
                    && handed[target.index].instance_id() == ProposalCustody::registry(book).2
                    && handed[target.index].value().binding.occupation == target
            }
        },
    ensures covered(book, handed, snapshot),
{
    let old_offers = ProposalCustody::active(before);
    let old_installed = ProposalCustody::installed(before);
    let departing = proposal.actor().key();
    let offers = ProposalCustody::active(book);
    let installed = ProposalCustody::installed(book);
    let registry = ProposalCustody::registry(book);
    assert forall|id: nat| #[trigger] snapshot.occupations.dom().contains(id) implies {
        let live = OccupationId { inventory: registry.0, index: id, birth: snapshot.occupations[id] };
        ||| installed.dom().contains(id) && installed[id].occupation == live
        ||| handed.dom().contains(id) && handed[id].instance_id() == registry.2
            && handed[id].value().binding.occupation == live
        ||| exists|key: nat| #[trigger] offers.dom().contains(key) && offers[key].0 == live
    } by {
        let live = OccupationId { inventory: registry.0, index: id, birth: snapshot.occupations[id] };
        if live != proposal.occupation() {
            assert(snapshot.occupations.get(id) == Some(live.birth));
            if before_handoffs != handed {
                assert(id != proposal.occupation().index);
                assert(before_handoffs.remove(proposal.occupation().index).get(id) == before_handoffs.get(id));
                assert(handed.remove(proposal.occupation().index).get(id) == handed.get(id));
            }
            assert(before_handoffs.get(id) == handed.get(id));
            if installed != old_installed {
                assert(id != proposal.occupation().index);
                assert(old_installed.remove(proposal.occupation().index).get(id) == old_installed.get(id));
                assert(installed.remove(proposal.occupation().index).get(id) == installed.get(id));
            }
            assert(old_installed.get(id) == installed.get(id));
            if exists|key: nat| #[trigger] old_offers.dom().contains(key) && old_offers[key].0 == live {
                let key = choose|key: nat| #[trigger] old_offers.dom().contains(key) && old_offers[key].0 == live;
                assert(key != departing);
                assert(offers.dom().contains(key) && offers[key].0 == live);
            }
        }
    }
    assert(covered(book, handed, snapshot));
}

impl Inventory {
    /// Once a member has left the ledger, a still occupied publication
    /// must retain the debit for that member, even after a transfer.
    proof fn member_charges(
        tracked &self, tracked current: &bitmap_inventory::current, tracked backing: &BackingState,
        keys: Set<MemberKey>,
    )
        requires
            backing.0.id() == backing.1.0.instance_id(), backing.1.1.1.1.0.instance_id() == backing.0.id(),
            self.valid(), current.instance_id() == self.id(),
            keys.subset_of(backing.1.0.value().assigned.dom()),
        ensures
            forall|key: MemberKey| #[trigger] keys.contains(key) ==> {
                let rows = backing.1.0.value();
                let original = rows.assigned[key];
                let revision = Revision { inventory: self.id(), snapshot: current.value() };
                revision.has_occupation(original.occupation()) ==> {
                    if rows.unit_of(key).is_some() {
                        &&& rows.counted_units().dom().contains(key)
                        &&& same_member_units(original, rows.counted_units()[key])
                    } else {
                        backing.1.1.1.1.0.value().covered(CountDebit::member_only(key, original))
                    }
                }
            },
        decreases keys.len(),
    {
        if !keys.is_empty() {
            let key = keys.choose();
            let rows = backing.1.0.value();
            let original = rows.assigned[key];
            backing.0.assignment_at(key, &backing.1.0, &backing.1.1.1.1.0);
            let revision = Revision { inventory: self.id(), snapshot: current.value() };
            if revision.has_occupation(original.occupation()) {
                if rows.unit_of(key).is_some() {
                    assert(rows.counted_units().dom().contains(key));
                } else if rows.retired[key].1.is_some() {
                    let tracked retired = backing.0.returned_assignment(key, &backing.1.0);
                    self.excludes_retired(current, original.occupation(), retired.1.tracked_borrow());
                }
            }
            let rest = keys.remove(key);
            self.member_charges(current, backing, rest);
            assert forall|member: MemberKey| #[trigger] keys.contains(member) implies {
                let original = rows.assigned[member];
                revision.has_occupation(original.occupation()) ==> {
                    if rows.unit_of(member).is_some() {
                        &&& rows.counted_units().dom().contains(member)
                        &&& same_member_units(original, rows.counted_units()[member])
                    } else {
                        backing.1.1.1.1.0.value().covered(CountDebit::member_only(member, original))
                    }
                }
            } by {
                if member != key { assert(rest.contains(member)); }
            }
        }
    }

    /// No current occupation has already been returned. Any matching
    /// retirement therefore paid the principal without converting its pin.
    proof fn check_retirements(
        tracked &self, tracked current: &bitmap_inventory::current, tracked backing: &BackingState,
    )
        requires self.valid(), current.instance_id() == self.id(),
            backing.1.1.1.1.0.instance_id() == backing.0.id(),
        ensures backing.1.1.1.1.0.value().retirements_at(Revision { inventory: self.id(), snapshot: current.value() }),
    {
        let tracked census = &backing.1.1.1.1.0;
        let book = census.value();
        let revision = Revision { inventory: self.id(), snapshot: current.value() };
        if !book.retirements_at(revision) {
            let key = choose|key: nat| #[trigger] book.retired_roots.dom().contains(key) && {
                let receipt = book.retired_roots[key].0;
                revision.has_occupation(receipt.occupation())
                    && (!book.covered(receipt.principal()) || book.conversions.dom().contains(receipt.publication()))
            };
            let tracked pair = backing.0.retirement_at(key, census);
            let receipt = pair.0;
            if receipt.returned_at().is_some() {
                let tracked retired = pair.0.returned();
                self.excludes_retired(current, receipt.occupation(), retired);
            }
            backing.0.unconverted(census, &pair.1);
            assert(false);
        }
    }

    proof fn excludes_retired(
        tracked &self, tracked current: &bitmap_inventory::current, slot: OccupationId,
        tracked retired: &bitmap_inventory::samples,
    )
        requires
            self.valid(), current.instance_id() == self.id(),
            slot.returned_by(*retired),
        ensures !((Revision { inventory: self.id(), snapshot: current.value() }).has_occupation(slot)),
    {
        if slot.inventory == self.id() {
            self.machine.earlier_sample(retired.key(), retired.value(), current, retired);
            assert(slot.birth < retired.value().revision);
            assert(!retired.value().occupied.contains(slot.index));
        }
    }

    pub(in crate::pool::banked_lifo) proof fn reserve(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        change: InventoryChange, tracked actor: SlotActor, tracked grant: RecordGrant, tracked backing: &mut BackingState,
    ) -> (tracked result: (
        bitmap_inventory::words, bitmap_inventory::samples, bitmap_inventory::occupations, bitmap_inventory::census,
        SponsoredProposal,
    ))
        requires
            self.valid(), self.anchor_budget().is_none(), change.valid(), !change.available, change.registered(self.capacity(), self.locations()),
            self.proposal_registry().is_some(), self.proposal_registry().unwrap().0 == actor.instance_id(),
            grant.instance_id() == actor.instance_id(), grant.count() == 1,
            BackingPred::well_formed(*old(backing), self.proposal_registry().unwrap().1),
            actor.instance_id() == old(backing).0.catalog(),
            change.record_sponsor == Some((actor.instance_id(), actor.key())), actor.value().can_sponsor_record(),
            word.instance_id() == self.id(), word.key() == change.word,
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp, word.value().3),
        ensures
            result.0.instance_id() == self.id(), result.0.key() == change.word,
            result.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, word.value().3 + 1),
            result.1.value().counted(), word.value().3 < result.1.key(),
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
            state.0.value().record_issue(self.proposal_registry(), self.capacity(), self.locations(), change);
            let before = state.0.value();
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            prefix_mask_bits(self.capacity(), change.word, change.bit);
            assert(!before.occupied.contains(change.index()));
            let tracked (Tracked(word), Tracked(occupation), Tracked(census), Tracked(observed), Tracked(mut claims)) =
                self.machine.reserve(change, word.value().3, word, &mut state.0);
            assert(!before.births.dom().contains(before.revision + 1));
            assert(state.0.value().births.len() == before.births.len() + 1);
            if state.1.1.1.0.is_some() {
                let tracked mut held = state.1.1.1.0.tracked_take();
                held.join(grant);
                state.1.1.1.0 = Some(held);
            } else {
                state.1.1.1.0 = Some(grant);
            }
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            let tracked authority = claims.remove(observed.key());
            let origin = OccupationId { inventory: self.id(), index: occupation.key(), birth: occupation.value() };
            let tracked mut book = state.1.0.1.tracked_take();
            let roles = ProposalCustody::installed(book);
            let tracked proposal = ProposalCustody::lodge(&mut book, backing, origin, actor, authority);
            ProposalCustody::observe(&book, &proposal);
            assert(ProposalCustody::active(book).dom().contains(actor.key()));
            assert(ProposalCustody::active(book)[actor.key()].0 == origin);
            assert(!roles.dom().contains(change.index())) by {
                if roles.dom().contains(change.index()) {
                    assert(before.occupations.get(change.index()) == Some(roles[change.index()].occupation.birth));
                    assert(before.occupations.dom().contains(change.index()));
                }
            }
            assert(ProposalCustody::installed_live(book, state.0.value()));
            state.1.0.1 = Some(book);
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
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp, word.value().3),
        ensures
            result.0.instance_id() == self.id(), result.0.key() == change.word,
            result.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, word.value().3 + 1),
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
            state.0.value().record_issue(self.proposal_registry(), self.capacity(), self.locations(), change);
            self.machine.census_at(census.key(), census.value(), &census, &state.0);
            let prior = state.0.value();
            let retired = OccupationId { inventory: self.id(), index: occupation.key(), birth: occupation.value() };
            let tracked (Tracked(word), Tracked(observed)) =
                self.machine.retire(change, occupation.value(), word.value().3, word, occupation, census, &mut state.0);
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            if state.1.0.1.is_some() {
                let tracked mut book = state.1.0.1.tracked_take();
                let roles = ProposalCustody::installed(book);
                if roles.dom().contains(retired.index) {
                    assert(roles[retired.index].names(self.id(), retired.index));
                    assert(prior.occupations.get(retired.index) == Some(roles[retired.index].occupation.birth));
                    assert(roles[retired.index].occupation == retired);
                }
                ProposalCustody::retire_installed(&mut book, retired, &observed);
                if state.1.1.0.dom().contains(retired.index) {
                    let tracked _retired = state.1.1.0.tracked_remove(retired.index);
                }
                state.1.0.1 = Some(book);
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
        tracked floor: Option<&bitmap_inventory::samples>, tracked previous: Option<&bitmap_inventory::samples>,
        tracked proposal: Option<&SponsoredProposal>,
        debts: DebtLedger, tracked receipts: &Map<DebtKey, bitmap_inventory::samples>,
    ) -> (tracked observed: ProposalSample)
        requires
            forall|key: DebtKey| #[trigger] debts.discharged.dom().contains(key) ==> {
                let done = debts.discharged[key];
                if done.bitmap_receipt().is_some() {
                    &&& receipts.get(key) == done.bitmap_receipt()
                    &&& done.units().occupation().returned_by(receipts[key])
                } else {
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
                }
            },
            backing.1.1.1.1.0.instance_id() == backing.0.id(),
            BackingPred::accounted_raw(BackingPred::lane_accounts(*backing)),
            self.valid(), self.proposal_registry().is_some(),
            proposal.is_some() ==> self.owns_proposal(*proposal.unwrap()),
            self.proposal_registry().unwrap().0 == catalog.id(), parked.instance_id() == catalog.id(),
            backing.0.id() == self.proposal_registry().unwrap().1 && backing.1.0.instance_id() == backing.0.id(),
            floor.is_some() ==> floor.unwrap().instance_id() == self.id(),
            previous.is_some() ==> previous.unwrap().instance_id() == self.id(),
        ensures
            forall|key: MemberKey| #[trigger] backing.1.0.value().assigned.dom().contains(key) ==> {
                let rows = backing.1.0.value();
                let original = rows.assigned[key];
                Revision::of(observed.records()).has_occupation(original.occupation()) ==> {
                    if rows.unit_of(key).is_some() {
                        &&& rows.counted_units().dom().contains(key)
                        &&& same_member_units(original, rows.counted_units()[key])
                    } else {
                        backing.1.1.1.1.0.value().covered(CountDebit::member_only(key, original))
                    }
                }
            },
            forall|key: DebtKey| #[trigger] debts.discharged.dom().contains(key) ==> {
                let done = debts.discharged[key];
                Revision::of(observed.records()).has_occupation(done.units().occupation()) ==>
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
            },
            backing.1.1.1.1.0.value().retirements_at(Revision::of(observed.records())),
            observed.accounts() == backing.1.1.1.1.0.value().accounts,
            forall|index: nat| #[trigger] observed.installed().dom().contains(index)
                ==> backing.1.1.1.1.0.value().identifies(observed.installed()[index].identity),
            observed.accounts_raw(backing.1.1.1.0.value()),
            observed.records().instance_id() == self.id(),
            observed.records().key() == observed.records().value().revision,
            observed.records().value().valid(),
            observed.records().value().registered_claims(self.capacity(), self.locations()),
            observed.book() == self.proposal_registry().unwrap().2,
            observed.parked() == parked.value(), observed.projects(catalog.capacity()),
            observed.in_first_positions(backing.1.0.value().first_positions),
            observed.complete(backing.1.0.value().rejected),
            previous.is_some() ==> previous.unwrap().key() <= observed.records().key(),
            floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), Revision::of(observed.records())),
            floor.is_some() ==> floor.unwrap().key() == floor.unwrap().value().revision,
            proposal.is_some() ==> observed.holds(*proposal.unwrap()),
        opens_invariants [self.namespace()]
    {
        let tracked observed;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            if previous.is_some() {
                let tracked earlier = previous.tracked_unwrap();
                self.machine.earlier_sample(earlier.key(), earlier.value(), &state.0, earlier);
            }
            if floor.is_some() {
                let tracked prior = floor.tracked_unwrap();
                self.machine.earlier_sample(prior.key(), prior.value(), &state.0, prior);
            }
            let tracked sample = self.machine.sample_current(&state.0);
            let tracked proposals = state.1.0.1.tracked_borrow();
            observed = ProposalCustody::sampled_positions(proposals, backing, catalog, parked, sample, proposal);
            self.check_retirements(&state.0, backing);
            self.member_charges(&state.0, backing, backing.1.0.value().assigned.dom());
            let bad = debts.discharged.dom().filter(|key: DebtKey| {
                let done = debts.discharged[key];
                Revision::of(observed.records()).has_occupation(done.units().occupation()) &&
                    !backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
            });
            if !bad.is_empty() {
                let key = bad.choose();
                assert(debts.discharged.dom().contains(key));
                let done = debts.discharged[key];
                assert(done.bitmap_receipt().is_some());
                let tracked prior = receipts.tracked_borrow(key);
                self.excludes_retired(&state.0, done.units().occupation(), prior);
                assert(false);
            }
            assert forall|key: DebtKey| #[trigger] debts.discharged.dom().contains(key) implies {
                let done = debts.discharged[key];
                Revision::of(observed.records()).has_occupation(done.units().occupation()) ==>
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
            } by { assert(!bad.contains(key)); }
            let records = sample.value();
            let raw = BackingPred::raw_accounts(*backing);
            let installed = observed.installed();
            // A return may already have cleared the raw lane of another
            // generation. Its sample precludes this one still being installed.
            if !observed.accounts_raw(raw.lanes) {
                let index = choose|index: nat| #[trigger] installed.dom().contains(index)
                    && exists|actor: nat| #[trigger] observed.accounts()[installed[index].identity.value().2].raw.contains(actor)
                        && !observed.lane_at(index, actor, raw.lanes);
                let slot = installed[index].occupation;
                let id = installed[index].identity.value().2;
                let actor = choose|actor: nat| #[trigger] observed.accounts()[id].raw.contains(actor)
                    && !observed.lane_at(index, actor, raw.lanes);
                assert(observed.installed_at_revision());
                assert(raw.rows[id].occupation == slot);
                if raw.returned_before(slot) {
                    let key = choose|key: Ghost<OccupationId>| #[trigger] raw.returns.dom().contains(key) && key@ == slot;
                    let tracked retired = backing.1.1.1.1.1.tracked_borrow(key);
                    self.machine.earlier_sample(retired.key(), retired.value(), &state.0, retired);
                    assert(slot.birth < retired.value().revision);
                    assert(!retired.value().occupied.contains(index));
                    assert(false);
                }
                assert(raw.active(id, actor));
                assert(raw.witnessed(id, actor));
                assert(false);
            }
            let rejected = backing.1.0.value().rejected;
            if !observed.complete(rejected) {
                let index = choose|index: nat| #[trigger] records.occupied.contains(index)
                    && !observed.has_role(index, rejected);
                let occupation = OccupationId { inventory: self.id(), index, birth: records.occupations[index] };
                assert(records.occupations.dom().contains(index));
                let pending = ProposalCustody::active(*proposals);
                if exists|actor: nat| #[trigger] pending.dom().contains(actor) && pending[actor].0 == occupation {
                    let actor = choose|actor: nat| #[trigger] pending.dom().contains(actor) && pending[actor].0 == occupation;
                    assert(observed.pending().dom().contains(actor));
                    assert(observed.pending()[actor] == occupation);
                    assert(observed.positions().dom().contains((actor, 0nat)));
                    assert(false);
                }
                assert(state.1.1.0.dom().contains(occupation.index));
                let tracked origin = state.1.1.0.tracked_borrow(occupation.index);
                let key = origin.key();
                backing.0.handoff_position(key, origin.value(), &backing.1.0, origin);
                assert(!rejected.dom().contains(key));
                let tracked retired = backing.0.retired_handoff(key, &backing.1.0);
                self.machine.earlier_sample(retired.key(), retired.value(), &state.0, retired);
                assert(occupation.birth < retired.value().revision);
                assert(!retired.value().occupied.contains(index));
                assert(false);
            }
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
        tracked live: &bitmap_inventory::census, tracked identity: AccountIdentity,
        head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            identity.instance_id() == old(backing).0.id(),
            identity.value().0 == proposal.occupation(),
            cas.roots.is_some() && cas.roots.unwrap().1.value().identity == Some(identity.value().1),
            self.valid(), self.owns_proposal(proposal),
            BackingPred::moving_well(*old(backing), self.proposal_registry().unwrap().1),
            (live.instance_id(), live.key(), live.value()) == (
                proposal.occupation().inventory, proposal.occupation().index, proposal.occupation().birth,
            ),
            CandidateLoan::installed_occupation(proposal.occupation(), head, cas, entered, returned),
        ensures
            final(backing).1.1.1.1.0.value().moving == old(backing).1.1.1.1.0.value().moving,
            actor.instance_id() == old(backing).0.catalog(), actor.value().can_pay_debt(),
            actor.value().can_sponsor_record(),
            actor == proposal.actor(),
            BackingPred::moving_well(*final(backing), self.proposal_registry().unwrap().1), final(backing).0 == old(backing).0,
        opens_invariants [self.namespace()]
    {
        let tracked actor;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut book = state.1.0.1.tracked_take();
            self.match_live_occupation(&state.0, live);
            let before = book;
            let before_handoffs = state.1.1.0;
            let snapshot = state.0.value();
            ProposalCustody::observe(&book, &proposal);
            actor = ProposalCustody::install(&mut book, backing, proposal, identity, head, cas, entered, returned, state.0.value());
            preserve_coverage(before, book, before_handoffs, state.1.1.0, snapshot, proposal);
            state.1.0.1 = Some(book);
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
            let tracked mut book = state.1.0.1.tracked_take();
            let before = book;
            let before_handoffs = state.1.1.0;
            let snapshot = state.0.value();
            ProposalCustody::observe(&book, &proposal);
            let occupation = proposal.occupation();
            if state.0.value().occupations.get(occupation.index) == Some(occupation.birth) {
                state.1.1.0.tracked_insert(occupation.index, handoff.clone());
                assert(state.1.1.0.remove(occupation.index) =~= before_handoffs.remove(occupation.index));
            }
            actor = ProposalCustody::transfer_rejected(&mut book, backing, proposal, handoff, decrement, retainer);
            preserve_coverage(before, book, before_handoffs, state.1.1.0, snapshot, proposal);
            state.1.0.1 = Some(book);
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
            let tracked mut book = state.1.0.1.tracked_take();
            let before = book;
            let before_handoffs = state.1.1.0;
            let snapshot = state.0.value();
            ProposalCustody::observe(&book, &proposal);
            self.machine.earlier_sample(revision.key(), revision.value(), &state.0, revision);
            let occupation = proposal.occupation();
            assert(occupation.birth < revision.value().revision);
            assert(!revision.value().occupied.contains(occupation.index));
            assert(state.0.value().occupations.get(occupation.index) != Some(occupation.birth));
            actor = ProposalCustody::retire(&mut book, backing, proposal, ids, id, returned, revision, entered, finished);
            preserve_coverage(before, book, before_handoffs, state.1.1.0, snapshot, proposal);
            state.1.0.1 = Some(book);
        });
        actor
    }
}

} // verus!
