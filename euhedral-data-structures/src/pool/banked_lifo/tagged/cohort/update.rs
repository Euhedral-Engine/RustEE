// verus: proven
//! Physical cohort root replacement and ownership transfer.

#[cfg(verus_keep_ghost)]
use super::super::super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::super::super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::DebtInvariant;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::Inventory;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::active_chain::{
    RootChain, RootEdit, RootEffect, member_support, pristine, root_epoch,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, MemberId, MemberKey, MemberMode, RootHold,
    positive_units, released_for,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::chain::{ChainEdit, owns_write};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::cohort_actors::{
    CohortActorEdit, CohortActorEffect, move_cohort_actors,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::debt_calls::{DebtCommitted, DebtInstall};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::refs_model::{EscrowRight, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::root_records::{
    CohortAction, CohortCas, CohortMessage, CohortRecords, RootClosure, RootDependency,
    RootProposal, candidate_key, commit_predecessor, debt_on_head, exact_debt, matches_admission,
    registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{CohortRoots, EpochRegistration};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{RawActorRight, SlotActor, SlotActorCatalog};
#[cfg(verus_keep_ghost)]
use super::super::super::word::{END, UNINITIALIZED};
use super::super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::super::{Key, cohort_encoding};
#[cfg(verus_keep_ghost)]
use super::verus::departure::follows_root;
#[cfg(verus_keep_ghost)]
use super::verus::{advance_cohort, chain_at_pair, observed_message, recover_chain};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, last_of};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::verus::project_unreserved;

verus! {

broadcast use group_view_history;

/// Borrow the record dependency used by this comparison.
proof fn previous_reference<'a>(
    tracked dependency: &'a Option<RootDependency<'_>>,
    tracked member_counter: &'a Option<&ReferenceCount>,
    tracked edit: &'a RootEdit, tracked push_pin: &'a Option<(&ReferenceCount, ReferenceUnits)>,
    tracked backing: &'a BackingState, backing_id: InstanceId,
) -> (tracked borrowed: (&'a ReferenceCount, &'a ReferenceUnits, Ghost<u64>))
    requires
        BackingPred::well_formed(*backing, backing_id),
        dependency.is_some() || member_counter.is_some() || push_pin.is_some(),
        dependency.is_some() ==> dependency.unwrap().snapshot().is_some() && dependency.unwrap().for_backing(backing_id),
        member_counter.is_some() ==> {
            &&& edit.ticket.is_some()
            &&& edit.ticket.unwrap().1.instance_id() == backing_id
            &&& edit.ticket.unwrap().1.value().record().is_some()
        },
    ensures
        if dependency.is_some() {
            let supplied = dependency.unwrap();
            borrowed.0 == supplied.count && Some(*borrowed.1) == supplied.snapshot() && borrowed.2@ == supplied.amount
        } else if member_counter.is_some() {
            borrowed.0 == member_counter.unwrap()
                && Some(*borrowed.1) == edit.ticket.unwrap().1.value().record()
                && borrowed.2@ == 1
        } else {
            borrowed.0 == push_pin.unwrap().0 && *borrowed.1 == push_pin.unwrap().1 && borrowed.2@ == 1
        },
{
    if dependency.is_some() {
        let tracked supplied = dependency.tracked_borrow();
        let tracked units = supplied.borrow_units(backing, backing_id);
        (supplied.count, units, Ghost(supplied.amount))
    } else if member_counter.is_some() {
        let tracked ticket = edit.ticket.tracked_borrow();
        let tracked units = BackingPred::member_record(backing, &ticket.1);
        (*member_counter.tracked_borrow(), units, Ghost(1u64))
    } else {
        let tracked pinned = push_pin.tracked_borrow();
        (pinned.0, &pinned.1, Ghost(1u64))
    }
}

/// Identify the root's live publication with the caller's live reference.
proof fn validate_root_ref(
    tracked roots: &CohortRoots::Instance, tracked records: &CohortRoots::state,
    tracked backing: &BackingState, tracked count: &ReferenceCount, tracked pin: &ReferenceUnits,
    tracked credit: OpenInvariantCredit, available: u32, amount: u64,
    root_view: ThreadView, caller: ThreadView, acquired: ThreadView,
)
    requires
        records.instance_id() == roots.id(), records.value().root.is_some(), records.value().publication().is_some(),
        records.value().budget.is_some(),
        records.value().budget.unwrap().describes(
            records.value().publication().unwrap(), records.value().root.unwrap().1,
            records.value().backing, available, root_view),
        BackingPred::well_formed(*backing, records.value().backing),
        count.wf(), count.backing_id() == records.value().backing,
        records.value().publication().unwrap().binding.key == count.key(),
        pin.acquired(count, caller, amount), acquired.contains(root_view), acquired.contains(caller),
    ensures pin.birth == records.value().root.unwrap().1, Some(pin.publication.value()) == records.value().publication(),
    opens_invariants [count.namespace()]
{
    let row = records.value();
    let publication = row.publication().unwrap();
    let budget = row.budget.unwrap();
    let tracked budget = roots.live_budget(budget, records);
    let tracked (held, Ghost(weight)) = budget.live(backing, publication, row.root.unwrap().1, row.backing, available, root_view);
    count.agree_live(held, pin, credit, acquired, (root_view, caller), weight, amount);
}

/// Convert the pin to ordinary predecessor debt and return its idle raw right.
proof fn escrow_predecessor_pin(
    tracked count: &ReferenceCount, tracked units: ReferenceUnits, tracked right: EscrowRight,
    tracked catalog: &SlotActorCatalog, tracked credit: OpenInvariantCredit,
    entered: ThreadView, returned: ThreadView, tracked backing: &mut BackingState,
) -> (tracked settled: (ReferenceUnits, RawActorRight))
    requires
        count.wf(), units.acquired(count, entered, 1), returned.contains(entered),
        units.raw_actor().is_some(), carries_raw(units.token.multiset(), units.raw_actor()),
        right.instance_id() == count.id() && right.key() == units.birth,
        (catalog.id(), catalog.capacity()) == count.slot_catalog(),
        BackingPred::well_formed(*old(backing), count.backing_id()), old(backing).1.1.1.instance_id() == catalog.id(),
    ensures
        settled.0.acquired(count, returned, 1), settled.0.ordinary(),
        settled.0.birth == units.birth && settled.0.publication == units.publication,
        settled.1.instance_id() == catalog.id() && settled.1.key() == units.raw_actor().unwrap(),
        settled.1.value().is_none(),
        BackingPred::well_formed(*final(backing), count.backing_id()),
        final(backing).0 == old(backing).0 && final(backing).1.0 == old(backing).1.0,
        final(backing).1.1.0 == old(backing).1.1.0,
        final(backing).1.1.1.instance_id() == catalog.id(),
        final(backing).1.1.1.value() == old(backing).1.1.1.value().remove(units.raw_actor().unwrap()),
    opens_invariants [count.namespace()]
{
    units.forward(count, entered, returned, 1);
    count.escrow_current_unit(units, right, catalog, credit, returned, backing)
}

/// Match a withdrawn member reference to the structural hold of the same root.
proof fn validate_member_support(
    inline: EpochRegistration, row: CohortRecords, registry: InstanceId,
    available: u32, view: ThreadView, unit: Option<ReferenceUnits>, hold: Option<&RootHold>,
)
    requires
        inline.identity.birth.is_none(),
        unit.is_some() == row.publication().is_some(),
        if row.publication().is_some() {
            let publication = row.publication().unwrap();
            let unit = unit.unwrap();
            &&& EpochRegistration::described_by(publication)
            &&& unit.publication.value() == publication && unit.birth == row.root.unwrap().1
            &&& positive_units(unit, publication.binding.key, unit.birth) && unit.ordinary()
            &&& row.budget.is_some() && row.budget.unwrap().describes(publication, unit.birth, registry, available, view)
            &&& hold.is_some() == row.budget.unwrap().hold.is_some()
            &&& hold.is_some() ==> *hold.unwrap() == row.budget.unwrap().hold.unwrap()
        } else { hold.is_none() },
    ensures
        member_support(root_epoch(inline, row.publication()).identity, root_epoch(inline, row.publication()).pending,
            registry, unit, hold),
{
    if unit.is_some() && hold.is_some() {
        assert(hold.unwrap().element().birth == unit.unwrap().birth);
    }
}

proof fn apply_root_chain(
    key: Key, tracked roots: &CohortRoots::Instance, tracked ledger: &CohortRoots::state,
    tracked chain: RootChain, tracked edit: RootEdit, proposal: Option<RootProposal>,
    action: CohortAction, previous: (u32, usize), next: (u32, usize),
    before: ThreadView, caller: ThreadView, after: ThreadView,
    tracked backing: &mut BackingState, tracked member_unit: Option<ReferenceUnits>, tracked root_hold: Option<&RootHold>,
) -> (tracked updated: (RootChain, RootEffect))
    requires
        roots.id() == key.11, ledger.instance_id() == key.11,
        BackingPred::well_formed(*old(backing), key.13),
        edit.fresh.is_some() ==> edit.fresh.unwrap().covered(key.13),
        edit.ticket.is_some() ==> {
            let (pop, handle) = edit.ticket.unwrap();
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
        },
        action == CohortAction::Admit || action == CohortAction::Drain ==> {
            let epoch = root_epoch(key.9, ledger.value().publication());
            member_support(epoch.identity, epoch.pending, key.13, member_unit, root_hold)
        },
        key.9.domain == (key.5, key.2),
        forall|slot: nat| #[trigger] key.5.dom().contains(slot) ==> slot < key.2,
        cohort_encoding(key.2).wf(), cohort_encoding(key.2).valid(previous.0, previous.1),
        cohort_encoding(key.2).valid(next.0, next.1),
        proposal.is_some() == (cohort_encoding(key.2).record_id(next.1) && previous.1 != next.1),
        action.allows(cohort_encoding(key.2), previous, next),
        chain_at_pair(key, chain, ledger.value(), previous, before),
        ledger.value().matches(cohort_encoding(key.2), key.10.0, previous.1),
        after.contains(before), after.contains(caller),
        edit.offered(action, key.9, previous, cohort_encoding(key.2), key.11, key.10.0, proposal, caller),
        edit.observed.is_some() ==> {
            &&& edit.observed.unwrap().value().identity == ledger.value().root
            &&& edit.observed.unwrap().value().publication == ledger.value().publication()
        },
    ensures
        BackingPred::well_formed(*final(backing), key.13), old(backing).0 == final(backing).0,
        updated.0.active.is_some() ==> updated.0.active.unwrap().pending.covered(key.13),
        edit.observed.is_some() ==> edit.observed.unwrap().value().tip == chain.tip(),
        action == CohortAction::Push ==> updated.0.tip().1 == Some(edit.owner.unwrap().publication()),
        updated.1.pop.is_some() == (action == CohortAction::Admit),
        updated.1.drain.is_some() == (action == CohortAction::Drain),
        updated.1.owner.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() ==> released_for(updated.1.released.unwrap(), edit.ticket.unwrap().1),
        updated.1.pop.is_some() ==> {
            let (ticket, handle) = updated.1.pop.unwrap();
            let epoch = root_epoch(key.9, ledger.value().publication());
            &&& updated.0.active.unwrap().pending.owns_pop(ticket)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Pop(ticket.id()) })
            &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
            &&& ticket.epoch() == epoch.identity && ticket.instance() == epoch.pending && ticket.domain() == epoch.domain
            &&& updated.0.active.unwrap().pending.cut() == if previous.0 == 1 { Some(0u32) } else { None }
        },
        updated.1.drain.is_some() ==> {
            let (right, handle) = updated.1.drain.unwrap();
            let epoch = root_epoch(key.9, ledger.value().publication());
            &&& updated.0.active.unwrap().pending.owns_drain(right)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: right.epoch(), pending: right.instance(), member: MemberId::Drain })
            &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
            &&& right.epoch() == epoch.identity && right.instance() == epoch.pending && right.domain() == epoch.domain
            &&& right.cut() == previous.0
            &&& updated.0.active.unwrap().pending.cut() == Some(previous.0)
        },
        updated.1.owner.is_some() ==> {
            &&& owns_write(key.5, chain.tip().0 as nat, updated.1.owner.unwrap(), after)
            &&& chain.tip().1 == Some(updated.1.owner.unwrap().publication())
            &&& updated.1.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
            &&& updated.1.owner.unwrap().write.value().successor == updated.0.tip().0
        },
        if next.1 == cohort_encoding(key.2).empty_id() { updated.0.vacant() } else {
            let registration = if proposal.is_some() {
                EpochRegistration::from_record(proposal.unwrap().0.value())
            } else {
                root_epoch(key.9, ledger.value().publication())
            };
            &&& updated.0.ready(registration, next.0, after)
            &&& updated.0.active.is_some()
            &&& registration.domain == key.9.domain
            &&& !ledger.value().adoptions.dom().contains(registration)
        },
        action == CohortAction::Admit && next.0 == 0 ==> updated.0.active.unwrap().pending.cut() == Some(0u32),
        action == CohortAction::Drain ==> updated.0.active.unwrap().pending.cut() == Some(previous.0),
        if proposal.is_some() {
            let record = proposal.unwrap().0.value();
            updated.0.tip().0 == record.fields.slot.point.hist().value(record.fields.slot.last)
        } else if action != CohortAction::Clear { updated.0.tip() == chain.tip() }
        else { updated.0.tip() == (END, None) },
{
    let encoding = cohort_encoding(key.2);
    let current = ledger.value();
    let prior_epoch = root_epoch(key.9, current.publication());
    let new_record = proposal.unwrap().0.value();
    let new_epoch = if proposal.is_some() { EpochRegistration::from_record(new_record) } else { prior_epoch };
    let slot = if proposal.is_some() { new_record.fields.slot.point.hist().value(new_record.fields.slot.last) }
        else { chain.tip().0 };
    let empty = previous.1 == encoding.empty_id();
    assert(prior_epoch.domain == new_epoch.domain);
    if edit.observed.is_some() {
        let tracked receipt = edit.observed.tracked_borrow();
        roots.observed_tip(receipt.key(), receipt.value(), ledger, receipt);
        assert(receipt.value().inline == current.inline);
        assert(receipt.value().tip == current.current_tip());
    }
    if edit.adopted.is_some() {
        let tracked seen = edit.adopted.tracked_borrow();
        roots.observed_adoption(seen.key(), seen.value(), ledger, seen);
        assert(chain.detached.is_some());
    }
    if edit.fresh.is_some() && current.adoptions.dom().contains(new_epoch) {
        let binding = current.adoptions[new_epoch].1;
        let tracked recorded = roots.adopted_binding(new_epoch, binding, ledger);
        let tracked fresh = edit.fresh.tracked_borrow();
        fresh.agree_binding(&recorded.binding);
        assert(false);
    }
    if action == CohortAction::Push {
        assert(proposal.is_some());
        assert(edit.owner.is_some());
        assert(edit.owner.unwrap().write.value().successor == chain.tip().0);
        assert(ChainEdit::Push(edit.owner.unwrap()).valid(prior_epoch.domain.0, caller, chain.tip().0, slot, chain.tip().1));
        if empty {
            assert(edit.fresh.is_some());
            assert(new_epoch.registered(edit.fresh.unwrap()) && pristine(edit.fresh.unwrap()));
        } else {
            assert(new_epoch == prior_epoch);
        }
    }
    if action == CohortAction::Remove {
        assert(proposal.is_some() && !empty && previous.0 > 0);
        assert(prior_epoch == new_epoch);
        assert(ChainEdit::Pop(edit.link.unwrap(), edit.read_view).valid(
            prior_epoch.domain.0, caller, chain.tip().0, slot, chain.tip().1));
    }
    if empty {
        assert(previous.0 == 0);
        assert(chain.vacant());
    } else {
        assert(chain.ready(prior_epoch, previous.0, before));
    }
    if action == CohortAction::Clear {
        assert(edit.adopted.is_some());
        assert(!empty && previous.0 == 0 && chain.detached.is_some());
    }
    if action == CohortAction::Admit || action == CohortAction::Drain {
        assert(proposal.is_none());
        assert(!empty && previous.0 > 0 && new_epoch == prior_epoch);
    }
    let tracked (updated, effect) = chain.edit(edit, action, prior_epoch, new_epoch, slot, previous.0, empty, before, caller, after, backing, key.13, member_unit, root_hold);
    if action == CohortAction::Admit {
        assert(updated.ready(prior_epoch, (previous.0 - 1) as u32, after));
        let active = updated.active.unwrap();
        assert(prior_epoch.registered(active.pending));
        assert(active.pending.owns_pop(effect.pop.unwrap().0));
    }
    if action == CohortAction::Drain {
        assert(updated.ready(prior_epoch, 0, after));
        let active = updated.active.unwrap();
        assert(prior_epoch.registered(active.pending));
        assert(active.pending.owns_drain(effect.drain.unwrap().0));
    }
    (updated, effect)
}

} // verus!

verus! {

/// Decodes a published message at the pair used by the physical comparison.
proof fn project_compared_root(key: Key, message: CohortMessage, pair: (u32, usize))
    requires
        cohort_encoding(key.2).wf(),
        cohort_encoding(key.2).valid(pair.0, pair.1),
        message.word == cohort_encoding(key.2).word(pair.0, pair.1),
        message.decoded(cohort_encoding(key.2), key.10.0),
        message.decoded_closure(cohort_encoding(key.2), key.9),
        message.decoded_tip(cohort_encoding(key.2), key.9.domain),
    ensures
        message.describes(cohort_encoding(key.2), key.10.0, pair),
        message.closure_describes(cohort_encoding(key.2), key.9, pair),
        message.tip_describes(cohort_encoding(key.2), key.9.domain, pair),
{
    let encoding = cohort_encoding(key.2);
    message.decode(encoding, key.10.0, pair);
    message.decode_closure(encoding, key.9, pair);
    message.decode_tip(encoding, key.9.domain, pair);
}

/// Settles the bitmap loan inside the comparison that installs the candidate.
proof fn settle_candidate_actor<'a>(
    tracked loan: Option<(&Inventory, CandidateLoan, &ReferenceCount)>, tracked mut edit: CohortActorEdit<'a>,
    tracked roots: &CohortRoots::Instance, tracked records: &CohortRoots::state,
    tracked backing: &BackingState, tracked census_credit: OpenInvariantCredit,
    tracked count_credit: OpenInvariantCredit, head: &TaggedHead, cas: CohortCas,
    entered: ThreadView, returned: ThreadView, action: CohortAction, available: u32,
) -> (tracked settled: (CohortActorEdit<'a>, Option<SlotActor>))
    requires
        edit.actor.is_none(),
        loan.is_some() == matches!(action, CohortAction::Push | CohortAction::Remove),
        loan.is_some() ==> {
            let (inventory, candidate, count) = loan.unwrap();
            let record = records.value();
            let published = record.publication().unwrap();
            let committed = cas.event.store_message_view;
            &&& inventory.valid() && candidate.belongs_to(inventory.id(), inventory.proposal_registry())
            &&& count.wf() && count.namespace() != inventory.namespace()
            &&& count.key() == published.binding.key && count.backing_id() == record.backing
            &&& records.instance_id() == roots.id() && record.root.is_some()
            &&& record.publication().is_some() && record.budget.is_some()
            &&& record.budget.unwrap().describes(published, record.root.unwrap().1, record.backing, available, committed)
            &&& BackingPred::well_formed(*backing, record.backing) && returned.contains(committed)
            &&& published.binding.occupation == candidate.occupation()
            &&& CandidateLoan::installed_occupation(candidate.occupation(), head, cas, entered, returned)
        },
    ensures
        settled.0 == edit.with_actor(if action == CohortAction::Push { Some(loan.unwrap().1.actor()) } else { None }),
        settled.1 == if action == CohortAction::Remove { Some(loan.unwrap().1.actor()) } else { None },
        loan.is_some() ==> CandidateLoan::installation_witness(loan.unwrap().1.occupation(), head, cas, entered, returned),
    opens_invariants if loan.is_some() { iset![loan.unwrap().0.namespace(), loan.unwrap().2.namespace()] } else { iset![] }
{
    if loan.is_some() {
        let tracked (inventory, candidate, count) = loan.tracked_unwrap();
        let row = records.value();
        let published = row.publication().unwrap();
        let birth = row.root.unwrap().1;
        let committed = cas.event.store_message_view;
        let tracked budget = roots.live_budget(row.budget.unwrap(), records);
        let tracked (live, Ghost(amount)) = budget.live(backing, published, birth, row.backing, available, committed);
        live.forward_for(count.key(), committed, returned, amount);
        let tracked invariant = count.proof_invariant();
        let tracked actor;
        open_atomic_invariant_in_proof!(count_credit => invariant.inner() => state => {
            let tracked lease = count.live_record(&state, live, returned, amount);
            let tracked occupation = lease.borrow_census();
            actor = candidate.installed(inventory, census_credit, occupation, head, cas, entered, returned);
        });
        if action == CohortAction::Push {
            edit.actor = Some(actor);
        } else {
            return (edit, Some(actor));
        }
    }
    (edit, None)
}

} // verus!

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(30))]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(proposal): Tracked<Option<RootProposal>>,
            Tracked(dependency): Tracked<Option<RootDependency<'_>>>,
            Tracked(member_counter): Tracked<Option<&ReferenceCount>>,
            Ghost(previous): Ghost<(u32, usize)>, Ghost(next): Ghost<(u32, usize)>, Ghost(action): Ghost<CohortAction>,
            Tracked(edit): Tracked<RootEdit>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(debts): Tracked<&DebtInvariant>,
            Tracked(push_pin): Tracked<Option<(&ReferenceCount, ReferenceUnits)>>,
            Tracked(catalog): Tracked<Option<&SlotActorCatalog>>, Tracked(actor_edit): Tracked<CohortActorEdit<'_>>,
            Tracked(proposal_loan): Tracked<Option<(&Inventory, CandidateLoan, &ReferenceCount)>>
            -> evidence: Tracked<(CohortCas, Option<RootProposal>, Option<ReferenceUnits>, Option<RootEdit>,
                Option<RootEffect>, Option<ReferenceUnits>, Option<DebtCommitted>, Ghost<Option<RawActorRight>>, CohortActorEffect, Option<CandidateLoan>, Option<SlotActor>)>
        requires
            self.wf(), expected != UNINITIALIZED, new != UNINITIALIZED,
            backing.constant().1 == self.backing_id(), backing.namespace() != self.namespace(),
            debts.constant() == (self.record_registry(), self.debt_id()),
            debts.namespace() != self.namespace() && debts.namespace() != backing.namespace(),
            actor_edit.actor.is_none(),
            proposal_loan.is_some() == matches!(action, CohortAction::Push | CohortAction::Remove),
            proposal_loan.is_some() ==> {
                let (inventory, candidate, count) = proposal_loan.unwrap();
                &&& inventory.valid() && candidate.belongs_to(inventory.id(), inventory.proposal_registry())
                &&& proposal.is_some()
                &&& candidate.occupation() == proposal.unwrap().0.value().binding.occupation
                &&& count.wf() && count.key() == proposal.unwrap().0.value().binding.key
                &&& count.backing_id() == self.backing_id()
                &&& inventory.namespace() != self.namespace() && inventory.namespace() != backing.namespace()
                &&& count.namespace() != inventory.namespace() && count.namespace() != self.namespace()
                &&& count.namespace() != backing.namespace()
            },
            actor_edit.with_actor(if action == CohortAction::Push { Some(proposal_loan.unwrap().1.actor()) } else { None }).accepts(action, self.actor_registration().0, self.capacity(),
                if proposal.is_some() {
                    let slot = proposal.unwrap().0.value().fields.slot;
                    slot.point.hist().value(slot.last)
                } else { 0u32 },
                if push_pin.is_some() { push_pin.unwrap().1.raw_actor() } else { None }, self.namespace(), backing.namespace()),
            push_pin.is_some() ==> catalog.unwrap().id() == self.actor_registration().0
                && backing.constant().2 == catalog.unwrap().id(),
            edit.fresh.is_some() ==> edit.fresh.unwrap().covered(self.backing_id()),
            edit.ticket.is_some() ==> {
                let (pop, handle) = edit.ticket.unwrap();
                &&& handle.instance_id() == self.backing_id()
                &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
            },
            ({
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(previous.0, previous.1) && encoding.word(previous.0, previous.1) == expected
                &&& encoding.valid(next.0, next.1) && encoding.word(next.0, next.1) == new
                &&& CohortRecords::proposed_root(encoding, previous, next, self.record_registry(), action, proposal, old(vs)@, self.backing_id())
                &&& edit.offered(action, self.inline_registration(), previous, encoding, self.record_log_id(), self.record_registry(), proposal, old(vs)@)
                &&& proposal.is_some() ==> {
                    &&& registered_publication(proposal.unwrap().0.value(), self.registered_records())
                    &&& registered_epoch(proposal.unwrap().0.value(), self.registered_epochs(), self.inline_registration())
                }
                &&& (dependency.is_some() || member_counter.is_some()) ==
                    (action != CohortAction::Push && action.dependent(encoding, previous.1))
                &&& !(dependency.is_some() && member_counter.is_some())
                &&& member_counter.is_some() ==> {
                    let counter = member_counter.unwrap();
                    let member = edit.ticket.unwrap().1;
                    let snapshot = member.value().record();
                    &&& action == CohortAction::Remove && edit.ticket.is_some()
                    &&& counter.wf() && counter.backing_id() == self.backing_id()
                    &&& counter.namespace() != self.namespace() && counter.namespace() != backing.namespace()
                    &&& self.registered_records().get(previous.1 as nat) == Some(counter.key())
                    &&& snapshot.is_some() && snapshot.unwrap().acquired(counter, old(vs)@, 1)
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity ==
                        Some((snapshot.unwrap().publication.instance_id(), snapshot.unwrap().birth))
                    &&& edit.observed.unwrap().value().publication == Some(snapshot.unwrap().publication.value())
                }
                &&& push_pin.is_some() == (action == CohortAction::Push && encoding.record_id(previous.1))
                &&& catalog.is_some() == push_pin.is_some()
                &&& push_pin.is_some() ==> {
                    let (count, units) = push_pin.unwrap();
                    &&& count.wf() && count.backing_id() == self.backing_id()
                    &&& count.namespace() != self.namespace() && count.namespace() != backing.namespace()
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == count.key()
                    &&& count.key().index == previous.1 && count.key().registry == self.record_registry()
                    &&& units.acquired(count, old(vs)@, 1)
                    &&& units.raw_actor().is_some() && carries_raw(units.token.multiset(), units.raw_actor())
                    &&& count.slot_catalog() == (catalog.unwrap().id(), catalog.unwrap().capacity())
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((units.publication.instance_id(), units.birth))
                    &&& edit.observed.unwrap().value().publication == Some(units.publication.value())
                }
                &&& dependency.is_some() ==> {
                    let guarded = dependency.unwrap();
                    &&& guarded.acquired(self.record_registry(), previous.1, old(vs)@)
                    &&& guarded.count.namespace() != self.namespace() && guarded.count.namespace() != backing.namespace()
                    &&& guarded.count.backing_id() == self.backing_id() && guarded.for_backing(self.backing_id())
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == guarded.count.key()
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((guarded.snapshot().unwrap().publication.instance_id(), guarded.snapshot().unwrap().birth))
                    &&& edit.observed.unwrap().value().publication == Some(guarded.snapshot().unwrap().publication.value())
                }
            }),
        ensures
            final(vs)@.contains(old(vs)@),
            evidence@.9 == if result.is_err() && proposal_loan.is_some() { Some(proposal_loan.unwrap().1) } else { None },
            evidence@.10 == if result.is_ok() && action == CohortAction::Remove {
                Some(proposal_loan.unwrap().1.actor())
            } else { None },
            result.is_ok() && proposal_loan.is_some() ==> CandidateLoan::installation_witness(
                proposal_loan.unwrap().1.occupation(), self, evidence@.0, old(vs)@, final(vs)@),
            evidence@.0.before.loc() == self.cohort_loc(), evidence@.0.after.loc() == self.cohort_loc(),
            evidence@.0.event.success_order == Ordering::AcqRel,
            evidence@.0.event.failure_order == Some(Ordering::Acquire), evidence@.0.event.weak == Some(false),
            evidence@.0.before.get_timestamp(old(vs)@).is_some() ==>
                evidence@.0.before.get_timestamp(old(vs)@).unwrap() <= evidence@.0.event.load_timestamp,
            if result.is_ok() {
                &&& evidence@.1.is_none() && evidence@.3.is_none() && evidence@.4.is_some() && evidence@.5.is_none()
                &&& evidence@.8.for_transition(action, self.actor_registration().0, self.capacity(), evidence@.4.unwrap(), previous.0 as nat)
            } else {
                evidence@.1 == proposal && evidence@.2.is_none() && evidence@.3 == Some(edit) && evidence@.4.is_none()
                    && evidence@.5 == if push_pin.is_some() { Some(push_pin.unwrap().1) } else { None }
                    && evidence@.6.is_none() && evidence@.0.prior_debt.is_none()
                    && evidence@.8.actor == actor_edit.actor && evidence@.8.idle == actor_edit.idle
                    && evidence@.8.member.is_none() && evidence@.8.drain.is_none()
            },
            evidence@.7@.is_some() == (result.is_ok() && push_pin.is_some()),
            evidence@.7@.is_some() ==> {
                let permit = evidence@.7@.unwrap();
                permit.instance_id() == catalog.unwrap().id()
                    && permit.key() == push_pin.unwrap().1.raw_actor().unwrap()
                    && permit.value().is_none()
            },
            evidence@.0.roots.is_some() == result.is_ok(),
            evidence@.0.failed.is_some() == result.is_err(),
            evidence@.0.failed.is_some() ==> {
                let failed = evidence@.0.failed.unwrap();
                let event = evidence@.0.event;
                &&& failed.instance_id() == self.record_log_id()
                &&& failed.key() == event.load_timestamp
                &&& failed.value().view == event.load_message_view
                &&& failed.value().word == evidence@.0.before.hist().value(event.load_timestamp)
            },
            result.is_ok() ==> {
                let (prior, following) = evidence@.0.roots.unwrap();
                let roots = (prior.value().publication, following.value().publication);
                let timestamp = evidence@.0.event.load_timestamp;
                let record_log = self.record_log_id();
                let encoding = cohort_encoding(self.capacity());
                &&& prior.instance_id() == record_log && prior.key() == timestamp
                &&& following.instance_id() == record_log && following.key() == timestamp + 1
                &&& prior.value().view == evidence@.0.event.load_message_view
                &&& following.value().view == evidence@.0.event.store_message_view
                &&& prior.value().describes(encoding, self.record_registry(), previous)
                &&& prior.value().publication.is_some() ==> {
                    &&& registered_publication(prior.value().publication.unwrap(), self.registered_records())
                    &&& registered_epoch(prior.value().publication.unwrap(), self.registered_epochs(), self.inline_registration())
                    &&& EpochRegistration::described_by(prior.value().publication.unwrap())
                    &&& prior.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& following.value().publication.is_some() ==> {
                    &&& registered_publication(following.value().publication.unwrap(), self.registered_records())
                    &&& registered_epoch(following.value().publication.unwrap(), self.registered_epochs(), self.inline_registration())
                    &&& EpochRegistration::described_by(following.value().publication.unwrap())
                    &&& following.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& (dependency.is_some() || member_counter.is_some() || push_pin.is_some()) ==> {
                    let held = if dependency.is_some() {
                        dependency.unwrap().snapshot().unwrap()
                    } else if member_counter.is_some() {
                        edit.ticket.unwrap().1.value().record().unwrap()
                    } else {
                        push_pin.unwrap().1
                    };
                    &&& prior.value().identity == Some((held.publication.instance_id(), held.birth))
                    &&& prior.value().publication == Some(held.publication.value())
                }
                &&& following.value().describes(encoding, self.record_registry(), next)
                &&& prior.value().closure_describes(encoding, self.inline_registration(), previous)
                &&& following.value().closure_describes(encoding, self.inline_registration(), next)
                &&& following.value().closure.is_some() ==> {
                    following.value().closure.unwrap().cut == if action == CohortAction::Drain { previous.0 } else { 0 }
                }
                &&& prior.value().tip_describes(encoding, (self.directory(), self.capacity()), previous)
                &&& following.value().tip_describes(encoding, (self.directory(), self.capacity()), next)
                &&& edit.observed.is_some() ==> edit.observed.unwrap().value().tip == prior.value().tip
                &&& action == CohortAction::Push ==> following.value().tip.1 == Some(edit.owner.unwrap().publication())
                &&& (action == CohortAction::Admit || action == CohortAction::Drain) ==>
                    following.value().tip == prior.value().tip
                &&& action == CohortAction::Clear ==> following.value().tip == (END, None)
                &&& {
                    let effect = evidence@.4.unwrap();
                    let epoch = root_epoch(self.inline_registration(), prior.value().publication);
                    &&& effect.pop.is_some() == (action == CohortAction::Admit)
                    &&& effect.drain.is_some() == (action == CohortAction::Drain)
                    &&& effect.owner.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() ==> released_for(effect.released.unwrap(), edit.ticket.unwrap().1)
                    &&& effect.pop.is_some() ==> {
                        let (ticket, handle) = effect.pop.unwrap();
                        &&& ticket.epoch() == epoch.identity && ticket.domain() == epoch.domain && ticket.instance() == epoch.pending
                        &&& handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Pop(ticket.id()) })
                        &&& matches_admission(handle, prior.value(), final(vs)@, 1)
                    }
                    &&& effect.drain.is_some() ==> {
                        let (right, handle) = effect.drain.unwrap();
                        &&& right.epoch() == epoch.identity && right.domain() == epoch.domain && right.instance() == epoch.pending
                        &&& right.cut() == previous.0 && handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Drain })
                        &&& matches_admission(handle, prior.value(), final(vs)@, previous.0 as u64)
                    }
                    &&& effect.owner.is_some() ==> {
                        &&& owns_write(self.directory(), prior.value().tip.0 as nat, effect.owner.unwrap(), final(vs)@)
                        &&& prior.value().tip.1 == Some(effect.owner.unwrap().publication())
                        &&& effect.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
                        &&& effect.owner.unwrap().write.value().successor == following.value().tip.0
                        &&& effect.owner.unwrap().write.value().successor == edit.link.unwrap().receipt.element().1
                    }
                }
                &&& proposal.is_some() ==> {
                    &&& roots.1 == Some(proposal.unwrap().0.value())
                    &&& following.value().identity == Some(candidate_key(proposal.unwrap().0))
                }
                &&& proposal.is_none() && encoding.record_id(next.1) ==>
                    roots.1 == roots.0 && following.value().identity == prior.value().identity
                &&& !encoding.record_id(next.1) ==> roots.1.is_none()
                &&& prior.value().describes_debt(self.cohort_loc()) && following.value().describes_debt(self.cohort_loc())
                &&& exact_debt(evidence@.0.prior_debt, prior.value(), self.debt_id())
                &&& evidence@.0.prior_debt.is_some() ==> debt_on_head(evidence@.0.prior_debt.unwrap().value(),
                    encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                &&& evidence@.6.is_some() == (action == CohortAction::Push && previous.1 != encoding.empty_id())
                &&& evidence@.6.is_some() ==> {
                    let receipt = evidence@.6.unwrap();
                    &&& receipt.instance_id() == self.debt_id()
                    &&& Some(receipt.key()) == following.value().identity
                    &&& Some(receipt.value()) == following.value().debt
                    &&& receipt.value().install.before == evidence@.0.before
                    &&& receipt.value().install.after == evidence@.0.after
                    &&& receipt.value().install.event == evidence@.0.event
                    &&& debt_on_head(receipt.value(), encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                    &&& receipt.value().install.entered == old(vs)@
                    &&& receipt.value().install.finished == final(vs)@
                    &&& receipt.value().install.previous_origin == if prior.value().identity.is_some() {
                        Some((prior.value().identity.unwrap(), prior.value().publication.unwrap()))
                    } else { None }
                }
                &&& evidence@.2.is_some() == (action != CohortAction::Push && encoding.record_id(previous.1) && previous.1 != next.1)
                &&& evidence@.2.is_some() ==> {
                    let retired = evidence@.2.unwrap();
                    let start = roots.0.unwrap();
                    let amount = previous.0 as u64 + 1;
                    &&& roots.0.is_some()
                    &&& retired.publication.value() == start
                    &&& prior.value().identity == Some((retired.publication.instance_id(), retired.birth))
                    &&& retired.acquired_for(start.binding.key, final(vs)@, amount as u64) && retired.ordinary()
                }
            },
            match result {
                Ok(word) => {
                    &&& word == expected
                    &&& evidence@.0.before.hist().is_max_timestamp(evidence@.0.event.load_timestamp)
                    &&& evidence@.0.after.hist().is_max_timestamp(evidence@.0.event.load_timestamp + 1)
                    &&& update_success(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@,
                        expected, new, Ordering::AcqRel, evidence@.0.event)
                    &&& cohort_encoding(self.capacity()).valid_word(word)
                    &&& action == CohortAction::Clear ==> {
                        let (prior, following) = evidence@.0.roots.unwrap();
                        let departing = root_epoch(self.inline_registration(), prior.value().publication);
                        &&& edit.adopted.unwrap().key() == departing
                        &&& departing.cursor_visible(following.value().view)
                    }
                },
                Err(actual) => actual != expected && evidence@.0.before == evidence@.0.after
                    && (actual == UNINITIALIZED || cohort_encoding(self.capacity()).valid_word(actual))
                    && update_fail(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@, actual, Ordering::Acquire, evidence@.0.event),
            },
        opens_invariants iset![self.namespace(), backing.namespace(), debts.namespace(),
            if dependency.is_some() { dependency.unwrap().count.namespace() }
                else if member_counter.is_some() { member_counter.unwrap().namespace() }
                else if push_pin.is_some() { push_pin.unwrap().0.namespace() } else { self.namespace() }].union(actor_edit.namespaces())
                .union(if proposal_loan.is_some() { iset![proposal_loan.unwrap().0.namespace(), proposal_loan.unwrap().2.namespace()] } else { iset![] })
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn compare_cohort(
        &self,
        expected: u64,
        new: u64,
    ) -> Result<u64, u64> {
        proof_decl! { let tracked evidence; }
        let out = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let tracked debt_credit = create_open_invariant_credit();
            let tracked escrow_credit = create_open_invariant_credit();
            let tracked actor_credit = create_open_invariant_credit();
            let tracked proposal_credit = create_open_invariant_credit();
            let tracked candidate_count_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(backing.inner() => registered => {
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((tagged, (mut point, ((mut chain, started), mut records))), actors) = contents;
                let ghost before = point;
                let ghost caller = vs@;
                let (word, Ghost(step)) = self.cohort.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut point),
                );
                result = word;
                proof {
                    let observed = if word.is_ok() { expected } else { word.unwrap_err() };
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == observed);
                    if word.is_ok() {
                        let encoding = cohort_encoding(self.capacity());
                        let registry = self.record_registry();
                        let key = self.invariant@.constant();
                        let last = last_of(before, key.8);
                        advance(before, point, key.8, last, expected, new, step);
                        let ghost preceding = ((chain, started), records);
                        records.value().recover_match(encoding, registry, expected, previous);
                        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                        assert(step.store_message_view.contains(caller));
                        records.value().recover_budget(encoding, expected, previous, step.load_message_view);
                        if proposal.is_some() {
                            let (right, budget, _) = proposal.unwrap();
                            budget.forward(right.value(), right.key(), key.13, next.0, caller, step.store_message_view);
                        }
                        if dependency.is_some() || member_counter.is_some() || push_pin.is_some() {
                            let tracked (count, pin, Ghost(amount)) = previous_reference(
                                &dependency, &member_counter, &edit, &push_pin, &registered, self.backing_id(),
                            );
                            validate_root_ref(self.record_roots.borrow(), &records, &registered, count, pin,
                                credit, previous.0, amount, step.load_message_view, caller, vs@);
                        }
                        let ghost previous_chain = chain.value().unwrap();
                        recover_chain(key, previous_chain, records.value(), expected, previous, step.load_message_view);
                        project_unreserved(key, previous_chain, records.value(), previous, step.load_message_view);
                        let tracked current_chain = self.rooted_chain.borrow().take(previous_chain, &mut chain);
                        if action == CohortAction::Clear {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let tracked adopted = edit.adopted.tracked_borrow();
                            self.record_roots.borrow().observed_adoption(adopted.key(), adopted.value(), &records, adopted);
                            assert(records.value().adoptions.dom().contains(epoch));
                            let seen = root_epoch(key.9, edit.observed.unwrap().value().publication);
                            assert(seen == epoch);
                            epoch.forward_cursor(caller, step.store_message_view);

                        }
                        let retained = previous.1 == next.1;
                        let tracked member_unit = if retained {
                            self.record_roots.borrow().withdraw_members(&mut records, encoding, previous,
                                (previous.0 - next.0) as u32, step.load_message_view, step.store_message_view)
                        } else { None };
                        let tracked hold;
                        if retained && member_unit.is_some() {
                            let tracked current = self.record_roots.borrow().live_budget(records.value().budget.unwrap(), &records);
                            hold = if current.hold.is_some() { Some(current.hold.tracked_borrow()) } else { None };
                        } else {
                            hold = None;
                        }
                        if retained {
                            validate_member_support(key.9, records.value(), key.13, next.0,
                                step.store_message_view, member_unit, hold);
                        }
                        let tracked (updated, effect) = apply_root_chain(key, self.record_roots.borrow(), &records,
                            current_chain, edit, proposal, action, previous, next,
                            step.load_message_view, caller, step.store_message_view, &mut registered, member_unit, hold);
                        let ghost tip = updated.tip();
                        self.rooted_chain.borrow().put(updated, &mut chain, updated);
                        let tracked (mut retired, draft, escrow) = self.record_roots.borrow().edit_root(&mut records, encoding, registry,
                            previous, next, action, proposal, tip, step.load_message_view, step.store_message_view, &mut registered);
                        let tracked mut committed = None;
                        let tracked mut ready_actor = None;
                        if action == CohortAction::Push && previous.1 != encoding.empty_id() {
                            let tracked proposal = draft.tracked_unwrap();
                            let prior = preceding.1.value();
                            let ghost previous_origin = if prior.root.is_some() {
                                Some((prior.root.unwrap(), prior.publication().unwrap()))
                            } else { None };
                            let tracked pin;
                            if push_pin.is_some() {
                                let tracked (count, units) = push_pin.tracked_unwrap();
                                let tracked bundle = retired.tracked_borrow();
                                let amount = (previous.0 + 1) as u64;
                                bundle.forward_for(count.key(), step.store_message_view, vs@, amount);
                                let tracked right = escrow.tracked_unwrap();
                                let tracked catalog = catalog.tracked_unwrap();
                                let tracked settled = escrow_predecessor_pin(
                                    count, units, right, catalog, escrow_credit, caller, vs@, &mut registered,
                                );
                                ready_actor = Some(settled.1);
                                pin = Some(settled.0);
                            } else {
                                pin = None;
                            }
                            let install = DebtInstall {
                                encoding, available: previous.0, previous: previous.1, previous_origin,
                                before, after: point, event: step, entered: caller, finished: vs@,
                            };
                            let tracked receipt = commit_predecessor(debt_credit, debts, self.record_roots.borrow(),
                                &mut records, proposal, retired, pin, install);
                            retired = None;
                            if prior.publication().is_some() {
                                let publication = prior.publication().unwrap();
                                assert(registered_publication(publication, key.10.1));
                                assert(registered_epoch(publication, key.15, key.9));
                                assert(publication.backed_by(key.13));
                            }
                            records.value().preserve_debts_on_head(prior, receipt, encoding, key.10.1, key.13, key.15, key.9);
                            assert(records.value().snapshot(new, step.store_message_view).describes_debt(key.7));
                            committed = Some(receipt);
                        }
                        if next.0 == 0 && next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let cut = if action == CohortAction::Drain { previous.0 } else { 0 };
                            let view = step.store_message_view;
                            let closure = RootClosure { epoch, tip, cut, view };
                            self.record_roots.borrow().close(closure, &mut records);
                        }
                        records.value().record_match(encoding, registry, new, next);
                        records.value().record_budget(encoding, new, next, step.store_message_view);
                        let following = records.value();
                        assert(following.inline_tip == preceding.1.value().inline_tip);
                        assert(following.current_tip() == tip);
                        assert(following.snapshot(new, step.store_message_view).describes_debt(key.7));
                        if next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, following.publication());
                            assert(updated.ready(epoch, next.0, step.store_message_view));
                            assert(updated.active.is_some());
                            assert(!following.adoptions.dom().contains(epoch));
                        }
                        assert(chain_at_pair(key, updated, following, next, step.store_message_view));
                        project_unreserved(key, updated, following, next, step.store_message_view);
                        let ghost recovered_right = ready_actor;
                        if retired.is_some() {
                            let units = retired.unwrap();
                            let amount = previous.0 as u64 + 1;
                            assert(vs@.contains(step.store_message_view));
                            units.forward_for(units.publication.value().binding.key, step.store_message_view, vs@, amount as u64);
                        }
                        if effect.owner.is_some() {
                            let owner = effect.owner.unwrap();
                            owner.point.get_timestamp_monotonic(vs@, step.store_message_view);
                        }
                        let tracked mut held = ((chain, started), records);
                        assert(follows_root(preceding.1.value().snapshot(expected, step.load_message_view),
                            following.snapshot(new, step.store_message_view), key.9));
                        let tracked roots = advance_cohort(self.record_roots.borrow(), key,
                            before, &point, &mut held, preceding, expected, new, step);
                        project_compared_root(key, roots.0.value(), previous);
                        project_compared_root(key, roots.1.value(), next);
                        assert(roots.1.value().publication == held.1.value().publication());
                        let tracked prior_debt = self.record_roots.borrow().read_debt(&held.1, &roots.0);
                        let raw_actor = if push_pin.is_some() { push_pin.unwrap().1.raw_actor() } else { None };
                        let tracked comparison = CohortCas {
                            before, after: point, event: step, roots: Some((roots.0, roots.1)), failed: None, prior_debt,
                        };
                        if proposal_loan.is_some() && expected == new {
                            encoding.same_word(previous, next);
                            assert(false);
                        }
                        let tracked (actor_edit, installed) = settle_candidate_actor(
                            proposal_loan, actor_edit, self.record_roots.borrow(), &held.1, &registered,
                            proposal_credit, candidate_count_credit, self, comparison, caller, vs@, action, next.0,
                        );
                        let tracked (actors, actor_effect) = move_cohort_actors(
                            action, key.16, key.4, encoding, previous, next, tip.0, raw_actor,
                            self.namespace(), backing.namespace(), effect, actors, actor_edit, ready_actor, actor_credit,
                        );

                        assert(actors.1.value().unwrap().1.dom().len() == next.0);
                        evidence = (comparison, None, retired, None, Some(effect), None, committed, Ghost(recovered_right), actor_effect, None, installed);
                        contents = ((tagged, (point, held)), actors);
                    } else {
                        assert(observed_message(records.value(), before, step.load_timestamp));
                        let tracked failure = self.record_roots.borrow().read_message(step.load_timestamp, &records);
                        let tracked untouched = CohortActorEffect::unchanged(actor_edit);
                        let tracked retained_loan = if proposal_loan.is_some() { Some(proposal_loan.tracked_unwrap().1) } else { None };
                        evidence = (CohortCas { before, after: point, event: step, roots: None, failed: Some(failure), prior_debt: None }, proposal, None, Some(edit), None, if push_pin.is_some() { Some(push_pin.tracked_unwrap().1) } else { None }, None, Ghost(None), untouched, retained_loan, None);
                        contents = ((tagged, (point, ((chain, started), records))), actors);
                    }
                }
            });
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        out
    }
}
