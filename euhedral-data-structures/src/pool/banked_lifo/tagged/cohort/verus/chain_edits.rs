// verus: proven
//! Chain ownership after one successful cohort comparison.

use super::reference_support::validate_member_support;
use super::{Key, chain_at_pair, cohort_encoding};
use crate::pool::banked_lifo::trusted::active_chain::{
    RootChain, RootEdit, RootEffect, member_support, pristine, root_epoch,
};
use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, MemberId, MemberKey, MemberMode, RootHold, released_for,
};
use crate::pool::banked_lifo::trusted::chain::{ChainEdit, owns_write};
use crate::pool::banked_lifo::trusted::refs_model::ReferenceUnits;
use crate::pool::banked_lifo::trusted::root_records::{
    CohortAction, CohortRecords, RootProposal, matches_admission,
};
use crate::pool::banked_lifo::trusted::{CohortRoots, EpochRegistration};
use crate::pool::banked_lifo::word::END;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo::tagged::cohort) proof fn apply_comparison_chain(
    key: Key, tracked roots: &CohortRoots::Instance, tracked ledger: &mut CohortRoots::state,
    tracked chain: RootChain, tracked edit: RootEdit, proposal: Option<RootProposal>,
    action: CohortAction, previous: (u32, usize), next: (u32, usize),
    before: ThreadView, caller: ThreadView, after: ThreadView,
    tracked backing: &mut BackingState,
) -> (tracked updated: (RootChain, RootEffect))
    requires
        roots.id() == key.11, old(ledger).instance_id() == key.11,
        old(ledger).value().backing == key.13,
        BackingPred::well_formed(*old(backing), key.13),
        edit.fresh.is_some() ==> edit.fresh.unwrap().covered(key.13),
        edit.ticket.is_some() ==> {
            let (pop, handle) = edit.ticket.unwrap();
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
        },
        old(ledger).value().budget_matches_pair(cohort_encoding(key.2), previous, before),
        key.9.identity.birth.is_none(),
        old(ledger).value().publication().is_some() ==> EpochRegistration::described_by(old(ledger).value().publication().unwrap()),
        key.9.domain == (key.5, key.2),
        forall|slot: nat| #[trigger] key.5.dom().contains(slot) ==> slot < key.2,
        cohort_encoding(key.2).wf(), cohort_encoding(key.2).valid(previous.0, previous.1),
        cohort_encoding(key.2).valid(next.0, next.1),
        proposal.is_some() ==> {
            let slot = proposal.unwrap().0.value().fields.slot;
            slot.point.hist().contains_timestamp(slot.last)
        },
        proposal.is_some() == (cohort_encoding(key.2).record_id(next.1) && previous.1 != next.1),
        action.allows(cohort_encoding(key.2), previous, next),
        chain_at_pair(key, chain, old(ledger).value(), previous, before),
        old(ledger).value().matches(cohort_encoding(key.2), key.10.0, previous.1),
        after.contains(before), after.contains(caller),
        edit.offered(action, key.9, previous, cohort_encoding(key.2), key.11, key.10.0, proposal, caller),
        action == CohortAction::Push ==> {
            let slot = proposal.unwrap().0.value().fields.slot;
            edit.owner.unwrap().attached_to(key.16.3, slot.point.hist().value(slot.last) as nat, key.16.1, caller)
        },
        edit.observed.is_some() ==> {
            &&& edit.observed.unwrap().value().identity == old(ledger).value().root
            &&& edit.observed.unwrap().value().publication == old(ledger).value().publication()
        },
    ensures
        final(ledger).instance_id() == roots.id(),
        final(ledger).value() == (CohortRecords { budget: final(ledger).value().budget, ..old(ledger).value() }),
        if previous.1 == next.1 {
            final(ledger).value().budget_matches_pair(cohort_encoding(key.2), next, after)
        } else { *final(ledger) == *old(ledger) },
        chain.applied(action, updated.0),
        chain.available_order().len() == previous.0,
        updated.0.available_order().len() == next.0,
        chain.transferred(action, updated.0, edit.owner, updated.1.owner),
        BackingPred::mid_formed(*final(backing), key.13), old(backing).0 == final(backing).0,
        action == CohortAction::Admit ==> final(backing).1.0.value().entering == Some(updated.1.pop.unwrap().1.key()),
        action == CohortAction::Drain ==> final(backing).1.0.value().entering == Some(updated.1.drain.unwrap().1.key()),
        action != CohortAction::Admit && action != CohortAction::Drain ==> final(backing).1.0.value().entering.is_none(),
        updated.0.active.is_some() ==> updated.0.active.unwrap().pending.covered(key.13),
        updated.0.active.is_some() ==> updated.0.active.unwrap().chain.attached(key.16.3, key.16.1, after),
        edit.observed.is_some() ==> edit.observed.unwrap().value().tip == chain.tip(),
        action == CohortAction::Push ==> updated.0.tip().1 == Some(edit.owner.unwrap().publication()),
        updated.1.pop.is_some() == (action == CohortAction::Admit),
        updated.1.drain.is_some() == (action == CohortAction::Drain),
        action == CohortAction::Drain ==> updated.1.drain.unwrap().0.order() == chain.available_order(),
        updated.1.owner.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() ==> released_for(updated.1.released.unwrap(), edit.ticket.unwrap().1),
        updated.1.pop.is_some() ==> {
            let (ticket, handle) = updated.1.pop.unwrap();
            let epoch = root_epoch(key.9, old(ledger).value().publication());
            &&& updated.0.active.unwrap().pending.owns_pop(ticket)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Pop(ticket.id()) })
            &&& matches_admission(handle,
                old(ledger).value().snapshot(cohort_encoding(key.2).word(previous.0, previous.1), before), after, 1)
            &&& ticket.epoch() == epoch.identity && ticket.instance() == epoch.pending && ticket.domain() == epoch.domain
            &&& updated.0.active.unwrap().pending.cut() == if previous.0 == 1 { Some(0u32) } else { None }
        },
        updated.1.drain.is_some() ==> {
            let (right, handle) = updated.1.drain.unwrap();
            let epoch = root_epoch(key.9, old(ledger).value().publication());
            &&& updated.0.active.unwrap().pending.owns_drain(right)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: right.epoch(), pending: right.instance(), member: MemberId::Drain })
            &&& matches_admission(handle,
                old(ledger).value().snapshot(cohort_encoding(key.2).word(previous.0, previous.1), before), after, previous.0 as u64)
            &&& right.epoch() == epoch.identity && right.instance() == epoch.pending && right.domain() == epoch.domain
            &&& right.cut() == previous.0
            &&& updated.0.active.unwrap().pending.cut() == Some(previous.0)
        },
        updated.1.owner.is_some() ==> {
            &&& owns_write(key.5, chain.tip().0 as nat, updated.1.owner.unwrap(), after)
            &&& updated.1.owner.unwrap().attached_to(key.16.3, chain.tip().0 as nat, key.16.1, after)
            &&& chain.tip().1 == Some(updated.1.owner.unwrap().publication())
            &&& updated.1.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
            &&& updated.1.owner.unwrap().write.value().successor == updated.0.tip().0
        },
        if next.1 == cohort_encoding(key.2).empty_id() { updated.0.vacant() } else {
            let registration = if proposal.is_some() {
                EpochRegistration::from_record(proposal.unwrap().0.value())
            } else {
                root_epoch(key.9, old(ledger).value().publication())
            };
            &&& updated.0.ready(registration, next.0, after)
            &&& updated.0.active.is_some()
            &&& registration.domain == key.9.domain
            &&& !old(ledger).value().adoptions.dom().contains(registration)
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
    let retained = previous.1 == next.1;
    let tracked member = if retained {
        roots.withdraw_members(ledger, encoding, previous, (previous.0 - next.0) as u32, before, after)
    } else { None };
    let tracked hold = if retained && member.is_some() {
        let tracked current = roots.live_budget(ledger.value().budget.unwrap(), ledger);
        if current.hold.is_some() { Some(current.hold.tracked_borrow()) } else { None }
    } else { None };
    if retained {
        validate_member_support(key.9, ledger.value(), key.13, next.0, after, member, hold);
    }
    apply_root_chain(key, roots, ledger, chain, edit, proposal, action, previous, next,
        before, caller, after, backing, member, hold)
}

pub(in crate::pool::banked_lifo::tagged::cohort) proof fn apply_root_chain(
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
        action == CohortAction::Push ==> {
            let slot = proposal.unwrap().0.value().fields.slot;
            edit.owner.unwrap().attached_to(key.16.3, slot.point.hist().value(slot.last) as nat, key.16.1, caller)
        },
        edit.observed.is_some() ==> {
            &&& edit.observed.unwrap().value().identity == ledger.value().root
            &&& edit.observed.unwrap().value().publication == ledger.value().publication()
        },
    ensures
        chain.applied(action, updated.0),
        chain.available_order().len() == previous.0,
        updated.0.available_order().len() == next.0,
        chain.transferred(action, updated.0, edit.owner, updated.1.owner),
        BackingPred::mid_formed(*final(backing), key.13), old(backing).0 == final(backing).0,
        action == CohortAction::Admit ==> final(backing).1.0.value().entering == Some(updated.1.pop.unwrap().1.key()),
        action == CohortAction::Drain ==> final(backing).1.0.value().entering == Some(updated.1.drain.unwrap().1.key()),
        action != CohortAction::Admit && action != CohortAction::Drain ==> final(backing).1.0.value().entering.is_none(),
        updated.0.active.is_some() ==> updated.0.active.unwrap().pending.covered(key.13),
        updated.0.active.is_some() ==> updated.0.active.unwrap().chain.attached(key.16.3, key.16.1, after),
        edit.observed.is_some() ==> edit.observed.unwrap().value().tip == chain.tip(),
        action == CohortAction::Push ==> updated.0.tip().1 == Some(edit.owner.unwrap().publication()),
        updated.1.pop.is_some() == (action == CohortAction::Admit),
        updated.1.drain.is_some() == (action == CohortAction::Drain),
        action == CohortAction::Drain ==> updated.1.drain.unwrap().0.order() == chain.available_order(),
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
            &&& updated.1.owner.unwrap().attached_to(key.16.3, chain.tip().0 as nat, key.16.1, after)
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
    let tracked (updated, effect) = chain.edit(edit, action, prior_epoch, new_epoch, slot, previous.0, empty, before, caller, after, backing, key.13, member_unit, root_hold, key.16.3, key.16.1);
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
