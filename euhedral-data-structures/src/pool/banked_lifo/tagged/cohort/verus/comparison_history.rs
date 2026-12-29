// verus: proven
//! History evidence for a successful cohort comparison.

use super::candidate_install::project_compared_root;
use super::departure::follows_root;
use super::{
    CohortHeld, Key, advance_cohort, chain_at_pair, cohort_encoding, cohort_valid,
    project_unreserved, recover_chain,
};
use crate::pool::banked_lifo::tagged::{Contents, TagPred, charged_cohort, cohort_changes};
use crate::pool::banked_lifo::trusted::active_chain::RootChain;
use crate::pool::banked_lifo::trusted::root_records::{
    CohortAction, CohortCas, CohortRecords, RootProposal, exact_debt, registered_epoch,
    registered_publication,
};
use crate::pool::banked_lifo::trusted::slot_actors::{records_order, registered_roster};
use crate::pool::banked_lifo::trusted::{CohortRoots, EpochRegistration};
use crate::pool::banked_lifo::word::UNINITIALIZED;
use crate::pool::trusted::history::{advance, last_of};
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, store_insert_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

/// A winning CAS read the latest cohort message. Decode its chain,
/// budget and record against one timestamp before transferring ownership.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn recover_previous(
    key: Key, before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, preceding: CohortHeld,
    previous: (u32, usize), expected: u64, new: u64, step: UpdateData, caller: ThreadView, result: ThreadView,
)
    requires
        cohort_valid(key, (before, preceding)), expected != UNINITIALIZED,
        cohort_encoding(key.2).valid(previous.0, previous.1),
        cohort_encoding(key.2).word(previous.0, previous.1) == expected,
        update_success(before, after, caller, result, expected, new, core::sync::atomic::Ordering::AcqRel, step),
    ensures
        step.load_timestamp == last_of(before, key.8), result == step.store_message_view,
        before.hist().is_max_timestamp(step.load_timestamp), after.hist().is_max_timestamp(step.load_timestamp + 1),
        before.loc() == after.loc(), after.hist().value(step.load_timestamp + 1) == new,
        crate::pool::trusted::history::contiguous(after.hist(), key.8, step.load_timestamp + 1),
        result.contains(step.load_message_view), result.contains(caller),
        result.contains(step.intermediate_thread_view),
        {
            let chain = preceding.0.0.value().unwrap();
            let records = preceding.1.value();
            let encoding = cohort_encoding(key.2);
            &&& records.matches(encoding, key.10.0, previous.1)
            &&& records.budget_matches_pair(encoding, previous, step.load_message_view)
            &&& chain_at_pair(key, chain, records, previous, step.load_message_view)
            &&& chain.unreserved() == previous.0
        },
{
    let last = last_of(before, key.8);
    advance(before, after, key.8, last, expected, new, step);
    let chain = preceding.0.0.value().unwrap();
    let records = preceding.1.value();
    let encoding = cohort_encoding(key.2);
    records.recover_match(encoding, key.10.0, expected, previous);
    records.recover_budget(encoding, expected, previous, step.load_message_view);
    recover_chain(key, chain, records, expected, previous, step.load_message_view);
    project_unreserved(key, chain, records, previous, step.load_message_view);
    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
    ThreadView::contains_strict_contains(result, step.intermediate_thread_view);
    ThreadView::contains_trans(result, step.intermediate_thread_view, caller);
    if result != step.store_message_view { ThreadView::contains_anti_sym(result, step.store_message_view); }
}

/// A pushed candidate must identify its actual predecessor at the
/// same physical comparison, including inline roots with no record.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn recover_predecessor(
    key: Key, prior: CohortRecords, previous: (u32, usize), next: (u32, usize), proposal: Option<RootProposal>,
    install: crate::pool::banked_lifo::trusted::debt_calls::DebtInstall,
)
    requires
        install.encoding == cohort_encoding(key.2),
        install.available == previous.0, install.previous == previous.1,
        install.previous_origin == if prior.root.is_some() {
            Some((prior.root.unwrap(), prior.publication().unwrap()))
        } else { None },
        install.encoding.wf(), install.encoding.valid(previous.0, previous.1),
        install.encoding.valid(next.0, next.1), previous.1 != install.encoding.empty_id(),
        prior.matches(install.encoding, key.10.0, previous.1),
        prior.seen(install.event.load_message_view),
        CohortRecords::proposed_root(install.encoding, previous, next, key.10.0, CohortAction::Push,
            proposal, install.entered, key.13),
        proposal.is_some(), install.finished.contains(install.entered),
        install.event.success_order == core::sync::atomic::Ordering::AcqRel,
        install.event.failure_order == Some(core::sync::atomic::Ordering::Acquire),
        install.event.weak == Some(false), install.before.loc() == install.after.loc(),
        install.before.hist().is_max_timestamp(install.event.load_timestamp),
        install.after.hist().is_max_timestamp(install.event.load_timestamp + 1),
        update_success(install.before, install.after, install.entered, install.finished,
            install.encoding.word(previous.0, previous.1), install.encoding.word(next.0, next.1),
            core::sync::atomic::Ordering::AcqRel, install.event),
    ensures install.witnessed(proposal.unwrap().0.value()),
{
    ThreadView::contains_trans(install.finished, install.entered, proposal.unwrap().0.value().view);
}

/// A push or admission pays for this change and at most one unit
/// of future work. A removal and a clear spend that earlier payment.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn charge_comparison(
    key: Key, action: CohortAction, before: Contents, after: Contents,
)
    requires
        TagPred::inv(key, before),
        after.0.1.1.0.1.value().is_some(),
        cohort_changes(key.8, after.0.1.0) <= cohort_changes(key.8, before.0.1.0) + 1,
        before.0.1.1.0.0.value().unwrap().applied(action, after.0.1.1.0.0.value().unwrap()),
        action == CohortAction::Clear ==> before.0.1.1.1.value().closure.is_some(),
        matches!(action, CohortAction::Remove | CohortAction::Clear | CohortAction::Push)
            ==> after.0.1.1.1.value().closure.is_none(),
        ({
            let prior = before.1.1.roster().unwrap().2.value().transfers;
            let next = after.1.1.roster().unwrap().2.value().transfers;
            if matches!(action, CohortAction::Remove | CohortAction::Clear) { prior == next }
            else { prior < next }
        }),
    ensures
        charged_cohort(key, after.0.1, after.1.1.roster().unwrap().2.value().transfers),
{
    reveal(RootChain::applied);
    let old_order = before.0.1.1.0.0.value().unwrap().order();
    let new_order = after.0.1.1.0.0.value().unwrap().order();
    match action {
        CohortAction::Push => assert(new_order.len() == old_order.len() + 1),
        CohortAction::Admit | CohortAction::Drain => assert(new_order == old_order),
        CohortAction::Remove => assert(new_order.len() + 1 == old_order.len()),
        CohortAction::Clear => assert(new_order.len() == 0),
    }
}

/// A cohort exchange retains the selector and replaces only the cohort state and roster.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn preserve_selector(
    key: Key, before: Contents, after: Contents,
)
    requires
        TagPred::inv(key, before),
        before.0.0 == after.0.0,
        before.1.1.roster().unwrap().2.value().transfers
            <= after.1.1.roster().unwrap().2.value().transfers,
        before.0.1.1.0.1 == after.0.1.1.0.1,
        before.0.1.1.1.value().inline_tip == after.0.1.1.1.value().inline_tip,
        cohort_valid(key, after.0.1), after.0.1.1.0.1.value().is_some(),
        charged_cohort(key, after.0.1, after.1.1.roster().unwrap().2.value().transfers),
        after.1.0.id() == key.16.2, after.1.1.instance_id() == key.16.2, after.1.1.roster().is_some(),
        after.1.1.closing_at(after.0.1.0, cohort_encoding(key.2), last_of(after.0.1.0, key.8)),
        after.1.1.covers(key.13, key.16.1, after.0.1.1.1.value().root, after.0.1.1.1.value().publication()),
        {
            let actors = after.1.1.roster().unwrap();
            &&& actors.0.id() == key.16.0 && actors.0.capacity() == key.2
            &&& registered_roster(actors.0, key.16.1, key.4, actors.1, actors.2)
            &&& records_order(actors, key.16.1, after.0.1.1.0.0.value().unwrap().available_order())
            &&& actors.1.dom().len() == after.0.1.1.0.0.value().unwrap().unreserved()
        },
    ensures TagPred::inv(key, after),
{
}

pub(in crate::pool::banked_lifo::tagged::cohort) proof fn publish_comparison(
    tracked roots: &CohortRoots::Instance, key: Key, before: AtomicPointsTo<u64>, after: &AtomicPointsTo<u64>,
    tracked held: &mut CohortHeld, preceding: CohortHeld, previous: (u32, usize), next: (u32, usize),
    expected: u64, new: u64, step: UpdateData,
) -> (tracked compared: CohortCas)
    requires
        cohort_valid(key, (before, preceding)), roots.id() == key.11,
        cohort_encoding(key.2).wf(), expected != UNINITIALIZED, new != UNINITIALIZED,
        cohort_encoding(key.2).valid(previous.0, previous.1), cohort_encoding(key.2).word(previous.0, previous.1) == expected,
        cohort_encoding(key.2).valid(next.0, next.1), cohort_encoding(key.2).word(next.0, next.1) == new,
        old(held).0.1 == preceding.0.1,
        old(held).0.0.instance_id() == key.12 && old(held).0.0.value().is_some(),
        old(held).0.0.value().unwrap().dormant.is_some() ==>
            old(held).0.0.value().unwrap().dormant.unwrap().covered(key.13),
        {
            let records = old(held).1.value();
            let encoding = cohort_encoding(key.2);
            let view = step.store_message_view;
            &&& old(held).1.instance_id() == preceding.1.instance_id()
            &&& chain_at_pair(key, old(held).0.0.value().unwrap(), records, next, view)
            &&& records.matches(encoding, key.10.0, next.1)
            &&& records.registered(key.10.1) && records.backing == key.13
            &&& records.debt_registry == key.14 && records.cohort_location == key.7
            &&& records.debts_on_head(encoding, key.10.1, key.13, key.15, key.9)
            &&& records.publication().is_some() ==> registered_epoch(records.publication().unwrap(), key.15, key.9)
            &&& records.snapshot(new, view).describes_debt(key.7)
            &&& records.messages == preceding.1.value().messages
            &&& follows_root(preceding.1.value().snapshot(expected, step.load_message_view), records.snapshot(new, view), key.9)
            &&& (old(held).1 == preceding.1 || records.seen(view))
            &&& records.budget_matches_pair(encoding, next, view)
        },
        before.hist().contains_timestamp(step.load_timestamp),
        before.hist().get(step.load_timestamp) == Some((expected, step.load_message_view)),
        store_insert_history(before, *after, new, step.load_timestamp + 1, step.store_message_view),
        step.store_message_view.contains_strict(step.load_message_view),
    ensures
        cohort_valid(key, (*after, *final(held))),
        last_of(*after, key.8) == step.load_timestamp + 1,
        cohort_changes(key.8, *after) <= cohort_changes(key.8, before) + 1,
        final(held).0 == old(held).0,
        final(held).1.instance_id() == roots.id(),
        final(held).1.value() == (CohortRecords { messages: final(held).1.value().messages, ..old(held).1.value() }),
        final(held).0.0.value().unwrap().unreserved() == next.0,
        compared.before == before && compared.after == *after && compared.event == step,
        compared.failed.is_none() && compared.roots.is_some(),
        before.hist().is_max_timestamp(step.load_timestamp),
        after.hist().is_max_timestamp(step.load_timestamp + 1),
        {
            let (prior, current) = compared.roots.unwrap();
            let encoding = cohort_encoding(key.2);
            &&& prior.instance_id() == roots.id() && prior.key() == step.load_timestamp
            &&& current.instance_id() == roots.id() && current.key() == step.load_timestamp + 1
            &&& prior.value() == preceding.1.value().snapshot(expected, step.load_message_view)
            &&& current.value() == old(held).1.value().snapshot(new, step.store_message_view)
            &&& prior.value().describes(encoding, key.10.0, previous)
            &&& current.value().describes(encoding, key.10.0, next)
            &&& prior.value().closure_describes(encoding, key.9, previous)
            &&& current.value().closure_describes(encoding, key.9, next)
            &&& prior.value().tip_describes(encoding, key.9.domain, previous)
            &&& current.value().tip_describes(encoding, key.9.domain, next)
            &&& prior.value().publication.is_some() ==> {
                let record = prior.value().publication.unwrap();
                registered_publication(record, key.10.1) && registered_epoch(record, key.15, key.9)
                    && EpochRegistration::described_by(record)
            }
            &&& current.value().publication.is_some() ==> {
                let record = current.value().publication.unwrap();
                registered_epoch(record, key.15, key.9) && EpochRegistration::described_by(record)
            }
            &&& prior.value().describes_debt(key.7) && current.value().describes_debt(key.7)
            &&& exact_debt(compared.prior_debt, prior.value(), key.14)
        },
{
    let encoding = cohort_encoding(key.2);
    let records = held.1.value();
    records.record_match(encoding, key.10.0, new, next);
    records.record_budget(encoding, new, next, step.store_message_view);
    project_unreserved(key, held.0.0.value().unwrap(), records, next, step.store_message_view);
    let tracked published = advance_cohort(roots, key, before, after, held, preceding, expected, new, step);
    project_compared_root(key, published.0.value(), previous);
    project_compared_root(key, published.1.value(), next);
    let tracked prior_debt = roots.read_debt(&held.1, &published.0);
    CohortCas {
        before, after: *after, event: step, roots: Some((published.0, published.1)), failed: None, prior_debt,
    }
}

} // verus!
