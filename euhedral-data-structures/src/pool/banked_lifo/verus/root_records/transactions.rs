// verus: proven
//! Reference and debt transfers at a cohort root change.

use super::{
    CohortAction, CohortRecords, CohortTip, RootProposal, candidate_key, cohort_roots, exact_debt,
};
use crate::pool::banked_lifo::encoding::{Encoding, FIRST_EPOCH};
use crate::pool::banked_lifo::trusted::UniqueKeyValueToken;
use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, DebtLink, positive_units,
};
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtInstall, DebtInvariant,
};
use crate::pool::banked_lifo::trusted::refs_model::{
    DebtDraft, EscrowRight, ReferenceUnits, RootPublication,
};
use crate::pool::banked_lifo::word::END;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::pool::banked_lifo) proof fn commit_predecessor(
    tracked credit: OpenInvariantCredit, tracked debts: &DebtInvariant,
    tracked roots: &cohort_roots::Instance, tracked records: &mut cohort_roots::state,
    tracked draft: DebtDraft, tracked budget: Option<ReferenceUnits>,
    tracked pin: Option<ReferenceUnits>, install: DebtInstall,
) -> (tracked issued: (DebtCommitted, DebtLink))
    requires
        old(records).instance_id() == roots.id(),
        (debts.constant().0, debts.constant().1) == (draft.value().binding.key.registry, old(records).value().debt_registry),
        old(records).value().root == Some((draft.instance_id(), draft.key())),
        old(records).value().publication() == Some(draft.value()),
        old(records).value().used.dom().contains((draft.instance_id(), draft.key())),
        install.before.loc() == old(records).value().cohort_location,
        install.after.loc() == old(records).value().cohort_location,
        install.witnessed(draft.value()),
        !old(records).value().debts.dom().contains((draft.instance_id(), draft.key())),
        forall|at: nat| #[trigger] old(records).value().messages.dom().contains(at) ==>
            old(records).value().messages[at].identity != Some((draft.instance_id(), draft.key())),
        draft.paired(), draft.value().binding.key.refs.1 == draft.instance_id(),
        pin.is_some() == budget.is_some() && pin.is_some() == (install.previous != FIRST_EPOCH),
        pin.is_some() ==> {
            let origin = budget.unwrap();
            let one = pin.unwrap();
            let key = origin.publication.value().binding.key;
            &&& origin.acquired_for(key, install.finished, (install.available + 1) as u64) && origin.ordinary()
            &&& one.acquired_for(key, install.finished, 1) && one.ordinary()
            &&& origin.birth == one.birth
            &&& key.registry == draft.value().binding.key.registry && key.index == install.previous
            &&& install.previous_origin == Some(((origin.publication.instance_id(), origin.birth), origin.publication.value()))
        },
    ensures
        final(records).instance_id() == roots.id(),
        issued.1.instance_id() == debts.constant().2, issued.1.value() == debts.constant().1,
        issued.0.key() == (draft.instance_id(), draft.key()), issued.0.instance_id() == debts.constant().1,
        issued.0.value().installed(), issued.0.value().candidate == draft.value(), issued.0.value().install == install,
        issued.0.value().view == install.finished,
        final(records).value() == (CohortRecords {
            debts: old(records).value().debts.insert(issued.0.key(), issued.0), ..old(records).value()
        }),
    opens_invariants [debts.namespace()]
{
    let tracked mut budget = budget;
    if pin.is_some() {
        let tracked one = pin.tracked_unwrap();
        let tracked mut prior = budget.tracked_take();
        prior.join_for(one, prior.publication.value().binding.key, install.finished, (install.available + 1) as u64, 1);
        budget = Some(prior);
    }
    let tracked receipt;
    let tracked link;
    open_atomic_invariant_in_proof!(credit => debts.inner() => stored => {
        link = stored.1.1.clone();
        receipt = DebtCustody::deposit(&mut stored, draft, budget, install);
    });
    let tracked saved = receipt.clone();
    roots.remember_debt(receipt, records, receipt);
    (saved, link)
}

impl cohort_roots::Instance {
    pub(in crate::pool::banked_lifo) proof fn withdraw_members(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding, pair: (u32, usize),
        amount: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked unit: Option<ReferenceUnits>)
        requires
            old(state).instance_id() == self.id(), old(state).value().budget_matches_pair(encoding, pair, before),
            0 < amount <= pair.0, after.contains(before),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value() == (CohortRecords { budget: final(state).value().budget, ..old(state).value() }),
            final(state).value().budget_matches_pair(encoding, ((pair.0 - amount) as u32, pair.1), after),
            unit.is_some() == encoding.record_id(pair.1),
            unit.is_some() ==> {
                let held = unit.unwrap();
                let publication = old(state).value().publication().unwrap();
                &&& held.acquired_for(publication.binding.key, after, amount as u64) && held.ordinary()
                &&& held.birth == old(state).value().root.unwrap().1 && held.publication.value() == publication
                &&& positive_units(held, publication.binding.key, held.birth)
                &&& final(state).value().budget.unwrap().hold == old(state).value().budget.unwrap().hold
            },
    {
        let before_state = state.value();
        if before_state.budget.is_some() {
            let publication = before_state.publication().unwrap();
            let birth = before_state.root.unwrap().1;
            let registry = before_state.backing;
            let tracked mut budget = self.take_budget(before_state.budget.unwrap(), state);
            budget.forward(publication, birth, registry, pair.0, before, after);
            let tracked result = budget.withdraw(publication, birth, registry, pair.0, amount, after);
            assert(result.token.multiset().count(result.token.multiset().choose()) > 0);
            self.put_budget(budget, state, budget);
            Some(result)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn read_debt(
        tracked &self, tracked state: &cohort_roots::state, tracked message: &cohort_roots::messages,
    ) -> (tracked debt: Option<DebtCommitted>)
        requires state.instance_id() == self.id(), message.instance_id() == self.id(),
        ensures exact_debt(debt, message.value(), state.value().debt_registry),
            debt.is_some() ==> {
                &&& state.value().debts.dom().contains(debt.unwrap().key())
                &&& state.value().debts[debt.unwrap().key()].value() == debt.unwrap().value()
            },
    {
        if message.value().debt.is_some() {
            let tracked stored = self.observed_debt(message.key(), message.value(), state, message);
            let tracked receipt = stored.clone();
            assert(receipt == *stored);
            assert(Some(receipt.key()) == message.value().identity);
            assert(Some(receipt.value()) == message.value().debt);
            assert(receipt.instance_id() == state.value().debt_registry);
            Some(receipt)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn edit_root(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: (u32, usize), next: (u32, usize), action: CohortAction,
        tracked proposal: Option<RootProposal>, tip: CohortTip, before: ThreadView, after: ThreadView,
        tracked backing: &mut BackingState,
    ) -> (tracked changed: (Option<ReferenceUnits>, Option<DebtDraft>, Option<EscrowRight>))
        requires
            old(state).instance_id() == self.id(),
            encoding.wf(), encoding.valid(previous.0, previous.1), encoding.valid(next.0, next.1),
            old(state).value().matches(encoding, registry, previous.1),
            if previous.1 == next.1 { old(state).value().budget_matches_pair(encoding, next, after) }
            else { old(state).value().budget_matches_pair(encoding, previous, before) },
            BackingPred::mid_formed(*old(backing), old(state).value().backing),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::proposed_root(encoding, previous, next, registry, action, proposal, after, old(state).value().backing),
            proposal.is_some() ==> old(state).value().closure.is_none(),
            next.1 == encoding.empty_id() && old(state).value().closure.is_some() ==>
                old(state).value().adoptions.dom().contains(old(state).value().closure.unwrap().epoch),
        ensures
            final(state).instance_id() == self.id(), final(state).value().backing == old(state).value().backing,
            BackingPred::mid_formed(*final(backing), final(state).value().backing), final(backing).0 == old(backing).0,
            final(backing).1.0.value().entering == old(backing).1.0.value().entering,
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().inline_tip == old(state).value().inline_tip,
            final(state).value().adoptions == old(state).value().adoptions,
            final(state).value().debt_registry == old(state).value().debt_registry,
            final(state).value().cohort_location == old(state).value().cohort_location,
            final(state).value().debts == old(state).value().debts,
            proposal.is_some() ==> {
                let key = candidate_key(proposal.unwrap().0);
                &&& !final(state).value().debts.dom().contains(key)
                &&& forall|at: nat| #[trigger] final(state).value().messages.dom().contains(at) ==>
                    final(state).value().messages[at].identity != Some(key)
            },
            final(state).value().closure == if next.1 == encoding.empty_id() { None } else { old(state).value().closure },
            final(state).value().current_tip() == if proposal.is_some() { tip }
                else if next.1 == encoding.empty_id() { (END, None) } else { old(state).value().current_tip() },
            final(state).value().budget_matches_pair(encoding, next, after),
            final(state).value().seen(after),
            proposal.is_some() ==> {
                &&& final(state).value().publication() == Some(proposal.unwrap().0.value())
                &&& final(state).value().root == Some(candidate_key(proposal.unwrap().0))
            },
            proposal.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
            changed.1.is_some() == proposal.is_some(),
            changed.1.is_some() ==> changed.1.unwrap() == proposal.unwrap().2,
            changed.0.is_some() == (encoding.record_id(previous.1) && previous.1 != next.1),
            changed.2.is_some() == changed.0.is_some(),
            changed.0.is_some() ==> {
                let units = changed.0.unwrap();
                let previous_publication = old(state).value().publication().unwrap();
                let amount = previous.0 as u64 + 1;
                &&& units.ordinary()
                &&& changed.2.unwrap().instance_id() == units.publication.instance_id()
                &&& changed.2.unwrap().key() == units.birth
                &&& units.publication.value() == previous_publication
                &&& old(state).value().root == Some((units.publication.instance_id(), units.birth))
                &&& units.acquired_for(previous_publication.binding.key, after, amount as u64)
            },
    {
        let prior = state.value();
        let tracked (retired, escrow);
        if previous.1 != next.1 && prior.budget.is_some() {
            let value = prior.publication().unwrap();
            let birth = prior.root.unwrap().1;
            let tracked budget = self.take_budget(prior.budget.unwrap(), state);
            budget.forward(value, birth, prior.backing, previous.0, before, after);
            let tracked (refs, permit) = budget.retire(backing, value, birth, prior.backing, previous.0, after);
            retired = Some(refs);
            escrow = Some(permit);
        } else {
            retired = None;
            escrow = None;
        }
        let tracked right;
        let tracked budget;
        let tracked debt;
        if proposal.is_some() {
            let tracked (candidate, units, draft) = proposal.tracked_unwrap();
            right = Some(candidate);
            budget = Some(units);
            debt = Some(draft);
        } else {
            right = None;
            budget = None;
            debt = None;
        }
        if next.1 == FIRST_EPOCH {
            assert(previous.1 == FIRST_EPOCH);
        }
        self.change(state, encoding, registry, previous.1, next, right, tip, before, after);
        if budget.is_some() {
            let tracked units = budget.tracked_unwrap();
            self.put_budget(units, state, units);
        }
        (retired, debt, escrow)
    }


    proof fn change(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: usize, next: (u32, usize), tracked proposed: Option<RootPublication>,
        tip: CohortTip, before: ThreadView, after: ThreadView,
    )
        requires
            old(state).instance_id() == self.id(),
            encoding.wf(), encoding.valid(next.0, next.1),
            next.1 == FIRST_EPOCH ==> previous == FIRST_EPOCH,
            old(state).value().matches(encoding, registry, previous),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::new_record(encoding, previous, next, registry, proposed, after),
            proposed.is_some() ==> old(state).value().closure.is_none(),
            next.1 == encoding.empty_id() && old(state).value().closure.is_some() ==>
                old(state).value().adoptions.dom().contains(old(state).value().closure.unwrap().epoch),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value().backing == old(state).value().backing,
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().inline_tip == old(state).value().inline_tip,
            final(state).value().adoptions == old(state).value().adoptions,
            final(state).value().debt_registry == old(state).value().debt_registry,
            final(state).value().cohort_location == old(state).value().cohort_location,
            final(state).value().debts == old(state).value().debts,
            proposed.is_some() ==> {
                let key = candidate_key(proposed.unwrap());
                &&& !final(state).value().debts.dom().contains(key)
                &&& forall|at: nat| #[trigger] final(state).value().messages.dom().contains(at) ==>
                    final(state).value().messages[at].identity != Some(key)
            },
            final(state).value().closure == if next.1 == encoding.empty_id() { None } else { old(state).value().closure },
            final(state).value().current_tip() == if proposed.is_some() { tip }
                else if next.1 == encoding.empty_id() { (END, None) } else { old(state).value().current_tip() },
            final(state).value().budget == old(state).value().budget,
            final(state).value().seen(after),
            proposed.is_some() ==> {
                &&& final(state).value().publication() == Some(proposed.unwrap().value())
                &&& final(state).value().root == Some(candidate_key(proposed.unwrap()))
            },
            proposed.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
    {
        if proposed.is_some() {
            let tracked mut publication = proposed.tracked_unwrap();
            let key = candidate_key(publication);
            let old = state.value();
            if old.used.dom().contains(key) {
                let tracked earlier = self.used_right(key, old.used[key], state);
                publication.unique(earlier);
                assert(false);
            }
            self.unused_publication(key, state);
            self.publish(publication, tip, state, publication);
        } else if next.1 == encoding.empty_id() {
            self.clear(state);
        } else {
            state.value().forward(before, after);
        }
    }
}

} // verus!
