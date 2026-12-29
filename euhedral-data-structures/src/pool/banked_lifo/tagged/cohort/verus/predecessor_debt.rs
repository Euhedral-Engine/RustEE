// verus: proven
//! Transfer the previous root's references to the winning Push.

use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState, DebtLink};
use crate::pool::banked_lifo::trusted::debt_calls::{DebtCommitted, DebtInstall};
use crate::pool::banked_lifo::trusted::refs_model::{
    DebtDraft, EscrowRight, ReferenceUnits, carries_raw,
};
use crate::pool::banked_lifo::trusted::root_records::{CohortRecords, commit_predecessor};
use crate::pool::banked_lifo::trusted::{
    CohortRoots, DebtInvariant, RawActorRight, SlotActorCatalog,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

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
        BackingPred::well_formed(*old(backing), count.backing_id()), old(backing).1.1.1.0.instance_id() == catalog.id(),
    ensures
        settled.0.acquired(count, returned, 1), settled.0.ordinary(),
        settled.0.birth == units.birth && settled.0.publication == units.publication,
        settled.1.instance_id() == catalog.id() && settled.1.key() == units.raw_actor().unwrap(),
        settled.1.value().is_none(),
        BackingPred::well_formed(*final(backing), count.backing_id()),
        final(backing).0 == old(backing).0 && final(backing).1.0 == old(backing).1.0,
        final(backing).1.1.0 == old(backing).1.1.0,
        final(backing).1.1.1.0.instance_id() == catalog.id(),
        final(backing).1.1.1.0.value() == old(backing).1.1.1.0.value().remove(units.raw_actor().unwrap()),
    opens_invariants [count.namespace()]
{
    units.forward(count, entered, returned, 1);
    count.escrow_current_unit(units, right, catalog, credit, returned, backing)
}

/// Commit the previous publication's debt and release any raw actor right.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn settle_predecessor(
    tracked debts: &DebtInvariant, tracked roots: &CohortRoots::Instance,
    tracked records: &mut CohortRoots::state, tracked registered: &mut BackingState,
    tracked draft: DebtDraft, tracked budget: Option<ReferenceUnits>,
    tracked pin: Option<(&ReferenceCount, ReferenceUnits)>, tracked escrow: Option<EscrowRight>,
    tracked catalog: Option<&SlotActorCatalog>, install: DebtInstall, tracked debt_credit: OpenInvariantCredit,
    tracked escrow_credit: OpenInvariantCredit,
) -> (tracked settled: (DebtCommitted, Option<RawActorRight>, DebtLink))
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
        BackingPred::well_formed(*old(registered), old(records).value().backing),
        pin.is_some() == budget.is_some() && pin.is_some() == (install.previous != FIRST_EPOCH),
        pin.is_some() ==> {
            let (count, units) = pin.unwrap();
            let previous = budget.unwrap();
            let key = previous.publication.value().binding.key;
            let committed = install.event.store_message_view;
            &&& count.wf() && count.key() == key && count.backing_id() == old(records).value().backing
            &&& previous.acquired_for(key, committed, (install.available + 1) as u64) && previous.ordinary()
            &&& install.finished.contains(committed)
            &&& units.acquired(count, install.entered, 1) && install.finished.contains(install.entered)
            &&& units.raw_actor().is_some() && carries_raw(units.token.multiset(), units.raw_actor())
            &&& previous.birth == units.birth
            &&& key.registry == draft.value().binding.key.registry && key.index == install.previous
            &&& install.previous_origin == Some(((previous.publication.instance_id(), previous.birth), previous.publication.value()))
            &&& escrow.is_some() && escrow.unwrap().instance_id() == count.id() && escrow.unwrap().key() == units.birth
            &&& catalog.is_some() && (catalog.unwrap().id(), catalog.unwrap().capacity()) == count.slot_catalog()
            &&& old(registered).1.1.1.0.instance_id() == catalog.unwrap().id()
        },
    ensures
        final(records).instance_id() == roots.id(),
        settled.2.instance_id() == debts.constant().2, settled.2.value() == debts.constant().1,
        settled.0.key() == (draft.instance_id(), draft.key()), settled.0.instance_id() == debts.constant().1,
        settled.0.value().installed(), settled.0.value().candidate == draft.value(),
        settled.0.value().install == install, settled.0.value().view == install.finished,
        final(records).value() == (CohortRecords {
            debts: old(records).value().debts.insert(settled.0.key(), settled.0), ..old(records).value()
        }),
        BackingPred::well_formed(*final(registered), old(records).value().backing),
        final(registered).0 == old(registered).0 && final(registered).1.0 == old(registered).1.0,
        final(registered).1.1.0 == old(registered).1.1.0,
        settled.1.is_some() == pin.is_some(),
        if pin.is_some() {
            let idle = settled.1.unwrap();
            &&& idle.instance_id() == catalog.unwrap().id() && idle.key() == pin.unwrap().1.raw_actor().unwrap()
            &&& idle.value().is_none()
            &&& final(registered).1.1.1.0.instance_id() == catalog.unwrap().id()
            &&& final(registered).1.1.1.0.value() == old(registered).1.1.1.0.value().remove(idle.key())
        } else { *final(registered) == *old(registered) },
    opens_invariants iset![debts.namespace()].union(
        if pin.is_some() { iset![pin.unwrap().0.namespace()] } else { iset![] })
{
    let tracked (units, idle) = if pin.is_some() {
        let tracked (count, raw) = pin.tracked_unwrap();
        budget.unwrap().forward_for(count.key(), install.event.store_message_view, install.finished, (install.available + 1) as u64);
        let tracked settled = escrow_predecessor_pin(count, raw, escrow.tracked_unwrap(),
            catalog.tracked_unwrap(), escrow_credit, install.entered, install.finished, registered);
        (Some(settled.0), Some(settled.1))
    } else {
        (None, None)
    };
    let tracked (committed, link) = commit_predecessor(debt_credit, debts, roots, records, draft, budget, units, install);
    (committed, idle, link)
}

} // verus!
