// verus: proven
//! Reference evidence for a cohort replacement.

use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::trusted::active_chain::{RootEdit, member_support, root_epoch};
use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, RootHold, positive_units,
};
use crate::pool::banked_lifo::trusted::refs_model::ReferenceUnits;
use crate::pool::banked_lifo::trusted::root_records::{CohortRecords, RootDependency};
use crate::pool::banked_lifo::trusted::{CohortRoots, EpochRegistration};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

/// Borrow the record dependency used by this comparison.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn previous_reference<'a>(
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
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn validate_root_ref(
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

pub(in crate::pool::banked_lifo::tagged::cohort) open spec fn supplied_reference<'a>(
    dependency: Option<RootDependency<'a>>, member_counter: Option<&'a ReferenceCount>,
    edit: RootEdit, push_pin: Option<(&'a ReferenceCount, ReferenceUnits)>,
) -> (&'a ReferenceCount, ReferenceUnits, u64) {
    if dependency.is_some() {
        let supplied = dependency.unwrap();
        (supplied.count, supplied.snapshot().unwrap(), supplied.amount)
    } else if member_counter.is_some() {
        (member_counter.unwrap(), edit.ticket.unwrap().1.value().record().unwrap(), 1)
    } else {
        (push_pin.unwrap().0, push_pin.unwrap().1, 1)
    }
}

/// Uses the caller's dependency to identify the record observed by the comparison.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn validate_previous_root(
    tracked roots: &CohortRoots::Instance, tracked records: &CohortRoots::state,
    tracked backing: &BackingState, tracked dependency: &Option<RootDependency<'_>>,
    tracked member_counter: &Option<&ReferenceCount>, tracked edit: &RootEdit,
    tracked push_pin: &Option<(&ReferenceCount, ReferenceUnits)>, tracked credit: OpenInvariantCredit,
    available: u32, root_view: ThreadView, caller: ThreadView, acquired: ThreadView,
)
    requires
        dependency.is_some() || member_counter.is_some() || push_pin.is_some(),
        records.instance_id() == roots.id(), records.value().root.is_some(), records.value().publication().is_some(),
        records.value().budget.is_some(),
        records.value().budget.unwrap().describes(
            records.value().publication().unwrap(), records.value().root.unwrap().1,
            records.value().backing, available, root_view),
        BackingPred::well_formed(*backing, records.value().backing),
        dependency.is_some() ==> dependency.unwrap().snapshot().is_some() && dependency.unwrap().for_backing(records.value().backing),
        member_counter.is_some() ==> {
            &&& edit.ticket.is_some()
            &&& edit.ticket.unwrap().1.instance_id() == records.value().backing
            &&& edit.ticket.unwrap().1.value().record().is_some()
        },
        {
            let (count, supplied, amount) = supplied_reference(*dependency, *member_counter, *edit, *push_pin);
            &&& count.wf() && count.backing_id() == records.value().backing
            &&& records.value().publication().unwrap().binding.key == count.key()
            &&& supplied.acquired(count, caller, amount) && acquired.contains(root_view) && acquired.contains(caller)
        },
    ensures {
        let (_, supplied, _) = supplied_reference(*dependency, *member_counter, *edit, *push_pin);
        &&& supplied.birth == records.value().root.unwrap().1
        &&& Some(supplied.publication.value()) == records.value().publication()
    },
    opens_invariants [supplied_reference(*dependency, *member_counter, *edit, *push_pin).0.namespace()]
{
    let tracked (count, pin, Ghost(amount)) = previous_reference(
        dependency, member_counter, edit, push_pin, backing, records.value().backing,
    );
    validate_root_ref(roots, records, backing, count, pin, credit, available, amount, root_view, caller, acquired);
}

/// Match a withdrawn member reference to the structural hold of the same root.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn validate_member_support(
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

} // verus!
