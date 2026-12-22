// verus: proven
//! Exact candidate custody inside a winning root comparison.

use super::{Key, cohort_encoding};
use crate::pool::banked_lifo::free_ids::CandidateLoan;
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState};
use crate::pool::banked_lifo::trusted::cohort_actors::CohortActorEdit;
use crate::pool::banked_lifo::trusted::root_records::{CohortAction, CohortCas, CohortMessage};
use crate::pool::banked_lifo::trusted::{CohortRoots, Inventory, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

/// Decodes a published message at the pair used by the physical comparison.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn project_compared_root(key: Key, message: CohortMessage, pair: (u32, usize))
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
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn settle_candidate_actor<'a>(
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
