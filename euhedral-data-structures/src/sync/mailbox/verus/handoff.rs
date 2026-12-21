// verus: proven
//! A finished stop publication cannot be left pending by the final claim owner.

use super::checked::Failure;
use super::head::Head;
use super::types::Observation;
use crate::sync::ClaimCell;
use crate::sync::claim_cell::ownership::failure_precedes_free_tip;
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, recheck_after_publication, retry_after_fence, sequenced_before,
};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

pub ghost struct HandoffCut {
    pub claim_tip: nat,
    pub claim_held: bool,
    pub writes: Map<nat, Option<Loc>>,
}

pub open spec fn no_superseding_write(
    writes: Map<nat, Option<Loc>>,
    published: nat,
    observed: nat,
) -> bool {
    forall|stamp: nat| #[trigger] writes.dom().contains(stamp)
        && published < stamp <= observed ==> writes[stamp].is_none()
}

pub(super) proof fn stopped_at_final_release<T, S>(
    tracked mailbox: &Head<T>,
    tracked claim: &ClaimCell<S>,
    tracked mailbox_credit: OpenInvariantCredit,
    tracked claim_credit: OpenInvariantCredit,
    tracked published: &Observation,
    publication: Event,
    tracked failed_stop: &Failure,
    unlock: Event,
    unlock_time: nat,
    fence: Event,
    read: Event,
    tracked observed: &Observation,
    tracked failed_retry: Option<&Failure>,
) -> (cut: HandoffCut)
    requires
        mailbox.wf(), claim.wf(),
        published.instance_id() == mailbox.history_id(),
        observed.instance_id() == mailbox.history_id(),
        published.element().1.is_some(),
        publication.occurred(),
        publication.kind() == (EventKind::Write {
            location: mailbox.loc(), timestamp: published.element().0, seq_cst: true,
        }),
        claim.witnesses_failure(failed_stop.1, failed_stop.0@),
        sequenced_before(publication, failed_stop.0@),
        unlock.occurred(), fence.occurred(), read.occurred(),
        publication.execution() == failed_stop.0@.execution(),
        publication.execution() == unlock.execution(),
        publication.execution() == fence.execution(),
        publication.execution() == read.execution(),
        unlock.kind() == (EventKind::Write {
            location: claim.location(), timestamp: unlock_time, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence,
        read.kind() == (EventKind::Load { location: mailbox.loc(), source: observed.element().0 }),
        sequenced_before(unlock, fence),
        sequenced_before(fence, read),
        failed_retry.is_none() ==> observed.element().1.is_none(),
        failed_retry.is_some() ==> {
            let failed = failed_retry.unwrap();
            &&& claim.witnesses_failure(failed.1, failed.0@)
            &&& failed.0@.execution() == unlock.execution()
            &&& sequenced_before(fence, failed.0@)
        },
    ensures
        !cut.claim_held && cut.claim_tip == unlock_time
            && no_superseding_write(cut.writes, published.element().0, observed.element().0) ==> {
            &&& published.element().0 < observed.element().0
            &&& cut.writes.dom().contains(published.element().0 + 1)
            &&& cut.writes[published.element().0 + 1].is_none()
        },
    opens_invariants [mailbox.namespace(), claim.namespace()]
{
    let writes = mailbox.interval(mailbox_credit, published, observed);
    let tracked (flag, claims) = claim.proof_state();
    claim.failure_witness_identity(failed_stop.1, failed_stop.0@);
    if failed_retry.is_some() {
        let later = failed_retry.unwrap();
        claim.failure_witness_identity(later.1, later.0@);
    }
    let mut tip = 0nat;
    let mut held = false;
    open_atomic_invariant_in_proof!(claim_credit => flag.inner() => state => {
        let current = state.1.0.value();
        tip = current.0;
        held = current.1;
        if !held && tip == unlock_time {
            let history = state.0.hist();
            claims.failure_is_in_history(failed_stop.1.element(), &state.1.0, &failed_stop.1);
            failure_precedes_free_tip(history, unlock_time, failed_stop.1.element());
            recheck_after_publication(
                publication, failed_stop.0@, unlock, fence, read, mailbox.loc(), claim.location(),
                published.element().0, failed_stop.1.element(), unlock_time, observed.element().0,
            );
            if failed_retry.is_some() {
                let tracked later = failed_retry.tracked_unwrap();
                claims.failure_is_in_history(later.1.element(), &state.1.0, &later.1);
                failure_precedes_free_tip(history, unlock_time, later.1.element());
                retry_after_fence(unlock, fence, later.0@, claim.location(), unlock_time, later.1.element());
                assert(false);
            }
            assert(observed.element().1.is_none());
            assert(published.element().0 < observed.element().0);
        }
    });
    HandoffCut { claim_tip: tip, claim_held: held, writes }
}

} // verus!
