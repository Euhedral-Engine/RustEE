// expect: error error: precondition not satisfied
use euhedral_weak_memory::atomic_weak::full_fence::*;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

proof fn a_failure_on_another_allocation_has_no_claim_order(
    unlock: Event, fence: Event, retry: Event,
    claim: CellId, other_claim: CellId, unlock_time: nat, retry_source: nat,
)
    requires
        claim != other_claim,
        unlock.occurred(),
        fence.occurred(),
        retry.occurred(),
        unlock.execution() == fence.execution(),
        unlock.execution() == retry.execution(),
        unlock.kind() == (EventKind::Write { location: claim, timestamp: unlock_time, seq_cst: false }),
        fence.kind() == EventKind::Fence,
        retry.kind() == (EventKind::FailedCas { location: other_claim, source: retry_source }),
        sequenced_before(unlock, fence),
        sequenced_before(fence, retry),
{
    retry_after_fence(unlock, fence, retry, claim, unlock_time, retry_source);
}

} // verus!
