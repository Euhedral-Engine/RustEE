// expect: error error: precondition not satisfied
use euhedral_weak_memory::atomic_weak::full_fence::*;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

proof fn two_ordered_accesses_do_not_supply_a_fence(
    unlock: Event, retry: Event, claim: CellId, unlock_time: nat, retry_source: nat,
)
    requires
        unlock.occurred(),
        retry.occurred(),
        unlock.execution() == retry.execution(),
        unlock.kind() == (EventKind::Write { location: claim, timestamp: unlock_time, seq_cst: false }),
        retry.kind() == (EventKind::FailedCas { location: claim, source: retry_source }),
        sequenced_before(unlock, retry),
{
    retry_after_fence(unlock, unlock, retry, claim, unlock_time, retry_source);
}

} // verus!
