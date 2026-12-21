// expect: error error: precondition not satisfied
use euhedral_weak_memory::atomic_weak::full_fence::*;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

proof fn recheck_requires_a_failure_source_older_than_the_unlock(
    publication: Event, failure: Event, unlock: Event, fence: Event, recheck: Event,
    published: CellId, claim: CellId, sent: nat, failed: nat, unlocked: nat, observed: nat,
)
    requires
        publication.occurred(),
        failure.occurred(),
        unlock.occurred(),
        fence.occurred(),
        recheck.occurred(),
        publication.execution() == failure.execution(),
        publication.execution() == unlock.execution(),
        publication.execution() == fence.execution(),
        publication.execution() == recheck.execution(),
        publication.kind() == (EventKind::Write { location: published, timestamp: sent, seq_cst: true }),
        failure.kind() == (EventKind::FailedCas { location: claim, source: failed }),
        unlock.kind() == (EventKind::Write { location: claim, timestamp: unlocked, seq_cst: false }),
        fence.kind() == EventKind::Fence,
        recheck.kind() == (EventKind::Load { location: published, source: observed }),
        sequenced_before(publication, failure),
        sequenced_before(unlock, fence),
        sequenced_before(fence, recheck),
        failed >= unlocked,
{
    recheck_after_publication(
        publication, failure, unlock, fence, recheck, published, claim, sent, failed, unlocked, observed,
    );
}

} // verus!
