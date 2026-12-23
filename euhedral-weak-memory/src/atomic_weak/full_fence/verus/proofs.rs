// verus: trusted
//! RC11 event premises and the full-fence ordering consequences.

use super::{Event, EventKind, LocalOrder, execution, sequenced_before};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

pub open spec fn records(
    before: LocalOrder,
    after: LocalOrder,
    actual_thread: IsThread,
    event: Event,
) -> bool {
    &&& event.occurred()
    &&& event.execution() == execution()
    &&& event.thread() == actual_thread@
    &&& after.last() == Some(event)
    &&& match before.last() {
        Some(prior) if prior.thread() == event.thread() => sequenced_before(prior, event),
        _ => true,
    }
}

pub axiom fn sequenced_before_transitive(first: Event, middle: Event, last: Event)
    requires
        sequenced_before(first, middle),
        sequenced_before(middle, last),
    ensures
        sequenced_before(first, last),
;

pub axiom fn recheck_after_publication(
    publication: Event,
    failure: Event,
    unlock: Event,
    fence: Event,
    recheck: Event,
    published_location: CellId,
    claim_location: CellId,
    publication_time: nat,
    failed_source: nat,
    unlock_time: nat,
    recheck_source: nat,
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
        publication.kind() == (EventKind::Write {
            location: published_location, timestamp: publication_time, seq_cst: true,
        }),
        failure.kind() == (EventKind::FailedCas { location: claim_location, source: failed_source }),
        unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence,
        recheck.kind() == (EventKind::Load { location: published_location, source: recheck_source }),
        sequenced_before(publication, failure),
        sequenced_before(unlock, fence),
        sequenced_before(fence, recheck),
        failed_source < unlock_time,
    ensures
        publication_time <= recheck_source,
;

pub axiom fn retry_after_fence(
    unlock: Event,
    fence: Event,
    retry: Event,
    claim_location: CellId,
    unlock_time: nat,
    retry_source: nat,
)
    requires
        unlock.occurred(),
        fence.occurred(),
        retry.occurred(),
        unlock.execution() == fence.execution(),
        unlock.execution() == retry.execution(),
        unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence,
        retry.kind() == (EventKind::FailedCas { location: claim_location, source: retry_source }),
        sequenced_before(unlock, fence),
        sequenced_before(fence, retry),
    ensures
        unlock_time <= retry_source,
;

} // verus!
