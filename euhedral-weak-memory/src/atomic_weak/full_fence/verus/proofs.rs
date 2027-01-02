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

pub uninterp spec fn sc_rank(event: Event) -> int;

pub open spec fn is_sc(event: Event) -> bool {
    match event.kind() {
        EventKind::Write { seq_cst, .. } => seq_cst,
        EventKind::Load { .. } => event.is_sc_load(),
        EventKind::Fence => true,
        _ => false,
    }
}

/// Sequenced-before SC operations are ordered in the same direction in the SC order.
pub axiom fn sc_order_respects_sequence(first: Event, second: Event)
    requires
        first.occurred(), second.occurred(), first.execution() == second.execution(),
        is_sc(first), is_sc(second), sequenced_before(first, second),
    ensures sc_rank(first) < sc_rank(second),
;

pub open spec fn load_before_write(load: Event, write: Event) -> bool {
    match (load.kind(), write.kind()) {
        (
            EventKind::Load { location: read_loc, source },
            EventKind::Write { location: write_loc, timestamp, seq_cst: true },
        ) => read_loc == write_loc && source < timestamp,
        _ => false,
    }
}

/// A read of an earlier modification is coherence-ordered before the later write.
pub axiom fn sc_load_before_later_write(load: Event, write: Event)
    requires
        load.occurred(), write.occurred(), load.execution() == write.execution(),
        is_sc(load), load_before_write(load, write),
    ensures sc_rank(load) < sc_rank(write),
;

/// If a fence precedes a read that is coherence-ordered before an SC write,
/// the fence precedes the write in the SC order.
pub axiom fn sc_fence_before_later_write(fence: Event, load: Event, write: Event)
    requires
        fence.occurred(), load.occurred(), write.occurred(),
        fence.execution() == load.execution(), load.execution() == write.execution(),
        fence.kind() == EventKind::Fence, sequenced_before(fence, load),
        load_before_write(load, write),
    ensures sc_rank(fence) < sc_rank(write),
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
