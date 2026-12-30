// verus: proven
//! The SC handoff excludes a recheck older than the losing publisher.

use super::super::signal::{DrainSignal, Poll};
use euhedral_data_structures::sync::{
    ClaimCell, ClaimGuard, claim_history, failure_precedes_free_tip,
};
use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, execution, recheck_after_publication, retry_after_fence, sequenced_before,
};
use vstd::prelude::*;

verus! {

/// A clear that loses the claim cannot be followed by a stale recheck.
/// A later reset or another holder may already have taken that clear.
pub(crate) proof fn recheck_after_busy<T>(
    signal: &DrainSignal, slot: &ClaimCell<T>,
    published: Event, failed: Poll, unlock: Event, fence: Event,
    observed: Poll, next: Option<ClaimGuard<'_, T>>,
    posted_at: nat, busy_at: nat, released_at: nat,
)
    requires
        published.occurred(), published.execution() == execution(),
        published.kind() == (EventKind::Write {
            location: signal.loc(), timestamp: posted_at, seq_cst: true,
        }),
        signal.observed(slot, Some(published), None, failed),
        failed.1 matches Some(event) && event.kind() == (EventKind::FailedCas {
            location: slot.location(), source: busy_at,
        }),
        unlock.occurred(), fence.occurred(),
        unlock.execution() == execution(), fence.execution() == execution(),
        unlock.kind() == (EventKind::Write {
            location: slot.location(), timestamp: released_at, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence, sequenced_before(unlock, fence),
        signal.observed(slot, Some(fence), next, observed),
        busy_at < released_at,
    ensures
        posted_at <= observed.0.1,
        observed.0.3.get_value(posted_at) == Some(true) && !observed.0.2
            ==> posted_at < observed.0.1,
{
    recheck_after_publication(published, failed.1.unwrap(), unlock, fence, observed.0.0,
        signal.loc(), slot.location(), posted_at, busy_at, released_at, observed.0.1);
}

/// At a final free cut a positive recheck must win the retry.
pub(crate) proof fn retry_at_free_cut<T>(
    signal: &DrainSignal, slot: &ClaimCell<T>, unlock: Event, fence: Event,
    observed: Poll, next: Option<ClaimGuard<'_, T>>,
    released_at: nat, claims: AtomicHistory<bool>,
)
    requires
        unlock.occurred(), fence.occurred(),
        unlock.execution() == execution(), fence.execution() == execution(),
        unlock.kind() == (EventKind::Write {
            location: slot.location(), timestamp: released_at, seq_cst: false,
        }),
        fence.kind() == EventKind::Fence, sequenced_before(unlock, fence),
        signal.observed(slot, Some(fence), next, observed),
        claim_history(claims, (released_at, false)),
        observed.1 matches Some(event) ==> (event.kind() matches EventKind::FailedCas { source, .. }
            ==> claims.get_value(source) == Some(true)),
    ensures observed.0.2 ==> next.is_some(),
{
    if observed.0.2 && next.is_none() {
        let event = observed.1.unwrap();
        if let EventKind::FailedCas { source, .. } = event.kind() {
            failure_precedes_free_tip(claims, released_at, source);
            retry_after_fence(unlock, fence, event, slot.location(), released_at, source);
        }
    }
}

}
