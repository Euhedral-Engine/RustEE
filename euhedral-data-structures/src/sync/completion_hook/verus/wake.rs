// verus: proven
//! Recheck and retry obligations at a final fenced unlock.

use super::fired::FiredFlag;
use super::registration::{FireTrace, RecheckTrace};
use crate::sync::ClaimCell;
use crate::sync::claim_cell::ownership::{ReleaseData, failure_precedes_free_tip, ordered_messages};
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, recheck_after_publication, retry_after_fence, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

pub proof fn recheck_observes_first_fire(
    publication: Event,
    failed_fire_claim: Event,
    final_unlock: Event,
    barrier: Event,
    recheck: Event,
    fired_location: CellId,
    claim_location: CellId,
    initial: nat,
    failed_source: nat,
    unlock_time: nat,
    recheck_source: nat,
    fired: bool,
)
    requires
        publication.occurred(),
        failed_fire_claim.occurred(),
        final_unlock.occurred(),
        barrier.occurred(),
        recheck.occurred(),
        publication.execution() == failed_fire_claim.execution(),
        publication.execution() == final_unlock.execution(),
        publication.execution() == barrier.execution(),
        publication.execution() == recheck.execution(),
        publication.kind() == (EventKind::Write {
            location: fired_location, timestamp: initial + 1, seq_cst: true,
        }),
        failed_fire_claim.kind() == (EventKind::FailedCas {
            location: claim_location, source: failed_source,
        }),
        final_unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        barrier.kind() == EventKind::Fence,
        recheck.kind() == (EventKind::Load { location: fired_location, source: recheck_source }),
        sequenced_before(publication, failed_fire_claim),
        sequenced_before(final_unlock, barrier),
        sequenced_before(barrier, recheck),
        failed_source < unlock_time,
        fired == (initial < recheck_source),
    ensures fired,
{
    recheck_after_publication(
        publication, failed_fire_claim, final_unlock, barrier, recheck,
        fired_location, claim_location, initial + 1, failed_source, unlock_time, recheck_source,
    );
}

pub proof fn last_unlock_excludes_failed_retry(
    final_unlock: Event,
    barrier: Event,
    retry: Event,
    claim_location: CellId,
    unlock_time: nat,
    retry_source: nat,
    cut: AtomicHistory<bool>,
)
    requires
        final_unlock.occurred(),
        barrier.occurred(),
        retry.occurred(),
        final_unlock.execution() == barrier.execution(),
        final_unlock.execution() == retry.execution(),
        final_unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        barrier.kind() == EventKind::Fence,
        retry.kind() == (EventKind::FailedCas { location: claim_location, source: retry_source }),
        sequenced_before(final_unlock, barrier),
        sequenced_before(barrier, retry),
        crate::sync::claim_cell::ownership::claim_history(cut, (unlock_time, false)),
        cut.get_value(retry_source) == Some(true),
    ensures false,
{
    failure_precedes_free_tip(cut, unlock_time, retry_source);
    retry_after_fence(final_unlock, barrier, retry, claim_location, unlock_time, retry_source);
}

pub proof fn recheck_observes_fire_after_claim_handoff(
    fired: AtomicPointsTo<bool>,
    initial: nat,
    publication: nat,
    claims: AtomicHistory<bool>,
    fired_unlock: nat,
    registration_source: nat,
    rechecking_view: ThreadView,
    recheck_source: nat,
)
    requires
        initial < publication,
        fired_unlock <= registration_source,
        ordered_messages(claims),
        claims.get_value(fired_unlock) == Some(false),
        claims.get_value(registration_source) == Some(false),
        rechecking_view.contains(claims.thread_view(registration_source)),
        fired.get_timestamp(claims.thread_view(fired_unlock)).is_some(),
        publication <= fired.get_timestamp(claims.thread_view(fired_unlock)).unwrap(),
        fired.get_timestamp(rechecking_view).is_some()
            ==> fired.get_timestamp(rechecking_view).unwrap() <= recheck_source,
    ensures
        initial < recheck_source,
{
    broadcast use group_view_history;
    assert(claims.get(fired_unlock).is_some());
    assert(claims.get(registration_source).is_some());
    assert(claims.thread_view(registration_source).contains(claims.thread_view(fired_unlock)));
    assert(rechecking_view.contains(claims.thread_view(fired_unlock)));
    fired.get_timestamp_monotonic(rechecking_view, claims.thread_view(fired_unlock));
}

pub proof fn retry_precludes_a_final_register_unlock(
    final_unlock: Event,
    barrier: Event,
    retry: Event,
    claim_location: CellId,
    unlock_time: nat,
    retry_time: nat,
    claimed: bool,
    cut: AtomicHistory<bool>,
)
    requires
        final_unlock.occurred(),
        barrier.occurred(),
        retry.occurred(),
        final_unlock.execution() == barrier.execution(),
        final_unlock.execution() == retry.execution(),
        final_unlock.kind() == (EventKind::Write {
            location: claim_location, timestamp: unlock_time, seq_cst: false,
        }),
        barrier.kind() == EventKind::Fence,
        sequenced_before(final_unlock, barrier),
        sequenced_before(barrier, retry),
        crate::sync::claim_cell::ownership::claim_history(cut, (unlock_time, false)),
        cut.get_value(retry_time) == Some(true),
        if claimed {
            &&& unlock_time < retry_time
            &&& retry.kind() == (EventKind::Write {
                location: claim_location, timestamp: retry_time, seq_cst: true,
            })
        } else {
            retry.kind() == (EventKind::FailedCas { location: claim_location, source: retry_time })
        },
    ensures false,
{
    if claimed {
        broadcast use group_view_history;
        assert(cut.get(retry_time).is_some());
        assert(cut.contains_timestamp(retry_time));
    } else {
        last_unlock_excludes_failed_retry(final_unlock, barrier, retry, claim_location, unlock_time, retry_time, cut);
    }
}

/// Samples the actual claim flag once. A completed registration cannot own the
/// final unlock after the first fire failed to claim.
pub(super) proof fn after_failed_fire<T>(
    fired: &FiredFlag,
    tracked slot: &ClaimCell<T>,
    tracked fire: &FireTrace,
    tracked registration: &RecheckTrace,
    tracked credit: OpenInvariantCredit,
) -> (current: (nat, bool))
    requires
        slot.wf(),
        fire.matches_failed(fired, slot),
        registration.matches(fired, slot),
    ensures
        match registration.unlock.kind() {
            EventKind::Write { timestamp, .. } => current != (timestamp, false),
            _ => false,
        },
    opens_invariants [slot.namespace()]
{
    let tracked firing_failure = fire.failed.tracked_borrow();
    let tracked retry_failure = if registration.failed.is_some() {
        Some(registration.failed.tracked_borrow())
    } else {
        None
    };
    let tracked retry_release = if registration.drained.is_some() {
        Some(&registration.drained.tracked_borrow().message)
    } else {
        None
    };
    let (history, current, _, _) = slot.cut_with_attempts(
        credit, Some(firing_failure), fire.claim.unwrap(),
        retry_failure, registration.retry.unwrap(),
        retry_release, registration.drained.unwrap().write, None, arbitrary(),
    );
    assert(registration.matches(fired, slot));
    assert(fire.matches_failed(fired, slot));
    if let (EventKind::Write { timestamp, .. }, EventKind::Load { source, .. }) =
        (registration.unlock.kind(), registration.read.kind()) {
        if current == (timestamp, false) {
            assert(firing_failure.element() == fire.failed.unwrap().element());
            assert(fire.claim.unwrap().execution() == registration.unlock.execution());
            failure_precedes_free_tip(history, timestamp, firing_failure.element());
            recheck_observes_first_fire(
                fire.publication, fire.claim.unwrap(), registration.unlock, registration.fence, registration.read,
                fired.loc(), slot.location(), fired.initial(), firing_failure.element(), timestamp, source,
                registration.fired,
            );
            if retry_failure.is_some() {
                last_unlock_excludes_failed_retry(
                    registration.unlock, registration.fence, registration.retry.unwrap(), slot.location(),
                    timestamp, retry_failure.unwrap().element(), history,
                );
            } else {
                let released = retry_release.unwrap().element().stamp;
                assert(history.get(released).is_some());
                euhedral_weak_memory::atomic_weak::history_get_contains_timestamp(history, released);
                assert(timestamp < released);
            }
        }
    }
    current
}

/// A firing thread may take an empty slot. Its release still carries the
/// publication into any registration whose unlock could be the last one.
pub(super) proof fn after_successful_fire<T>(
    fired: &FiredFlag,
    tracked slot: &ClaimCell<T>,
    tracked fire: &FireTrace,
    tracked registration: &RecheckTrace,
    tracked credit: OpenInvariantCredit,
) -> (last: Option<ReleaseData>)
    requires
        slot.wf(),
        fire.matches_release(fired, slot),
        registration.matches(fired, slot),
    ensures last != Some(registration.unlocked.element()),
    opens_invariants [slot.namespace()]
{
    let tracked firing_release = &fire.drained.tracked_borrow().message;
    let tracked retry_failure = if registration.failed.is_some() {
        Some(registration.failed.tracked_borrow())
    } else {
        None
    };
    let tracked retry_release = if registration.drained.is_some() {
        Some(&registration.drained.tracked_borrow().message)
    } else {
        None
    };
    let (history, current, _, last) = slot.cut_with_attempts(
        credit, None, arbitrary(),
        retry_failure, registration.retry.unwrap(), retry_release, registration.drained.unwrap().write,
        Some(firing_release), fire.drained.unwrap().write,
    );
    if last == Some(registration.unlocked.element()) {
        broadcast use group_view_history;
        let unlocked = registration.unlocked.element();
        let published = firing_release.element();
        assert(history.get(published.stamp).is_some());
        assert(history.contains_timestamp(published.stamp));
        assert(published.stamp <= current.0);
        if published.stamp == current.0 {
            assert(published == unlocked);
            assert(false);
        }
        assert(published.stamp <= unlocked.acquired.0);
        assert(history.get(unlocked.acquired.0).is_some());
        assert(unlocked.acquired.1.contains(published.view));
        fired.timestamp_monotone(published.view, unlocked.acquired.1);
        if let EventKind::Load { source, .. } = registration.read.kind() {
            assert(fired.initial() < source);
            assert(registration.fired);
        }
        if let EventKind::Write { timestamp, .. } = registration.unlock.kind() {
            assert(timestamp == unlocked.stamp) by {
                slot.release_stamp(registration.unlocked, registration.unlock);
            }
            if retry_failure.is_some() {
                last_unlock_excludes_failed_retry(
                    registration.unlock, registration.fence, registration.retry.unwrap(), slot.location(),
                    timestamp, retry_failure.unwrap().element(), history,
                );
            } else {
                let released = retry_release.unwrap().element().stamp;
                assert(history.get(released).is_some());
                assert(history.contains_timestamp(released));
                assert(timestamp < released);
            }
        }
    }
    last
}

} // verus!
