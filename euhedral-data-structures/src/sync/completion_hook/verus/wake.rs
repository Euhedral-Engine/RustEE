// verus: proven
//! Recheck and retry obligations at a final fenced unlock.

use crate::sync::claim_cell::ownership::{failure_precedes_free_tip, ordered_messages};
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, recheck_after_publication, retry_after_fence, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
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

} // verus!
