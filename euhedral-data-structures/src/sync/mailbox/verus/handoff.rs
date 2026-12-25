// verus: proven
//! A stop publication has a successor exchange at the final claim release.

use super::Mailbox;
use super::protocol::Failure;
use super::types::{ClaimSnapshot, ExchangeStep, Observation};
use crate::sync::ClaimCell;
use crate::sync::claim_cell::ReleasedMessage;
use crate::sync::claim_cell::ownership::{claim_history, failure_precedes_free_tip};
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, recheck_after_publication, retry_after_fence, sequenced_before,
};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

pub(super) proof fn capture_claim<T>(
    tracked claim: &ClaimCell<T>,
    tracked credit: OpenInvariantCredit,
    tracked release: &ReleasedMessage,
    tracked failed: &Failure,
    tracked retry: Option<&Failure>,
) -> (tracked sample: ClaimSnapshot)
    requires
        claim.wf(),
        release.instance_id() == claim.proof_instance(),
        failed.1.instance_id() == claim.proof_instance(),
        retry.is_some() ==> retry.unwrap().1.instance_id() == claim.proof_instance(),
    ensures
        sample.instance_id() == claim.proof_instance(),
        sample.element().released == release.element(),
        claim_history(sample.element().history, (sample.element().tip, sample.element().held)),
        sample.element().history.get_value(failed.1.element()) == Some(true),
        retry.is_some() ==> sample.element().history.get_value(retry.unwrap().1.element()) == Some(true),
    opens_invariants [claim.namespace()]
{
    let tracked (flag, claims) = claim.proof_state();
    let tracked sample;
    open_atomic_invariant_in_proof!(credit => flag.inner() => state => {
        claims.failure_is_in_history(failed.1.element(), &state.1.0, &failed.1);
        if retry.is_some() {
            let tracked later = retry.tracked_unwrap();
            claims.failure_is_in_history(later.1.element(), &state.1.0, &later.1);
        }
        sample = claims.sample_after_release(release.element(), &state.1.0, release);
    });
    sample
}

proof fn flag_at_capture(tracked sample: &ClaimSnapshot) -> (flag: (nat, bool))
    ensures flag == (sample.element().tip, sample.element().held),
{
    (sample.element().tip, sample.element().held)
}

pub(super) proof fn stopped_at_final_release<T, S>(
    tracked mailbox: &Mailbox<T>,
    claim: &ClaimCell<S>,
    tracked credit: OpenInvariantCredit,
    tracked published: &Observation,
    publication: Event,
    tracked failed_stop: &Failure,
    tracked release: &ReleasedMessage,
    tracked sample: &ClaimSnapshot,
    events: (Event, Event, Event),
    tracked observed: &Observation,
    tracked failed_retry: Option<&Failure>,
) -> (tracked exchange: Option<ExchangeStep>)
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
        claim.witnesses_release(*release, events.0),
        sample.instance_id() == claim.proof_instance(),
        sample.element().released == release.element(),
        claim_history(sample.element().history, (sample.element().tip, sample.element().held)),
        sample.element().history.get_value(failed_stop.1.element()) == Some(true),
        sequenced_before(publication, failed_stop.0@),
        events.1.occurred(), events.2.occurred(),
        publication.execution() == failed_stop.0@.execution(),
        publication.execution() == events.0.execution(),
        publication.execution() == events.1.execution(),
        publication.execution() == events.2.execution(),
        events.1.kind() == EventKind::Fence,
        events.2.kind() == (EventKind::Load { location: mailbox.loc(), source: observed.element().0 }),
        sequenced_before(events.0, events.1),
        sequenced_before(events.1, events.2),
        failed_retry.is_none() ==> observed.element().1.is_none(),
        failed_retry.is_some() ==> {
            let failed = failed_retry.unwrap();
            &&& claim.witnesses_failure(failed.1, failed.0@)
            &&& sample.element().history.get_value(failed.1.element()) == Some(true)
            &&& failed.0@.execution() == events.0.execution()
            &&& sequenced_before(events.1, failed.0@)
        },
    ensures
        exchange.is_some() == (!sample.element().held && sample.element().tip == release.element().stamp),
        exchange.is_some() ==> {
            let step = exchange.unwrap();
            &&& step.instance_id() == mailbox.history_id()
            &&& step.element().source == published.element()
            &&& step.element().written.0 == published.element().0 + 1
            &&& step.element().written.0 <= observed.element().0
        },
    opens_invariants [mailbox.namespace()]
{
    let (unlock, fence, read) = events;
    let unlock_time = release.element().stamp;
    let cut = sample.element();
    let (tip, held) = flag_at_capture(sample);
    if held || tip != unlock_time {
        return None;
    }
    claim.failure_witness_identity(failed_stop.1, failed_stop.0@);
    claim.release_witness_identity(*release, unlock);
    failure_precedes_free_tip(cut.history, unlock_time, failed_stop.1.element());
    recheck_after_publication(
        publication, failed_stop.0@, unlock, fence, read, mailbox.loc(), claim.location(),
        published.element().0, failed_stop.1.element(), unlock_time, observed.element().0,
    );
    if failed_retry.is_some() {
        let tracked later = failed_retry.tracked_unwrap();
        claim.failure_witness_identity(later.1, later.0@);
        failure_precedes_free_tip(cut.history, unlock_time, later.1.element());
        retry_after_fence(unlock, fence, later.0@, claim.location(), unlock_time, later.1.element());
        assert(false);
    }
    if published.element().0 == observed.element().0 {
        mailbox.same_write(published, observed);
        assert(false);
    }
    Some(mailbox.successor(credit, published, observed))
}

} // verus!
