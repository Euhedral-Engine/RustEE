// verus: proven
//! Recheck and retry obligations at a final fenced unlock.

use super::fired::FiredFlag;
use super::progress::{Entry, FirstFireReceipt, Offer, RegistrationDecision, Runs};
use super::registration::{FireTrace, Hook, RecheckTrace};
use super::{ProtocolKey, Ran};
use crate::sync::ClaimCell;
use crate::sync::claim_cell::ReleaseOwner;
use crate::sync::claim_cell::ownership::{
    ReleaseData, claim_history, failure_precedes_free_tip, ordered_messages,
    release_still_in_history,
};
use crate::sync::claim_cell::slot_occupancy::SlotSide;
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, recheck_after_publication, retry_after_fence, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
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

/// Public terminal cut summary returned by [`accepted_ran_once_refused_never`].
pub tracked struct DeliveryCut {
    pub ghost active: Set<nat>,
    pub ghost completed: Set<nat>,
    pub ghost started: nat,
    pub tracked run: Option<Runs>,
}

/// The hook at one instant. `run` names the finished operation that ran the asked callback.
pub(super) tracked struct TerminalCut<T> {
    pub ghost active: Set<nat>,
    pub ghost completed: Set<nat>,
    pub ghost started: nat,
    pub ghost first_operation: Option<nat>,
    pub ghost last: Option<ReleaseData>,
    pub ghost payload: Option<T>,
    pub ghost unresolved: Set<nat>,
    pub ghost outcomes: Map<nat, bool>,
    pub ghost registration_record: Option<ReleaseData>,
    pub tracked run: Option<Runs>,
}

proof fn retired_recheck_excludes_latest(
    key: ProtocolKey,
    history: AtomicHistory<bool>,
    last: ReleaseData,
    registration: RecheckTrace,
    fire: FireTrace,
)
    requires
        claim_history(history, (last.stamp, false)),
        ordered_messages(history),
        release_still_in_history(history, last),
        registration.valid(key),
        registration.unlocked.element() == last,
        fire.first,
        fire.valid(key),
        fire.failed_in(key) ==> {
            history.get_value(fire.failed.unwrap().element()) == Some(true)
        },
        !fire.failed_in(key) ==> {
            let release = fire.drained.unwrap().message.element();
            &&& release_still_in_history(history, release)
            &&& release.stamp != last.stamp
        },
        registration.failed.is_some()
            ==> history.get_value(registration.failed.unwrap().element()) == Some(true),
        registration.drained.is_some()
            ==> release_still_in_history(history, registration.drained.unwrap().message.element()),
    ensures false,
{
    if let EventKind::Load { source, .. } = registration.read.kind() {
        if fire.failed_in(key) {
            let failed_source = fire.failed.unwrap().element();
            failure_precedes_free_tip(history, last.stamp, failed_source);
            recheck_observes_first_fire(
                fire.publication, fire.claim.unwrap(), registration.unlock, registration.fence, registration.read,
                key.publication.loc(), key.slot, key.initial, failed_source, last.stamp, source, registration.fired,
            );
        } else {
            broadcast use group_view_history;
            let release = fire.drained.unwrap().message.element();
            assert(history.get(release.stamp).is_some());
            assert(history.contains_timestamp(release.stamp));
            assert(release.stamp < last.stamp);
            assert(release.stamp <= last.acquired.0);
            assert(history.get(last.acquired.0).is_some());
            assert(last.acquired.1.contains(release.view));
            key.publication.get_timestamp_monotonic(last.acquired.1, release.view);
            assert(key.initial < source);
            assert(registration.fired);
        }
    }
    if registration.failed.is_some() {
        last_unlock_excludes_failed_retry(
            registration.unlock, registration.fence, registration.retry.unwrap(), key.slot, last.stamp,
            registration.failed.unwrap().element(), history,
        );
    } else {
        let released = registration.drained.unwrap().message.element().stamp;
        assert(history.get(released).is_some());
        euhedral_weak_memory::atomic_weak::history_get_contains_timestamp(history, released);
        assert(last.stamp < released);
    }
}

pub(super) proof fn sample_terminal<T>(
    tracked fired: &FiredFlag,
    tracked slot: &ClaimCell<Option<Entry<T>>>,
    tracked slot_credit: OpenInvariantCredit,
    tracked ledger_credit: OpenInvariantCredit,
    tracked decision: Option<&RegistrationDecision>,
    tracked first: Option<&FirstFireReceipt>,
) -> (tracked cut: TerminalCut<Option<Entry<T>>>)
    requires
        fired.wf(),
        slot.intact(),
        slot.registry() == Some(fired.ledger().registry()),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] slot.payload_identity(item)
            == super::progress::callback_id(item),
        forall|item: Option<Entry<T>>, owner: Option<ReleaseOwner>| #[trigger] slot.valid_release(item, owner)
            ==> (item.is_some() ==> owner.is_some() && owner.unwrap().is_registration()),
        fired.ledger().key().names(slot),
        fired.namespace() != slot.namespace(),
        decision.is_some() ==> decision.unwrap().instance_id() == fired.ledger().id(),
        first.is_some() ==> first.unwrap().instance_id() == fired.ledger().id(),
    ensures
        forall|id: nat| #![trigger cut.active.contains(id)] #![trigger cut.completed.contains(id)] {
            &&& (id < cut.started) == (cut.active.contains(id) || cut.completed.contains(id))
            &&& !(cut.active.contains(id) && cut.completed.contains(id))
        },
        decision.is_some() ==> {
            &&& cut.completed.contains(decision.unwrap().element().0)
            &&& !cut.active.contains(decision.unwrap().element().0)
        },
        first.is_some() ==> {
            &&& cut.completed.contains(first.unwrap().element())
            &&& !cut.active.contains(first.unwrap().element())
        },
        cut.first_operation.is_some() == first.is_some(),
        first.is_some() ==> cut.first_operation == Some(first.unwrap().element()),
        cut.active.is_empty() ==> cut.payload.is_some() && cut.unresolved == super::progress::callback_set(cut.payload.unwrap()),
        cut.active.is_empty() && cut.first_operation.is_some()
            ==> cut.payload.unwrap().is_none() && cut.unresolved.is_empty(),
        cut.active.is_empty() && cut.first_operation.is_some() && cut.last.is_some()
            ==> !cut.last.unwrap().owner.is_registration(),
        decision.is_some() && cut.active.is_empty() && cut.first_operation.is_some() ==> {
            let (id, accepted) = decision.unwrap().element();
            &&& cut.outcomes.dom().contains(id)
            &&& cut.outcomes[id] == accepted
            &&& accepted ==> cut.run.is_some()
        },
        cut.run.is_some() ==> {
            &&& decision.is_some()
            &&& cut.run.unwrap().instance_id() == fired.ledger().id()
            &&& cut.run.unwrap().value().contains(decision.unwrap().element().0)
            &&& cut.completed.contains(cut.run.unwrap().key())
        },
    opens_invariants [fired.namespace(), slot.namespace()]
{
    fired.protocol_key_agrees();
    let tracked ledger = fired.tracked_ledger();
    let key = ledger.key();
    let tracked (flag, instance) = slot.proof_state();
    let tracked sampled;
    open_atomic_invariant_in_proof!(slot_credit => flag.inner() => state => {
        let tracked (points, (current, ((stored, last_site), (occupant, authority)))) = state;
        instance.latest_release(&current);
        let last = current.value().4;
        let owner = if last.is_some() { last.unwrap().owner.operation } else { 0 };
        let tracked physical = if last_site.is_some() { Some(last_site.tracked_borrow()) } else { None };
        let tracked tracked_occupant = if occupant.is_some() { Some(occupant.tracked_borrow()) } else { None };
        let tracked operations = ledger.completed_at_cut(ledger_credit, owner, physical, tracked_occupant, decision, first);
        let registration_record = if operations.registrar.is_some() {
            Some(operations.registrar.unwrap().unlocked.element())
        } else {
            None
        };
        let payload = if stored.is_some() { Some(*stored.unwrap().value().value()) } else { None };
        if operations.active.is_empty() && operations.fired.is_some() && last.is_some()
            && last.unwrap().owner.is_registration()
        {
            assert(last_site.is_some());
            assert(registration_record == last);
            let tracked trace = operations.registrar.tracked_borrow();
            let tracked fire = operations.fired.tracked_borrow();
            if fire.failed_in(key) {
                let tracked failed = fire.failed.tracked_borrow();
                instance.failure_is_in_history(failed.element(), &current, failed);
            } else {
                let tracked released = &fire.drained.tracked_borrow().message;
                instance.release_is_in_history(released.element(), &current, released);
                assert(released.element().stamp != last.unwrap().stamp);
            }
            if trace.failed.is_some() {
                let tracked failed = trace.failed.tracked_borrow();
                instance.failure_is_in_history(failed.element(), &current, failed);
            }
            if trace.drained.is_some() {
                let tracked released = &trace.drained.tracked_borrow().message;
                instance.release_is_in_history(released.element(), &current, released);
            }
            retired_recheck_excludes_latest(key, points.hist(), last.unwrap(), *trace, *fire);
        }
        if operations.active.is_empty() && operations.fired.is_some() && payload.is_some() {
            let release = if last.is_some() { Some(last.unwrap().owner) } else { None };
            assert(slot.valid_release(payload.unwrap(), release));
            assert(payload.unwrap().is_none());
            assert(occupant.is_some());
            assert(occupant.unwrap().value() == (flag.constant().7)(payload.unwrap()));
            assert((flag.constant().7)(payload.unwrap()) == slot.payload_identity(payload.unwrap()));
            assert(slot.payload_identity(payload.unwrap()) == super::progress::callback_id(payload.unwrap()));
            assert(occupant.unwrap().value().is_none());
            assert(operations.callbacks.is_empty());
        }
        sampled = TerminalCut {
            active: operations.active,
            completed: operations.completed,
            started: operations.issued,
            first_operation: operations.first_operation,
            last, payload, unresolved: operations.callbacks, outcomes: operations.outcomes, registration_record,
            run: operations.run,
        };
        state = (points, (current, ((stored, last_site), (occupant, authority))));
    });
    sampled
}

/// Accepted runs exactly once and as offered, refused never. `decision` and `offer` are what a
/// `register` of `offered` returned, `first` what the first `fire` returned, and `returned`,
/// `called` and `ran` what any one `register` or `fire` returned.
pub proof fn accepted_ran_once_refused_never<T>(
    tracked hook: &Hook<T>,
    tracked slot_credit: OpenInvariantCredit,
    tracked ledger_credit: OpenInvariantCredit,
    offered: T,
    tracked decision: &RegistrationDecision,
    tracked offer: &Offer<T>,
    tracked first: &FirstFireReceipt,
    tracked returned: &Runs,
    called: Option<(T, nat)>,
    tracked ran: Option<&Ran<T>>,
) -> (tracked cut: DeliveryCut)
    requires
        hook.wf(),
        decision.instance_id() == hook.id(),
        offer.names(hook.id(), decision.element().0, offered),
        first.instance_id() == hook.id(),
        returned.instance_id() == hook.id(),
        returned.value() == if called.is_some() { Set::empty().insert(called.unwrap().1) } else { Set::empty() },
        ran.is_some() == called.is_some(),
        ran.is_some() ==> ran.unwrap().offer.names(hook.id(), called.unwrap().1, called.unwrap().0),
    ensures
        forall|id: nat| #![trigger cut.active.contains(id)] #![trigger cut.completed.contains(id)] {
            &&& (id < cut.started) == (cut.active.contains(id) || cut.completed.contains(id))
            &&& !(cut.active.contains(id) && cut.completed.contains(id))
        },
        cut.completed.contains(decision.element().0),
        cut.completed.contains(first.element()),
        !decision.element().1 ==> !returned.value().contains(decision.element().0),
        returned.value().contains(decision.element().0) ==> called == Some((offered, decision.element().0)),
        decision.element().1 && cut.active.is_empty() ==> {
            &&& cut.run.is_some()
            &&& cut.run.unwrap().instance_id() == hook.id()
            &&& cut.completed.contains(cut.run.unwrap().key())
            &&& cut.run.unwrap().value().contains(decision.element().0)
            &&& returned.key() == cut.run.unwrap().key() <==> called == Some((offered, decision.element().0))
        },
    opens_invariants [hook.fired_namespace(), hook.slot_namespace()]
{
    hook.reveal_wf();
    let tracked cut = sample_terminal(&hook.fired, &hook.slot, slot_credit, ledger_credit, Some(decision), Some(first));
    hook.fired.protocol_key_agrees();
    let tracked ledger = hook.fired.tracked_ledger();
    if returned.value().contains(decision.element().0) {
        let (value, id) = called.unwrap();
        offer.agree(&ran.tracked_unwrap().offer, ledger.id(), id, offered, value);
    }
    if decision.element().1 {
        if cut.run.is_some() {
            ledger.ran_once(decision.element().0, cut.run.tracked_borrow(), returned);
        }
    } else {
        ledger.refused_was_not_run(decision, returned);
    }
    DeliveryCut {
        active: cut.active,
        completed: cut.completed,
        started: cut.started,
        run: cut.run,
    }
}

} // verus!
