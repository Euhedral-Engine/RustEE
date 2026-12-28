// verus: proven
//! Checks stop publication, guarded cleanup and fenced recheck through public operations.

use super::Mailbox;
use super::checked::Published;
use super::types::{ClaimSnapshot, ExchangeStep, Observation};
use crate::sync::claim_cell::{FailedRead, ReleasedMessage, UnsharedClaimCell};
use crate::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::ReleaseOwner;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, sequenced_before};

verus! {

pub type Failure = (Ghost<Event>, FailedRead);
type StopPublication<'a, T, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Published<T>>, Ghost<Event>,
    Tracked<Option<Failure>>, Option<T>, Tracked<Option<Observation>>,
);
type Terminal = (ClaimSnapshot, Option<ExchangeStep>);
type StopCut<'a, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Observation>, Tracked<ReleasedMessage>, Tracked<Option<Terminal>>,
);
type StopRecheck<'a, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Observation>, Ghost<(Event, Event, Event)>, Tracked<ReleasedMessage>, Tracked<Option<Failure>>,
);

#[allow(dead_code, reason = "checks the stop publisher's mailbox and claim operations")]
fn publish_stop<'a, T, S>(
    mailbox: &Mailbox<T>, slot: &'a ClaimCell<S>, value: T,
) -> ((guard, published, publication, failure, removed, source): StopPublication<'a, T, S>)
    requires mailbox.wf(), mailbox.shared(), slot.wf(),
    ensures
        published@.0.instance_id() == mailbox.history_id(),
        published@.0.element().1 == Some(published@.1.id()),
        published@.1@@ == value,
        publication@.occurred(),
        publication@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        publication@.kind() == (EventKind::Write {
            location: mailbox.loc(), timestamp: published@.0.element().0, seq_cst: true,
        }),
        guard.is_none() == failure@.is_some(),
        guard.is_some() == source@.is_some(),
        failure@.is_some() ==> {
            let (event, failed) = failure@.unwrap();
            &&& slot.witnesses_failure(failed, event@)
            &&& publication@.execution() == event@.execution()
            &&& sequenced_before(publication@, event@)
        },
        source@.is_some() ==> {
            &&& source@.unwrap().instance_id() == mailbox.history_id()
            &&& published@.0.element().0 <= source@.unwrap().element().0
            &&& source@.unwrap().element().1.is_some() == removed.is_some()
            &&& source@.unwrap().element().1 == Some(published@.1.id()) ==> removed == Some(value)
        },
    opens_invariants any
{
    let mut order = LocalOrder::begin();
    let (published, _, Ghost(publication), Tracked(publisher), Tracked(mut view), _) =
        mailbox.replace_seq_cst_event(value, &mut order);
    let ghost before = view@;
    let (guard, Ghost(attempt), Tracked(contender), Tracked(failed)) =
        slot.try_claim_event(&mut order, Tracked(&mut view));
    proof { publisher.tracked_unwrap().agrees(contender); }
    if guard.is_some() {
        proof { mailbox.preserve_seen(before, view@, published@.0.element().0); }
        let (_value, _observation, Tracked(authority), _, _) =
            mailbox.take_observed(Tracked(Some(view)), Ghost(Some(published@.0.element().0)));
        proof {
            if _observation@.element().1 == Some(published@.1.id()) {
                authority.tracked_borrow().agree(&published.borrow().1);
            }
        }
        (guard, published, Ghost(publication.unwrap()), Tracked(None), _value, Tracked(Some(_observation.get())))
    } else {
        let tracked refusal = (Ghost(attempt), failed.tracked_unwrap());
        (guard, published, Ghost(publication.unwrap()), Tracked(Some(refusal)), None, Tracked(None))
    }
}

#[allow(dead_code, reason = "checks the claim owner's fenced mailbox recheck and retry")]
fn release_and_recheck<'a, T, S>(
    mailbox: &Mailbox<T>, slot: &'a ClaimCell<S>, guard: ClaimGuard<'a, S>,
) -> ((next, observation, events, released, failure): StopRecheck<'a, S>)
    requires
        mailbox.wf(), slot.wf(),
        guard.cell() == slot, guard.active(),
        slot.valid(*guard.payload_value()),
        slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::standalone())),
    ensures
        observation@.instance_id() == mailbox.history_id(),
        slot.witnesses_release(released@, events@.0),
        next.is_none() && failure@.is_none() ==> observation@.element().1.is_none(),
        events@.0.occurred(), events@.1.occurred(), events@.2.occurred(),
        events@.0.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        events@.0.execution() == events@.1.execution(),
        events@.0.execution() == events@.2.execution(),
        events@.1.kind() == EventKind::Fence,
        events@.2.kind() == (EventKind::Load { location: mailbox.loc(), source: observation@.element().0 }),
        match events@.0.kind() {
            EventKind::Write { location, seq_cst, .. } => location == slot.location() && !seq_cst,
            _ => false,
        },
        sequenced_before(events@.0, events@.1),
        sequenced_before(events@.1, events@.2),
        failure@.is_some() ==> {
            let (event, failed) = failure@.unwrap();
            &&& slot.witnesses_failure(failed, event@)
            &&& events@.0.execution() == event@.execution()
            &&& sequenced_before(events@.1, event@)
        },
{
    let mut order = LocalOrder::begin();
    let (Ghost(unlock), Ghost(fence), Tracked(releaser), _view, released) = guard.release_seq_cst_event(&mut order);
    let (empty, observation, Ghost(read), Tracked(reader)) =
        mailbox.is_empty_seq_cst_event(&mut order, Tracked(Some(_view.get())));
    proof { releaser.agrees(reader); }
    let events = Ghost((unlock, fence, read));
    if empty {
        return (None, observation, events, released, Tracked(None));
    }
    let tracked mut view = ViewSeen::new();
    let (next, Ghost(retry), Tracked(contender), Tracked(failed)) =
        slot.try_claim_event(&mut order, Tracked(&mut view));
    let tracked failure;
    proof {
        reader.agrees(contender);
        failure = if failed.is_some() {
            euhedral_weak_memory::atomic_weak::full_fence::sequenced_before_transitive(fence, read, retry);
            Some((Ghost(retry), failed.tracked_unwrap()))
        } else {
            None
        };
    }
    (next, observation, events, released, Tracked(failure))
}

#[allow(dead_code, reason = "composes the stop publisher's refusal with the final claim owner's return")]
fn check_stop_release<'a, T, S>(
    mailbox: &Mailbox<T>,
    slot: &'a ClaimCell<S>,
    guard: ClaimGuard<'a, S>,
    Tracked(published): Tracked<&Observation>,
    Ghost(publication): Ghost<Event>,
    Tracked(failed): Tracked<&Failure>,
    Tracked(credits): Tracked<(OpenInvariantCredit, OpenInvariantCredit)>,
) -> ((next, observed, released, terminal): StopCut<'a, S>)
    requires
        mailbox.wf(), slot.wf(),
        guard.cell() == slot, guard.active(),
        slot.valid(*guard.payload_value()),
        slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::standalone())),
        published.instance_id() == mailbox.history_id(),
        published.element().1.is_some(),
        publication.occurred(),
        publication.kind() == (EventKind::Write {
            location: mailbox.loc(), timestamp: published.element().0, seq_cst: true,
        }),
        slot.witnesses_failure(failed.1, failed.0@),
        publication.execution() == failed.0@.execution(),
        publication.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        sequenced_before(publication, failed.0@),
    ensures
        terminal@.is_some() == next.is_none(),
        released@.instance_id() == slot.proof_instance(),
        terminal@.is_some() ==> {
            let (sample, exchange) = terminal@.unwrap();
            &&& sample.instance_id() == slot.proof_instance()
            &&& sample.element().released == released@.element()
            &&& exchange.is_some() == (!sample.element().held && sample.element().tip == released@.element().stamp)
            &&& exchange.is_some() ==> {
                let step = exchange.unwrap();
                &&& step.instance_id() == mailbox.history_id()
                &&& step.element().source == published.element()
                &&& step.element().written.0 == published.element().0 + 1
                &&& step.element().written.0 <= observed@.element().0
            }
        },
{
    let (next, observed, Ghost(events), released, Tracked(retry)) = release_and_recheck(mailbox, slot, guard);
    let tracked terminal;
    proof {
        slot.release_witness_identity(released@, events.0);
        slot.failure_witness_identity(failed.1, failed.0@);
        terminal = if next.is_none() {
            if retry.is_some() {
                let tracked failure = retry.tracked_borrow();
                slot.failure_witness_identity(failure.1, failure.0@);
            }
            let tracked retry = if retry.is_some() { Some(retry.tracked_borrow()) } else { None };
            let tracked sample = super::handoff::capture_claim(slot, credits.1, released.borrow(), failed, retry);
            let tracked exchange = super::handoff::stopped_at_final_release(
                mailbox, slot, credits.0, published, publication, failed,
                released.borrow(), &sample, events, observed.borrow(), retry,
            );
            Some((sample, exchange))
        } else {
            None
        };
    }
    (next, observed, released, Tracked(terminal))
}

} // verus!

#[allow(
    dead_code,
    reason = "checks UnsharedClaimCell::claim_first -> release_seq_cst outside guard.rs"
)]
#[verus_verify]
fn check_unshared_claim_first_release<T>(initial: T, replacement: T) {
    let mut fresh = UnsharedClaimCell::new(initial, verus_exec_expr! { Ghost(0int) });
    let mut order = LocalOrder::begin();
    proof_decl! {
        let tracked mut view = ViewSeen::new();
    }
    let (mut guard, _, _) = verus_exec_expr! { fresh.claim_first(&mut order, Tracked(&mut view)) };
    proof! {
        assert(*guard.payload_value() == initial);
    }
    *guard = replacement;
    proof! {
        assert(*guard.payload_value() == replacement);
    }
    proof_decl! {
        let tracked rel: (Ghost<Event>, Ghost<Event>, vstd::thread::IsThread, ViewSeen, ReleasedMessage);
    }
    {
        proof_with! { => Tracked(rel) }
        guard.release_seq_cst();
    }
    let _cell = fresh.into_shared();
}
