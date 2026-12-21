// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

#[cfg(verus_keep_ghost)]
use super::Phase;
use super::{fired::FiredFlag, progress::{Pending, Progress, Submission}, slot};
use crate::sync::claim_cell::{FailedRead, ReleaseOwner, ReleasedMessage};
use crate::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

type PreparedRegistration<T> = (
    Result<(), Entry<T>>, Option<Entry<T>>, Ghost<bool>, Tracked<Pending>, Tracked<RecheckTrace>,
);
type PreparedFire<T> = (bool, Option<Entry<T>>, Tracked<Pending>, Tracked<FireTrace>);
type Invocation<T> = Ghost<Option<(T, nat)>>;

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub(super) tracked struct DrainRelease {
    pub ghost write: Event,
    pub tracked message: ReleasedMessage,
}

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub(super) tracked struct FireTrace {
    pub ghost publication: Event,
    pub ghost claim: Option<Event>,
    pub tracked failed: Option<FailedRead>,
    pub tracked drained: Option<DrainRelease>,
}

impl FireTrace {
    pub(super) open spec fn matches_failed<T>(self, fired: &FiredFlag, slot: &ClaimCell<T>) -> bool {
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& self.publication.kind() == (EventKind::Write {
            location: fired.loc(), timestamp: fired.initial() + 1, seq_cst: true,
        })
        &&& self.claim.is_some()
        &&& self.failed.is_some()
        &&& self.publication.execution() == self.claim.unwrap().execution()
        &&& sequenced_before(self.publication, self.claim.unwrap())
        &&& slot.witnesses_failure(self.failed.unwrap(), self.claim.unwrap())
        &&& self.claim.unwrap().occurred()
        &&& self.claim.unwrap().kind() == (EventKind::FailedCas {
            location: slot.location(), source: self.failed.unwrap().element(),
        })
    }

    pub(super) open spec fn matches_release<T>(self, fired: &FiredFlag, slot: &ClaimCell<T>) -> bool {
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& self.publication.kind() == (EventKind::Write {
            location: fired.loc(), timestamp: fired.initial() + 1, seq_cst: true,
        })
        &&& self.drained.is_some()
        &&& self.drained.unwrap().message.element().owner.is_drain()
        &&& slot.witnesses_release(self.drained.unwrap().message, self.drained.unwrap().write)
        &&& fired.timestamp(self.drained.unwrap().message.element().view).is_some()
        &&& fired.initial() < fired.timestamp(self.drained.unwrap().message.element().view).unwrap()
    }
}

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub(super) tracked struct RecheckTrace {
    pub ghost unlock: Event,
    pub tracked unlocked: ReleasedMessage,
    pub ghost fence: Event,
    pub ghost read: Event,
    pub ghost fired: bool,
    pub ghost retry: Option<Event>,
    pub tracked failed: Option<FailedRead>,
    pub tracked drained: Option<DrainRelease>,
}

impl RecheckTrace {
    pub(super) open spec fn matches<T>(self, fired: &FiredFlag, slot: &ClaimCell<T>) -> bool {
        &&& self.unlocked.element().owner.is_registration()
        &&& slot.witnesses_release(self.unlocked, self.unlock)
        &&& self.unlock.occurred()
        &&& self.fence.occurred()
        &&& self.read.occurred()
        &&& self.read.execution() == execution()
        &&& self.unlock.execution() == self.fence.execution()
        &&& self.fence.execution() == self.read.execution()
        &&& sequenced_before(self.unlock, self.fence)
        &&& sequenced_before(self.fence, self.read)
        &&& self.fence.kind() == EventKind::Fence
        &&& match self.unlock.kind() {
            EventKind::Write { location, seq_cst, .. } => !seq_cst && location == slot.location(),
            _ => false,
        }
        &&& match self.read.kind() {
            EventKind::Load { location, source } =>
                location == fired.loc() && (self.fired == (fired.initial() < source))
                && (fired.timestamp(self.unlocked.element().acquired.1).is_some()
                    ==> fired.timestamp(self.unlocked.element().acquired.1).unwrap() <= source),
            _ => false,
        }
        &&& !self.fired ==> self.failed.is_none() && self.drained.is_none()
        &&& self.fired ==> {
            &&& self.retry.is_some()
            &&& self.retry.unwrap().occurred()
            &&& self.retry.unwrap().execution() == self.fence.execution()
            &&& sequenced_before(self.fence, self.retry.unwrap())
            &&& self.failed.is_some() != self.drained.is_some()
            &&& self.failed.is_some() ==> {
                &&& slot.witnesses_failure(self.failed.unwrap(), self.retry.unwrap())
                &&& self.retry.unwrap().kind() == (EventKind::FailedCas {
                    location: slot.location(), source: self.failed.unwrap().element(),
                })
            }
            &&& self.drained.is_some() ==> {
                let drained = self.drained.unwrap();
                &&& slot.witnesses_release(drained.message, drained.write)
                &&& match self.unlock.kind() {
                    EventKind::Write { timestamp, .. } => timestamp < drained.message.element().stamp,
                    _ => false,
                }
            }
        }
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) struct Entry<T> {
    value: T,
    permit: Tracked<Submission>,
}

impl<T> Entry<T> {
    pub(super) closed spec fn value(&self) -> T {
        self.value
    }

    pub(super) closed spec fn permit(&self) -> Submission {
        self.permit@
    }

    #[inline]
    pub(super) fn new(value: T, permit: Tracked<Submission>) -> (entry: Self)
        ensures entry.value() == value, entry.permit() == permit@,
        opens_invariants none
        no_unwind
    {
        Self { value, permit }
    }
}

pub(super) open spec fn identity<T>(entry: Option<Entry<T>>) -> Option<(T, nat)> {
    match entry {
        Some(item) => Some((item.value(), item.permit().element())),
        None => None,
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) enum Registration<'a, T> {
    Run,
    Refused,
    Held(ClaimGuard<'a, Option<Entry<T>>>),
}

#[inline]
pub(super) fn begin<'a, T>(
    fired: &FiredFlag,
    slot: &'a ClaimCell<Option<Entry<T>>>,
    order: &mut LocalOrder,
) -> ((decision, view, ticket, submission): (Registration<'a, T>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<Submission>))
    requires
        fired.wf(),
        slot.wf(),
    ensures
        fired.ledger().owns(ticket@),
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        match decision {
            Registration::Held(guard) =>
                guard.active() && guard.cell() == slot && guard.ready(view@@) && ticket@.element().1 == Phase::Registering,
            Registration::Run => ticket@.element().1 == Phase::Invoking,
            Registration::Refused => ticket@.element().1 == Phase::Returning,
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (ticket, submission) = start_registration(fired);
    let tracked mut view = ViewSeen::new();
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        return (Registration::Run, Tracked(view), ticket, submission);
    }
    let (claim, _, _, _) = slot.try_claim_event(order, Tracked(&mut view));
    if let Some(guard) = claim {
        return (Registration::Held(guard), Tracked(view), ticket, submission);
    }
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        (Registration::Run, Tracked(view), ticket, submission)
    } else {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Returning));
        (Registration::Refused, Tracked(view), ticket, submission)
    }
}

#[inline]
pub(super) fn install<T>(
    guard: &mut ClaimGuard<'_, Option<Entry<T>>>,
    offered: Entry<T>,
    Tracked(view): Tracked<ViewSeen>,
) -> (result: Result<(), Entry<T>>)
    requires old(guard).active(), old(guard).ready(view@),
    ensures
        final(guard).active(),
        final(guard).ready(view@),
        final(guard).cell() == old(guard).cell(),
        final(guard).claim_view() == old(guard).claim_view(),
        match result {
            Ok(()) => old(guard).payload_value().is_none() && *final(guard).payload_value() == Some(offered),
            Err(refused) => refused == offered && *old(guard).payload_value() == *final(guard).payload_value(),
        },
    opens_invariants none
    no_unwind
{
    slot::register(guard.borrow_payload_mut_with_view(Tracked(view)), offered)
}

#[inline]
pub(super) fn take_and_release<T>(
    mut guard: ClaimGuard<'_, Option<Entry<T>>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
    Ghost(owner): Ghost<ReleaseOwner>,
) -> ((taken, write, message): (Option<Entry<T>>, Ghost<Event>, Tracked<ReleasedMessage>))
    requires guard.active(), guard.ready(view@),
    ensures
        taken == *guard.payload_value(),
        guard.cell().witnesses_release(message@, write@),
        message@.element().owner == owner,
        guard.claim_timestamp() < message@.element().stamp,
        message@.element().view.contains(view@),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let taken = slot::take(guard.borrow_payload_mut_with_view(Tracked(view)));
    let (write, message) = guard.release_with_view(order, Tracked(view), Ghost(owner));
    (taken, write, message)
}

#[inline]
pub(super) fn take_after_fire<T>(
    _fired: &FiredFlag,
    guard: ClaimGuard<'_, Option<Entry<T>>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
    Ghost(owner): Ghost<ReleaseOwner>,
) -> ((taken, write, message): (Option<Entry<T>>, Ghost<Event>, Tracked<ReleasedMessage>))
    requires
        guard.active(),
        guard.ready(view@),
        _fired.timestamp(guard.claim_view()).is_some(),
        _fired.initial() < _fired.timestamp(guard.claim_view()).unwrap(),
    ensures
        taken == *guard.payload_value(),
        guard.cell().witnesses_release(message@, write@),
        message@.element().owner == owner,
        _fired.timestamp(message@.element().view).is_some(),
        _fired.initial() < _fired.timestamp(message@.element().view).unwrap(),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let ghost acquired = guard.claim_view();
    let (taken, write, message) = take_and_release(guard, order, Tracked(view), Ghost(owner));
    proof {
        ThreadView::contains_trans(message@.element().view, view@, acquired);
        _fired.timestamp_monotone(acquired, message@.element().view);
    }
    (taken, write, message)
}

#[inline]
pub(super) fn prepare_fire<T>(
    fired: &FiredFlag,
    slot: &ClaimCell<Option<Entry<T>>>,
    order: &mut LocalOrder,
) -> ((first, callback, pending, trace): PreparedFire<T>)
    requires fired.wf(), slot.wf(),
    ensures
        fired.ledger().owns(pending@),
        pending@.element().1 == if callback.is_some() { Phase::Invoking } else { Phase::Returning },
        !first ==> callback.is_none(),
        first ==> trace@.matches_failed(fired, slot) || trace@.matches_release(fired, slot),
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (already, claim, _publication, _attempted, Tracked(failed), view, pending) = fired.publish_and_claim(slot, order);
    let tracked drained;
    let callback = match claim {
        Some(guard) => {
            let (callback, _write, Tracked(message)) = take_after_fire(fired, guard, order, view, Ghost(ReleaseOwner::drain(pending@.element().0)));
            proof { drained = Some(DrainRelease { write: _write@, message }); }
            callback
        }
        None => {
            proof { drained = None; }
            None
        }
    };
    let ghost phase = if callback.is_some() { Phase::Invoking } else { Phase::Returning };
    let pending = fired.progress().advance(pending, Ghost(phase));
    proof { if failed.is_some() { slot.failed_source(failed.unwrap(), _attempted@.unwrap()); } }
    let tracked trace = FireTrace { publication: _publication@, claim: _attempted@, failed, drained };
    (!already, callback, pending, Tracked(trace))
}

#[inline]
pub(super) fn start_registration(fired: &FiredFlag)
    -> ((ticket, submission): (Tracked<Pending>, Tracked<Submission>))
    requires fired.wf(),
    ensures
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
    opens_invariants [fired.namespace()]
    no_unwind
{
    fired.progress().begin_registration()
}

pub(super) proof fn acquired_firing_message<T>(
    fired: &FiredFlag,
    tracked guard: &ClaimGuard<'_, Option<Entry<T>>>,
    tracked credit: OpenInvariantCredit,
    tracked message: &ReleasedMessage,
    write: Event,
)
    requires
        guard.active(),
        guard.cell().witnesses_release(*message, write),
        message.element().stamp < guard.claim_timestamp(),
        fired.timestamp(message.element().view).is_some(),
        fired.initial() < fired.timestamp(message.element().view).unwrap(),
    ensures
        fired.timestamp(guard.claim_view()).is_some(),
        fired.initial() < fired.timestamp(guard.claim_view()).unwrap(),
    opens_invariants [guard.cell().namespace()]
{
    guard.acquire_includes_release(credit, message, write);
    fired.timestamp_monotone(message.element().view, guard.claim_view());
}

#[inline]
pub(super) fn finish<'a, T>(
    fired: &FiredFlag,
    slot: &'a ClaimCell<Option<Entry<T>>>,
    mut guard: ClaimGuard<'a, Option<Entry<T>>>,
    offered: Entry<T>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
    ticket: Tracked<Pending>,
) -> ((result, callback, rechecked, pending, trace): PreparedRegistration<T>)
    requires
        fired.wf(),
        slot.wf(),
        guard.active(),
        guard.cell() == slot,
        guard.ready(view@),
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
    ensures
        result.is_err() ==> result == Err(offered),
        trace@.matches(fired, slot),
        trace@.fired == rechecked@,
        fired.ledger().owns(pending@),
        pending@.element().0 == ticket@.element().0,
        pending@.element().1 == if callback.is_some() { Phase::Invoking } else { Phase::Returning },
        fired.timestamp(guard.claim_view()).is_some()
            && fired.initial() < fired.timestamp(guard.claim_view()).unwrap() ==> rechecked@,
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let result = install(&mut guard, offered, Tracked(view));
    let ticket = fired.progress().advance(ticket, Ghost(Phase::Rechecking));
    let (_rechecked, claim, _unlock, _fence, _read, _retry, Tracked(failed), view, ticket, Tracked(unlocked)) =
        fired.recheck_and_retry(slot, guard, order, Tracked(view), ticket);
    let tracked drained;
    let callback = match claim {
        Some(guard) => {
            let (callback, _write, Tracked(message)) = take_and_release(guard, order, view, Ghost(ReleaseOwner::drain(ticket@.element().0)));
            proof { drained = Some(DrainRelease { write: _write@, message }); }
            callback
        }
        None => {
            proof { drained = None; }
            None
        }
    };
    let ghost phase = if callback.is_some() { Phase::Invoking } else { Phase::Returning };
    let ticket = fired.progress().advance(ticket, Ghost(phase));
    proof { if failed.is_some() { slot.failed_source(failed.unwrap(), _retry@.unwrap()); } }
    let tracked trace = RecheckTrace { unlock: _unlock@, unlocked, fence: _fence@, read: _read@, fired: _rechecked, retry: _retry@, failed, drained };
    (result, callback, Ghost(_rechecked), ticket, Tracked(trace))
}

#[inline]
pub(super) fn deliver<R, F: FnOnce()>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    result: R,
    pending: Option<Entry<F>>,
) -> ((returned, called, completed): (R, Invocation<F>, Tracked<Pending>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(pending.unwrap().value(), ())
        },
    ensures
        returned == result,
        progress.owns(completed@),
        completed@.element() == (ticket@.element().0, Phase::Returning),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(called@.unwrap().0, (), ()),
{
    match pending {
        Some(entry) => {
            let ghost id = entry.permit().element();
            let value = entry.value;
            let permit = entry.permit;
            let _invoked = slot::invoke_once(value);
            progress.resolve(permit, Ghost(true));
            let ticket = progress.advance(ticket, Ghost(Phase::Returning));
            (result, Ghost(Some((_invoked@, id))), ticket)
        }
        None => (result, Ghost(None), ticket),
    }
}

#[inline]
pub(super) fn finish_registration<F: FnOnce()>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    result: Result<(), Entry<F>>,
    pending: Option<Entry<F>>,
) -> ((returned, called): (Result<(), F>, Invocation<F>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        result.is_err() ==> {
            &&& progress.owns_submission(result.unwrap_err().permit())
            &&& result.unwrap_err().permit().element() == ticket@.element().0
        },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(pending.unwrap().value(), ())
        },
    ensures
        returned.is_ok() == result.is_ok(),
        returned.is_err() ==> returned.unwrap_err() == result.unwrap_err().value(),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(called@.unwrap().0, (), ()),
{
    let (outcome, called, ticket) = deliver(progress, ticket, result, pending);
    let returned = match outcome {
        Ok(()) => Ok(()),
        Err(entry) => {
            let value = entry.value;
            let permit = entry.permit;
            progress.resolve(permit, Ghost(false));
            Err(value)
        }
    };
    progress.finish(ticket);
    (returned, called)
}

#[inline]
pub(super) fn finish_fire<F: FnOnce()>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    first: bool,
    pending: Option<Entry<F>>,
) -> ((result, called): (bool, Invocation<F>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(pending.unwrap().value(), ())
        },
    ensures
        result == first,
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(called@.unwrap().0, (), ()),
{
    let (result, called, ticket) = deliver(progress, ticket, first, pending);
    progress.finish(ticket);
    (result, called)
}

} // verus!
