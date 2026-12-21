// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

#[cfg(verus_keep_ghost)]
use super::{Phase, ProtocolKey, progress::RecordedCall};
use super::{
    fired::FiredFlag,
    progress::{Pending, Progress, Submission},
    slot,
};
use crate::sync::claim_cell::{
    FailedRead, RecordedSite, ReleaseOwner, ReleaseSite, ReleasedMessage,
};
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
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

type RegistrationStart<'a, T> = (
    Registration<'a, T>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<Submission>, Tracked<ReleaseSite>,
);
type PreparedRegistration<T> = (
    Result<(), Entry<T>>, Option<Entry<T>>, Ghost<bool>, Tracked<Pending>, Tracked<RecheckTrace>, Tracked<RecordedSite>,
);
type PreparedFire<T> = (bool, Option<Entry<T>>, Tracked<Pending>, Tracked<FireTrace>, Tracked<RecordedSite>);
type Invocation<T> = Ghost<Option<(T, nat)>>;

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub tracked struct DrainRelease {
    pub ghost write: Event,
    pub tracked message: ReleasedMessage,
}

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub tracked struct FireTrace {
    pub ghost publication: Event,
    pub ghost first: bool,
    pub ghost claim: Option<Event>,
    pub tracked failed: Option<FailedRead>,
    pub tracked drained: Option<DrainRelease>,
}

impl FireTrace {
    pub open spec fn failed_in(self, key: ProtocolKey) -> bool {
        &&& self.first
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& self.publication.kind() == (EventKind::Write {
            location: key.publication.loc(), timestamp: key.initial + 1, seq_cst: true,
        })
        &&& self.claim.is_some()
        &&& self.failed.is_some()
        &&& self.publication.execution() == self.claim.unwrap().execution()
        &&& sequenced_before(self.publication, self.claim.unwrap())
        &&& key.failed(self.failed.unwrap(), self.claim.unwrap())
        &&& self.claim.unwrap().occurred()
        &&& self.claim.unwrap().kind() == (EventKind::FailedCas {
            location: key.slot, source: self.failed.unwrap().element(),
        })
    }

    pub open spec fn released_in(self, key: ProtocolKey) -> bool {
        &&& self.first
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& self.publication.kind() == (EventKind::Write {
            location: key.publication.loc(), timestamp: key.initial + 1, seq_cst: true,
        })
        &&& self.drained.is_some()
        &&& self.drained.unwrap().message.element().owner.is_drain()
        &&& key.released(self.drained.unwrap().message, self.drained.unwrap().write)
        &&& key.timestamp(self.drained.unwrap().message.element().view).is_some()
        &&& key.initial < key.timestamp(self.drained.unwrap().message.element().view).unwrap()
    }
    pub open spec fn valid(self, key: ProtocolKey) -> bool {
        self.first ==> self.failed_in(key) || self.released_in(key)
    }

}

#[allow(dead_code, reason = "the trace is erased in native builds")]
pub tracked struct RecheckTrace {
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
    pub open spec fn valid(self, key: ProtocolKey) -> bool {
        &&& self.unlocked.element().owner.is_registration()
        &&& key.released(self.unlocked, self.unlock)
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
            EventKind::Write { location, seq_cst, .. } => !seq_cst && location == key.slot,
            _ => false,
        }
        &&& match self.read.kind() {
            EventKind::Load { location, source } =>
                location == key.publication.loc() && (self.fired == (key.initial < source))
                && (key.timestamp(self.unlocked.element().acquired.1).is_some()
                    ==> key.timestamp(self.unlocked.element().acquired.1).unwrap() <= source),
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
                &&& key.failed(self.failed.unwrap(), self.retry.unwrap())
                &&& self.retry.unwrap().kind() == (EventKind::FailedCas {
                    location: key.slot, source: self.failed.unwrap().element(),
                })
            }
            &&& self.drained.is_some() ==> {
                let drained = self.drained.unwrap();
                &&& key.released(drained.message, drained.write)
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
pub(super) struct Hook<T> {
    pub fired: FiredFlag,
    pub slot: ClaimCell<Option<Entry<T>>>,
}

pub(super) open spec fn valid_callback<T>(owner: InstanceId, item: Option<Entry<T>>) -> bool {
    item.is_some() ==> item.unwrap().permit().instance_id() == owner
}

impl<T> Hook<T> {
    pub(super) open spec fn wf(&self) -> bool {
        &&& self.fired.wf()
        &&& self.slot.wf()
        &&& self.slot.registry() == Some(self.fired.ledger().registry())
        &&& forall|item: Option<Entry<T>>, owner: Option<ReleaseOwner>| #[trigger] self.slot.valid_release(item, owner)
            == (item.is_some() ==> owner.is_some() && owner.unwrap().is_registration())
        &&& self.fired.ledger().key().names(&self.slot)
        &&& self.fired.namespace() != self.slot.namespace()
        &&& forall|item: Option<Entry<T>>| #[trigger] self.slot.valid(item)
            == valid_callback(self.fired.ledger().id(), item)
    }

    #[inline]
    pub(super) const fn new(Ghost(slot_namespace): Ghost<int>) -> (hook: Self)
        ensures hook.wf(),
    {
        let seed = Progress::seed();
        let ghost owner = seed@.id();
        let ghost predicate = |item: Option<Entry<T>>| valid_callback(owner, item);
        let ghost effect = |item: Option<Entry<T>>, role: Option<ReleaseOwner>| {
            item.is_some() ==> role.is_some() && role.unwrap().is_registration()
        };
        let slot = ClaimCell::new_with_predicate(None, Ghost(slot_namespace), Ghost(predicate), Ghost(Some(seed@.sites.id())), Ghost(effect));
        let fired = FiredFlag::new(&slot, seed, Ghost(slot_namespace + 1));
        Self { fired, slot }
    }

    #[inline]
    pub(super) fn register<C: FnOnce(T)>(&self, offered: T, runner: C) -> ((result, id): (Result<(), T>, Ghost<nat>))
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures result.is_err() ==> result.unwrap_err() == offered,
    {
        let mut order = LocalOrder::begin();
        let (decision, view, ticket, submission, site) = begin(&self.fired, &self.slot, &mut order);
        let ghost id = ticket@.element().0;
        let entry = Entry::new(offered, submission);
        let progress = self.fired.progress();
        proof {
            progress.submission_owner_agrees(entry.permit());
            assert(self.slot.valid(Some(entry)));
            assert(self.slot.valid(None));
        }
        let (result, _) = match decision {
            Registration::Run => finish_registration(progress, ticket, Ok(()), Some(entry), without_recheck(), unused_site(site), runner),
            Registration::Refused => finish_registration(progress, ticket, Err(entry), None, without_recheck(), unused_site(site), runner),
            Registration::Held(guard) => {
                let (result, pending, _, ticket, trace, recorded) =
                    finish(&self.fired, &self.slot, guard, entry, &mut order, view, (ticket, site));
                proof { if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); } }
                finish_registration(progress, ticket, result, pending, with_recheck(trace), recorded, runner)
            }
        };
        (result, Ghost(id))
    }

    #[inline]
    pub(super) fn fire<C: FnOnce(T)>(&self, runner: C) -> ((first, called): (bool, Invocation<T>))
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
    {
        let mut order = LocalOrder::begin();
        assert(self.slot.valid(None));
        let (first, pending, ticket, trace, recorded) = prepare_fire(&self.fired, &self.slot, &mut order);
        let progress = self.fired.progress();
        proof { if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); } }
        finish_fire(progress, ticket, first, pending, trace, recorded, runner)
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
) -> ((decision, view, ticket, submission, site): RegistrationStart<'a, T>)
    requires
        fired.wf(),
        slot.wf(),
    ensures
        fired.ledger().owns(ticket@),
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
        match decision {
            Registration::Held(guard) =>
                guard.active() && guard.cell() == slot && guard.ready(view@@) && slot.valid(*guard.payload_value())
                && ticket@.element().1 == Phase::Registering,
            Registration::Run => ticket@.element().1 == Phase::Invoking,
            Registration::Refused => ticket@.element().1 == Phase::Returning,
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (ticket, submission, site) = start_registration(fired);
    let tracked mut view = ViewSeen::new();
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        return (Registration::Run, Tracked(view), ticket, submission, site);
    }
    let (claim, _, _, _) = slot.try_claim_event(order, Tracked(&mut view));
    if let Some(guard) = claim {
        return (Registration::Held(guard), Tracked(view), ticket, submission, site);
    }
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        (Registration::Run, Tracked(view), ticket, submission, site)
    } else {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Returning));
        (Registration::Refused, Tracked(view), ticket, submission, site)
    }
}

#[inline]
pub(super) fn install<T>(
    guard: &mut ClaimGuard<'_, Option<Entry<T>>>,
    offered: Entry<T>,
    Tracked(view): Tracked<ViewSeen>,
) -> (result: Result<(), Entry<T>>)
    requires old(guard).active(), old(guard).ready(view@),
        old(guard).cell().valid(*old(guard).payload_value()), old(guard).cell().valid(Some(offered)),
    ensures
        final(guard).active(),
        final(guard).ready(view@),
        final(guard).cell().valid(*final(guard).payload_value()),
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
        guard.cell().valid(*guard.payload_value()), guard.cell().valid(None),
        !owner.is_registration(), guard.cell().valid_release(None, Some(owner)),
    ensures
        taken == *guard.payload_value(),
        guard.cell().valid(taken),
        guard.cell().witnesses_release(message@, write@),
        message@.element().owner == owner,
        guard.claim_timestamp() < message@.element().stamp,
        message@.element().view.contains(view@),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let taken = slot::take(guard.borrow_payload_mut_with_view(Tracked(view)));
    assert(*guard.payload_value() == None);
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
        guard.cell().valid(*guard.payload_value()),
        guard.cell().valid(None),
        !owner.is_registration(),
        guard.cell().valid_release(None, Some(owner)),
        _fired.timestamp(guard.claim_view()).is_some(),
        _fired.initial() < _fired.timestamp(guard.claim_view()).unwrap(),
    ensures
        taken == *guard.payload_value(),
        guard.cell().valid(taken),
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
) -> ((first, callback, pending, trace, recorded): PreparedFire<T>)
    requires fired.wf(), slot.wf(), fired.ledger().key().names(slot), slot.valid(None),
        forall|operation: nat| #[trigger] slot.valid_release(None, Some(ReleaseOwner::drain(operation))),
    ensures
        fired.ledger().owns(pending@),
        pending@.element().1 == if callback.is_some() { Phase::Invoking } else { Phase::Returning },
        !first ==> callback.is_none(),
        slot.valid(callback),
        first == trace@.first,
        recorded@.instance_id() == fired.ledger().registry(),
        recorded@.element() == (pending@.element().0, None),
        trace@.valid(fired.ledger().key()),
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (already, claim, _publication, _attempted, Tracked(failed), view, pending, recorded) = fired.publish_and_claim(slot, order);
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
    proof {
        fired.protocol_key_agrees();
        if failed.is_some() {
            slot.failure_witness_identity(failed.unwrap(), _attempted@.unwrap());
        }
        if drained.is_some() {
            let release = drained.unwrap();
            slot.release_witness_identity(release.message, release.write);
            assert(fired.ledger().key().timestamp(release.message.element().view)
                == fired.timestamp(release.message.element().view));
        }
    }
    let tracked trace = FireTrace { publication: _publication@, first: !already, claim: _attempted@, failed, drained };
    (!already, callback, pending, Tracked(trace), recorded)
}

#[inline]
pub(super) fn start_registration(fired: &FiredFlag)
    -> ((ticket, submission, site): (Tracked<Pending>, Tracked<Submission>, Tracked<ReleaseSite>))
    requires fired.wf(),
    ensures
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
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
    (ticket, site): (Tracked<Pending>, Tracked<ReleaseSite>),
) -> ((result, callback, rechecked, pending, trace, recorded): PreparedRegistration<T>)
    requires
        fired.wf(),
        slot.wf(),
        fired.ledger().key().names(slot),
        guard.active(),
        guard.cell() == slot,
        guard.ready(view@),
        slot.valid(*guard.payload_value()),
        slot.valid(Some(offered)),
        slot.valid(None),
        slot.registry() == Some(fired.ledger().registry()),
        slot.valid_site(ReleaseOwner::registration(ticket@.element().0), Some(site@)),
        forall|value: Option<Entry<T>>| #[trigger] slot.valid_release(value, Some(ReleaseOwner::registration(ticket@.element().0))),
        forall|id: nat| #[trigger] slot.valid_release(None, Some(ReleaseOwner::drain(id))),
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
    ensures
        result.is_err() ==> result == Err(offered),
        slot.valid(callback),
        trace@.valid(fired.ledger().key()),
        trace@.unlocked.element().owner.operation == ticket@.element().0,
        recorded@.instance_id() == fired.ledger().registry(),
        recorded@.element() == (ticket@.element().0, Some(trace@.unlocked.element())),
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
    let (_rechecked, claim, _unlock, _fence, _read, _retry, Tracked(failed), view, ticket, Tracked(unlocked), recorded) =
        fired.recheck_and_retry(slot, guard, order, Tracked(view), ticket, site);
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
    proof {
        fired.protocol_key_agrees();
        slot.release_witness_identity(unlocked, _unlock@);
        assert(fired.ledger().key().timestamp(unlocked.element().acquired.1)
            == fired.timestamp(unlocked.element().acquired.1));
        if failed.is_some() {
            slot.failure_witness_identity(failed.unwrap(), _retry@.unwrap());
        }
        if drained.is_some() {
            let release = drained.unwrap();
            slot.release_witness_identity(release.message, release.write);
        }
    }
    let tracked trace = RecheckTrace { unlock: _unlock@, unlocked, fence: _fence@, read: _read@, fired: _rechecked, retry: _retry@, failed, drained };
    (result, callback, Ghost(_rechecked), ticket, Tracked(trace), recorded)
}

#[inline]
pub(super) fn deliver<R, T, C: FnOnce(T)>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    result: R,
    pending: Option<Entry<T>>,
    runner: C,
) -> ((returned, called, completed): (R, Invocation<T>, Tracked<Pending>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(runner, (pending.unwrap().value(),))
        },
    ensures
        returned == result,
        progress.owns(completed@),
        completed@.element() == (ticket@.element().0, Phase::Returning),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
{
    match pending {
        Some(entry) => {
            let ghost id = entry.permit().element();
            let value = entry.value;
            let permit = entry.permit;
            let ghost invoked = value;
            runner(value);
            progress.resolve(permit, Ghost(true));
            let ticket = progress.advance(ticket, Ghost(Phase::Returning));
            (result, Ghost(Some((invoked, id))), ticket)
        }
        None => (result, Ghost(None), ticket),
    }
}

#[inline]
pub(super) fn unused_site(Tracked(site): Tracked<ReleaseSite>) -> (recorded: Tracked<RecordedSite>)
    requires site.wf(),
    ensures recorded@.instance_id() == site.instance.id(), recorded@.element() == (site.site.element(), None),
    opens_invariants none
    no_unwind
{
    Tracked(site.conclude(None))
}

#[inline]
pub(super) fn without_recheck() -> (trace: Tracked<Option<RecheckTrace>>)
    ensures trace@.is_none(),
    opens_invariants none
    no_unwind
{
    Tracked(None)
}

#[inline]
pub(super) fn with_recheck(Tracked(recheck): Tracked<RecheckTrace>) -> (trace: Tracked<Option<RecheckTrace>>)
    ensures trace@ == Some(recheck),
    opens_invariants none
    no_unwind
{
    Tracked(Some(recheck))
}

#[inline]
pub(super) fn finish_registration<T, C: FnOnce(T)>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    result: Result<(), Entry<T>>,
    pending: Option<Entry<T>>,
    Tracked(recheck): Tracked<Option<RecheckTrace>>,
    Tracked(site): Tracked<RecordedSite>,
    runner: C,
) -> ((returned, called): (Result<(), T>, Invocation<T>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        site.instance_id() == progress.registry(),
        site.element() == (ticket@.element().0, if recheck.is_some() {
            Some(recheck.unwrap().unlocked.element())
        } else {
            None
        }),
        recheck.is_some() ==> {
            &&& recheck.unwrap().valid(progress.key())
            &&& recheck.unwrap().unlocked.element().owner.operation == ticket@.element().0
        },
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        result.is_err() ==> {
            &&& progress.owns_submission(result.unwrap_err().permit())
            &&& result.unwrap_err().permit().element() == ticket@.element().0
        },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(runner, (pending.unwrap().value(),))
        },
    ensures
        returned.is_ok() == result.is_ok(),
        returned.is_err() ==> returned.unwrap_err() == result.unwrap_err().value(),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
{
    let (outcome, called, ticket) = deliver(progress, ticket, result, pending, runner);
    let returned = match outcome {
        Ok(()) => Ok(()),
        Err(entry) => {
            let value = entry.value;
            let permit = entry.permit;
            progress.resolve(permit, Ghost(false));
            Err(value)
        }
    };
    let tracked receipt = RecordedCall { id: ticket@.element().0, fire: None, site, recheck };
    progress.finish(ticket, Tracked(receipt));
    (returned, called)
}

#[inline]
pub(super) fn finish_fire<T, C: FnOnce(T)>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    first: bool,
    pending: Option<Entry<T>>,
    Tracked(fire): Tracked<FireTrace>,
    Tracked(site): Tracked<RecordedSite>,
    runner: C,
) -> ((result, called): (bool, Invocation<T>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        fire.valid(progress.key()),
        site.instance_id() == progress.registry(),
        site.element() == (ticket@.element().0, None),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(runner, (pending.unwrap().value(),))
        },
    ensures
        result == first,
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
{
    let (result, called, ticket) = deliver(progress, ticket, first, pending, runner);
    let tracked receipt = RecordedCall { id: ticket@.element().0, fire: Some(fire), site, recheck: None };
    progress.finish(ticket, Tracked(receipt));
    (result, called)
}

} // verus!
