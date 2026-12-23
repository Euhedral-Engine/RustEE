// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

#[cfg(verus_keep_ghost)]
use super::{Phase, ProtocolKey, progress::RecordedCall, wake::sample_terminal};
use super::{
    fired::FiredFlag,
    progress::{
        FirstClaim, FirstFireReceipt, Invoked, Pending, Placed, Progress, RegistrationDecision,
        RegistrationStart, Submission,
    },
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
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

type RegistrationBeginning<'a, T> = (
    Registration<'a, T>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<Submission>, Tracked<ReleaseSite>,
    Tracked<RegistrationStart>, Tracked<Evidence>,
);
type PreparedRegistration<T> = (
    Result<(), Entry<T>>, Option<Entry<T>>, Ghost<bool>, Tracked<Pending>, Tracked<RecheckTrace>, Tracked<RecordedSite>,
    Tracked<Option<Placed>>,
);
type PreparedFire<T> = (
    bool, Option<Entry<T>>, Tracked<Pending>, Tracked<FireTrace>, Tracked<RecordedSite>, Tracked<FirstClaim>,
);
type Installed<T> = (Result<(), Entry<T>>, Tracked<Pending>, Tracked<Option<Placed>>);
type Invocation<T> = Ghost<Option<(T, nat)>>;
type DeliveryObservation = Ghost<(bool, bool, Option<bool>)>;
type FireResult<T> = (bool, Invocation<T>, Tracked<Option<FirstFireReceipt>>, Tracked<Option<Invoked>>);
type Registered<T> = (Result<(), T>, Invocation<T>, Tracked<RegistrationDecision>, Tracked<Option<Invoked>>);
type Registering<T> = (Result<(), T>, Tracked<RegistrationDecision>, Tracked<Option<Evidence>>, Invocation<T>, Tracked<Option<Invoked>>);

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

pub(super) open spec fn callback_id<T>(item: Option<Entry<T>>) -> Option<nat> {
    if item.is_some() { Some(item.unwrap().permit().element()) } else { None }
}

pub(super) open spec fn callback_set<T>(item: Option<Entry<T>>) -> Set<nat> {
    if item.is_some() { Set::empty().insert(item.unwrap().permit().element()) } else { Set::empty() }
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
        &&& self.slot.occupant_owner() == Some(self.fired.ledger().occupant_owner())
        &&& forall|value: Option<Entry<T>>| #[trigger] self.slot.payload_identity(value) == callback_id(value)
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
        let (seed, Tracked(occupancy)) = Progress::seed();
        let ghost owner = seed@.id();
        let ghost predicate = |item: Option<Entry<T>>| valid_callback(owner, item);
        let ghost effect = |item: Option<Entry<T>>, role: Option<ReleaseOwner>| {
            item.is_some() ==> role.is_some() && role.unwrap().is_registration()
        };
        let slot = ClaimCell::new_with_predicate(
            None, Ghost(slot_namespace), Ghost(predicate), Ghost(Some(seed@.sites.id())), Ghost(effect),
            Tracked(Some(occupancy)), Ghost(|item: Option<Entry<T>>| callback_id(item)),
        );
        let fired = FiredFlag::new(&slot, seed, Ghost(slot_namespace + 1));
        Self { fired, slot }
    }

    #[inline]
    pub(super) fn register<C: FnOnce(T)>(&self, offered: T, runner: C)
        -> ((result, decision, refusal, called, invoked): Registering<T>)
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            result.is_err() ==> result.unwrap_err() == offered,
            decision@.instance_id() == self.fired.ledger().id(),
            decision@.element().1 == result.is_ok(),
            refusal@.is_some() == result.is_err(),
            refusal@.is_some() ==> refusal@.unwrap().refusal(
                self.fired.ledger().key(), self.fired.ledger().id(), decision@.element().0,
            ),
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.fired.ledger().id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
            },
        opens_invariants any
    {
        let mut order = LocalOrder::begin();
        let (decision, view, ticket, submission, site, started, Tracked(evidence)) = begin(&self.fired, &self.slot, &mut order);
        let entry = Entry::new(offered, submission);
        let progress = self.fired.progress();
        proof {
            progress.submission_owner_agrees(entry.permit());
            assert(self.slot.valid(Some(entry)));
            assert(self.slot.valid(None));
        }
        let tracked refusal;
        let (result, called, completed, invoked) = match decision {
            Registration::Run => {
                proof { refusal = None; }
                finish_registration(progress, ticket, Ok(()), Some(entry), without_recheck(), (unused_site(site), started), runner)
            }
            Registration::Refused => {
                proof { refusal = Some(evidence); }
                finish_registration(progress, ticket, Err(entry), None, without_recheck(), (unused_site(site), started), runner)
            }
            Registration::Held(guard) => {
                let (result, pending, _, ticket, trace, recorded, Tracked(placed)) =
                    finish(&self.fired, &self.slot, guard, entry, &mut order, view, (ticket, site));
                proof {
                    if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); }
                    refusal = if result.is_err() {
                        Some(Evidence { claim: None, occupant: placed, failed: None, attempt: None, read: None })
                    } else {
                        None
                    };
                }
                finish_registration(progress, ticket, result, pending, with_recheck(trace), (recorded, started), runner)
            }
        };
        (result, completed, Tracked(refusal), called, invoked)
    }

    #[inline]
    pub(super) fn fire<C: FnOnce(T)>(&self, runner: C) -> ((first, called, receipt, invoked): FireResult<T>)
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            receipt@.is_some() == first,
            receipt@.is_some() ==> receipt@.unwrap().instance_id() == self.fired.ledger().id(),
            !first ==> called@.is_none(),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.fired.ledger().id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
            },
        opens_invariants any
    {
        let mut order = LocalOrder::begin();
        assert(self.slot.valid(None));
        let (first, pending, ticket, trace, recorded, claim) = prepare_fire(&self.fired, &self.slot, &mut order);
        let progress = self.fired.progress();
        proof { if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); } }
        finish_fire(progress, ticket, first, pending, trace, recorded, claim, runner)
    }
}

#[allow(dead_code, reason = "checks composition of the native hook paths with the delivery receipt")]
pub(super) fn check_delivery<T, C: FnOnce(T), F: FnOnce(T)>(
    hook: &Hook<T>,
    offered: T,
    register_runner: C,
    fire_runner: F,
    Tracked(slot_credit): Tracked<OpenInvariantCredit>,
    Tracked(ledger_credit): Tracked<OpenInvariantCredit>,
) -> ((result, first, observation): (Result<(), T>, bool, DeliveryObservation))
    requires
        hook.wf(),
        forall|callback: T| #[trigger] call_requires(register_runner, (callback,)),
        forall|callback: T| #[trigger] call_requires(fire_runner, (callback,)),
    ensures
        result.is_err() ==> result.unwrap_err() == offered,
        {
            let (no_pending, free_slot, delivery) = observation@;
            first && no_pending && free_slot ==> delivery == Some(result.is_ok())
        },
    opens_invariants any
{
    let (result, Tracked(decision), _, _, _) = hook.register(offered, register_runner);
    let (first, _, Tracked(receipt), _) = hook.fire(fire_runner);
    let tracked receipt_ref = if receipt.is_some() { Some(receipt.tracked_borrow()) } else { None };
    let ghost cut = sample_terminal(
        &hook.fired, &hook.slot, slot_credit, ledger_credit, Some(&decision), receipt_ref,
    );
    assert(first ==> cut.first_operation == Some(receipt.unwrap().element()) && cut.first_operation.is_some());
    let ghost id = decision.element().0;
    let ghost observed = if cut.outcomes.dom().contains(id) { Some(cut.outcomes[id]) } else { None };
    (result, first, Ghost((cut.active.is_empty(), cut.payload.is_some(), observed)))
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
) -> ((decision, view, ticket, submission, site, started, evidence): RegistrationBeginning<'a, T>)
    requires
        fired.wf(),
        slot.wf(),
        fired.ledger().key().names(slot),
    ensures
        fired.ledger().owns(ticket@),
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        ticket@.callbacks() == Set::empty().insert(submission@.element()),
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
        started@.instance_id() == fired.ledger().id(),
        started@.element() == ticket@.element().0,
        match decision {
            Registration::Held(guard) =>
                guard.active() && guard.cell() == slot && guard.ready(view@@) && slot.valid(*guard.payload_value()) && guard.custody_matches()
                && ticket@.element().1 == Phase::Registering,
            Registration::Run => ticket@.element().1 == Phase::Invoking && evidence@.fired(fired.ledger().id()),
            Registration::Refused => ticket@.element().1 == Phase::Returning
                && evidence@.occupant.is_none() && evidence@.unfired_after_failed_claim(fired.ledger().key()),
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (ticket, submission, site, started) = start_registration(fired);
    let tracked mut view = ViewSeen::new();
    let (already, _, _, Tracked(fire_claim)) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        let tracked evidence = Evidence { claim: fire_claim, occupant: None, failed: None, attempt: None, read: None };
        return (Registration::Run, Tracked(view), ticket, submission, site, started, Tracked(evidence));
    }
    let (claim, Ghost(attempt), _, Tracked(failed)) = slot.try_claim_event(order, Tracked(&mut view));
    if let Some(guard) = claim {
        let tracked evidence = Evidence { claim: None, occupant: None, failed: None, attempt: None, read: None };
        return (Registration::Held(guard), Tracked(view), ticket, submission, site, started, Tracked(evidence));
    }
    let (already, Ghost(read), _, Tracked(fire_claim)) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        let tracked evidence = Evidence { claim: fire_claim, occupant: None, failed: None, attempt: None, read: None };
        (Registration::Run, Tracked(view), ticket, submission, site, started, Tracked(evidence))
    } else {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Returning));
        proof {
            fired.protocol_key_agrees();
            slot.failure_witness_identity(failed.unwrap(), attempt);
        }
        let tracked evidence = Evidence {
            claim: None, occupant: None, failed, attempt: Some(attempt), read: Some(read),
        };
        (Registration::Refused, Tracked(view), ticket, submission, site, started, Tracked(evidence))
    }
}

#[inline]
#[allow(
    clippy::redundant_pattern_matching,
    reason = "Verus rejects `Result::is_err` where this function opens invariants"
)]
pub(super) fn install<T>(
    guard: &mut ClaimGuard<'_, Option<Entry<T>>>,
    offered: Entry<T>,
    Tracked(view): Tracked<ViewSeen>,
    progress: &Progress,
    ticket: Tracked<Pending>,
) -> ((result, pending, occupant): Installed<T>)
    requires
        old(guard).active(), old(guard).ready(view@), old(guard).custody_matches(),
        old(guard).cell().valid(*old(guard).payload_value()), old(guard).cell().valid(Some(offered)),
        old(guard).cell().occupant_owner() == Some(progress.occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] old(guard).cell().payload_identity(item) == callback_id(item),
        progress.wf(), progress.owns(ticket@), ticket@.callbacks().contains(offered.permit().element()),
    ensures
        final(guard).active(), final(guard).ready(view@), final(guard).custody_matches(),
        final(guard).cell() == old(guard).cell(),
        final(guard).claim_view() == old(guard).claim_view(),
        final(guard).cell().valid(*final(guard).payload_value()),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        match result {
            Ok(()) => {
                &&& old(guard).payload_value().is_none() && *final(guard).payload_value() == Some(offered)
                &&& pending@.callbacks() == ticket@.callbacks().remove(offered.permit().element())
            },
            Err(refused) => {
                &&& refused == offered && *old(guard).payload_value() == *final(guard).payload_value()
                &&& pending@.callbacks() == ticket@.callbacks()
                &&& old(guard).payload_value().is_some()
                &&& occupant@.is_some()
                &&& occupant@.unwrap().instance_id() == progress.id()
                &&& occupant@.unwrap().element() == callback_id(*old(guard).payload_value()).unwrap()
                &&& occupant@.unwrap().element() != offered.permit().element()
            },
        },
    opens_invariants [progress.namespace()]
    no_unwind
{
    let ghost before = *guard.payload_value();
    let ghost offered_id = offered.permit().element();
    let result = slot::register(guard.borrow_payload_mut_with_view(Tracked(view)), offered);
    let ghost placed = if result.is_ok() { Some(offered_id) } else { None };
    proof {
        guard.tracker_matches_cell();
        assert(guard.occupancy().is_some());
        assert(guard.occupancy().unwrap().value() == callback_id(before));
    }
    let tracked occupant;
    if let Err(_) = &result {
        let Tracked(seen) = progress.observe_occupied(Tracked(ticket.borrow()), guard.tracker());
        proof { occupant = Some(seen); }
    } else {
        proof { occupant = None; }
    }
    let ticket = progress.place(ticket, guard.tracker(), Ghost(placed));
    (result, ticket, Tracked(occupant))
}

#[inline]
pub(super) fn take_and_release<T>(
    mut guard: ClaimGuard<'_, Option<Entry<T>>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
    Ghost(owner): Ghost<ReleaseOwner>,
    progress: &Progress,
    ticket: Tracked<Pending>,
) -> ((taken, write, message, pending): (Option<Entry<T>>, Ghost<Event>, Tracked<ReleasedMessage>, Tracked<Pending>))
    requires guard.active(), guard.ready(view@),
        guard.cell().valid(*guard.payload_value()), guard.cell().valid(None),
        !owner.is_registration(),
        guard.custody_matches(),
        guard.cell().occupant_owner() == Some(progress.occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] guard.cell().payload_identity(item) == callback_id(item),
        progress.wf(), progress.owns(ticket@), guard.cell().valid_release(None, Some(owner)),
    ensures
        taken == *guard.payload_value(),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        pending@.callbacks() =~= ticket@.callbacks().union(callback_set(taken)),
        taken.is_some() ==> !ticket@.callbacks().contains(taken.unwrap().permit().element()),
        guard.cell().valid(taken),
        guard.cell().witnesses_release(message@, write@),
        message@.element().owner == owner,
        guard.claim_timestamp() < message@.element().stamp,
        message@.element().view.contains(view@),
    opens_invariants [guard.cell().namespace(), progress.namespace()]
    no_unwind
{
    let ghost before = *guard.payload_value();
    let taken = slot::take(guard.borrow_payload_mut_with_view(Tracked(view)));
    proof {
        guard.tracker_matches_cell();
        assert(guard.occupancy().is_some());
        assert(guard.occupancy().unwrap().value() == callback_id(before));
    }
    let pending = progress.take(ticket, guard.tracker());
    assert(*guard.payload_value() == None);
    let (write, message) = guard.release_with_view(order, Tracked(view), Ghost(owner));
    (taken, write, message, pending)
}

#[inline]
pub(super) fn take_after_fire<T>(
    _fired: &FiredFlag,
    guard: ClaimGuard<'_, Option<Entry<T>>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
    Ghost(owner): Ghost<ReleaseOwner>,
    progress: &Progress,
    ticket: Tracked<Pending>,
) -> ((taken, write, message, pending): (Option<Entry<T>>, Ghost<Event>, Tracked<ReleasedMessage>, Tracked<Pending>))
    requires
        guard.active(),
        guard.ready(view@),
        guard.cell().valid(*guard.payload_value()),
        guard.cell().valid(None),
        !owner.is_registration(),
        guard.custody_matches(),
        guard.cell().occupant_owner() == Some(progress.occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] guard.cell().payload_identity(item) == callback_id(item),
        progress.wf(), progress.owns(ticket@),
        guard.cell().valid_release(None, Some(owner)),
        _fired.timestamp(guard.claim_view()).is_some(),
        _fired.initial() < _fired.timestamp(guard.claim_view()).unwrap(),
    ensures
        taken == *guard.payload_value(),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        pending@.callbacks() =~= ticket@.callbacks().union(callback_set(taken)),
        taken.is_some() ==> !ticket@.callbacks().contains(taken.unwrap().permit().element()),
        guard.cell().valid(taken),
        guard.cell().witnesses_release(message@, write@),
        message@.element().owner == owner,
        _fired.timestamp(message@.element().view).is_some(),
        _fired.initial() < _fired.timestamp(message@.element().view).unwrap(),
    opens_invariants [guard.cell().namespace(), progress.namespace()]
    no_unwind
{
    let ghost acquired = guard.claim_view();
    let (taken, write, message, pending) = take_and_release(guard, order, Tracked(view), Ghost(owner), progress, ticket);
    proof {
        ThreadView::contains_trans(message@.element().view, view@, acquired);
        _fired.timestamp_monotone(acquired, message@.element().view);
    }
    (taken, write, message, pending)
}

#[inline]
pub(super) fn prepare_fire<T>(
    fired: &FiredFlag,
    slot: &ClaimCell<Option<Entry<T>>>,
    order: &mut LocalOrder,
) -> ((first, callback, pending, trace, recorded, claim): PreparedFire<T>)
    requires fired.wf(), slot.wf(), fired.ledger().key().names(slot), slot.valid(None),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] slot.payload_identity(item) == callback_id(item),
        forall|operation: nat| #[trigger] slot.valid_release(None, Some(ReleaseOwner::drain(operation))),
    ensures
        fired.ledger().owns(pending@),
        pending@.element().1 == if callback.is_some() { Phase::Invoking } else { Phase::Returning },
        !first ==> callback.is_none(),
        slot.valid(callback),
        pending@.callbacks() =~= callback_set(callback),
        first == trace@.first,
        recorded@.instance_id() == fired.ledger().registry(),
        recorded@.element() == (pending@.element().0, None),
        trace@.valid(fired.ledger().key()),
        claim@.instance_id() == fired.ledger().id(),
        first ==> claim@.value() == pending@.element().0,
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (already, claim, _publication, _attempted, Tracked(failed), view, pending, recorded, first_claim) = fired.publish_and_claim(slot, order);
    let tracked drained;
    let (callback, pending) = match claim {
        Some(guard) => {
            let (callback, _write, Tracked(message), pending) = take_after_fire(
                fired, guard, order, view, Ghost(ReleaseOwner::drain(pending@.element().0)), fired.progress(), pending,
            );
            proof { drained = Some(DrainRelease { write: _write@, message }); }
            (callback, pending)
        }
        None => {
            proof { drained = None; }
            (None, pending)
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
    (!already, callback, pending, Tracked(trace), recorded, first_claim)
}

#[inline]
pub(super) fn start_registration(fired: &FiredFlag)
    -> ((ticket, submission, site, started): (Tracked<Pending>, Tracked<Submission>, Tracked<ReleaseSite>, Tracked<RegistrationStart>))
    requires fired.wf(),
    ensures
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        ticket@.callbacks() == Set::empty().insert(submission@.element()),
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
        started@.instance_id() == fired.ledger().id(),
        started@.element() == ticket@.element().0,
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
) -> ((result, callback, rechecked, pending, trace, recorded, placed): PreparedRegistration<T>)
    requires
        fired.wf(),
        slot.wf(),
        fired.ledger().key().names(slot),
        guard.active(), guard.custody_matches(),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] slot.payload_identity(item) == callback_id(item),
        ticket@.callbacks() == Set::empty().insert(offered.permit().element()),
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
        pending@.callbacks() =~= callback_set(callback).union(if result.is_err() {
            Set::empty().insert(offered.permit().element())
        } else {
            Set::empty()
        }),
        callback.is_some() && result.is_err() ==> callback.unwrap().permit().element() != offered.permit().element(),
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
        result.is_err() ==> {
            &&& placed@.is_some()
            &&& placed@.unwrap().instance_id() == fired.ledger().id()
            &&& placed@.unwrap().element() != offered.permit().element()
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (result, ticket, occupant) = install(&mut guard, offered, Tracked(view), fired.progress(), ticket);
    let ticket = fired.progress().advance(ticket, Ghost(Phase::Rechecking));
    let (_rechecked, claim, _unlock, _fence, _read, _retry, Tracked(failed), view, ticket, Tracked(unlocked), recorded) =
        fired.recheck_and_retry(slot, guard, order, Tracked(view), ticket, site);
    let tracked drained;
    let (callback, ticket) = match claim {
        Some(guard) => {
            let (callback, _write, Tracked(message), ticket) = take_and_release(
                guard, order, view, Ghost(ReleaseOwner::drain(ticket@.element().0)), fired.progress(), ticket,
            );
            proof { drained = Some(DrainRelease { write: _write@, message }); }
            (callback, ticket)
        }
        None => {
            proof { drained = None; }
            (None, ticket)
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
    (result, callback, Ghost(_rechecked), ticket, Tracked(trace), recorded, occupant)
}

#[inline]
pub(super) fn deliver<R, T, C: FnOnce(T)>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    result: R,
    pending: Option<Entry<T>>,
    runner: C,
) -> ((returned, called, completed, receipt): (R, Invocation<T>, Tracked<Pending>, Tracked<Option<Invoked>>))
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& ticket@.callbacks().contains(pending.unwrap().permit().element())
            &&& call_requires(runner, (pending.unwrap().value(),))
        },
    ensures
        returned == result,
        progress.owns(completed@),
        completed@.element() == (ticket@.element().0, Phase::Returning),
        completed@.callbacks() =~= ticket@.callbacks().difference(callback_set(pending)),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
        receipt@.is_some() == pending.is_some(),
        receipt@.is_some() ==> {
            &&& receipt@.unwrap().instance_id() == progress.id()
            &&& receipt@.unwrap().element() == pending.unwrap().permit().element()
        },
    opens_invariants any
{
    match pending {
        Some(entry) => {
            let ghost id = entry.permit().element();
            let value = entry.value;
            let permit = entry.permit;
            let ghost invoked = value;
            let ghost witness = runner;
            runner(value);
            let (ticket, Tracked(receipt)) = progress.invoked::<T, C>(ticket, permit, Ghost(witness), Ghost(invoked));
            let ticket = progress.advance(ticket, Ghost(Phase::Returning));
            (result, Ghost(Some((invoked, id))), ticket, Tracked(Some(receipt)))
        }
        None => (result, Ghost(None), ticket, Tracked(None)),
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
    release: (Tracked<RecordedSite>, Tracked<RegistrationStart>),
    runner: C,
) -> ((returned, called, decision, invoked): Registered<T>)
    requires
        progress.wf(),
        progress.owns(ticket@),
        release.1@.instance_id() == progress.id(),
        release.1@.element() == ticket@.element().0,
        ticket@.callbacks() =~= callback_set(pending).union(if result.is_err() {
            Set::empty().insert(result.unwrap_err().permit().element())
        } else { Set::empty() }),
        pending.is_some() && result.is_err() ==> pending.unwrap().permit().element() != result.unwrap_err().permit().element(),
        release.0@.instance_id() == progress.registry(),
        release.0@.element() == (ticket@.element().0, if recheck.is_some() {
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
        decision@.instance_id() == progress.id(),
        decision@.element() == (ticket@.element().0, returned.is_ok()),
        invoked@.is_some() == called@.is_some(),
        invoked@.is_some() ==> {
            &&& invoked@.unwrap().instance_id() == progress.id()
            &&& invoked@.unwrap().element() == called@.unwrap().1
        },
    opens_invariants any
{
    let Tracked(site) = release.0;
    let Tracked(started) = release.1;
    let (outcome, called, ticket, invoked) = deliver(progress, ticket, result, pending, runner);
    let tracked refused;
    let returned = match outcome {
        Ok(()) => {
            proof { refused = None; }
            Ok(())
        }
        Err(entry) => {
            let value = entry.value;
            let Tracked(permit) = entry.permit;
            proof { refused = Some(permit); }
            Err(value)
        }
    };
    let tracked receipt = RecordedCall { id: ticket@.element().0, fire: None, site, recheck };
    let (Tracked(decision), _) = progress.finish(ticket, Tracked(receipt), Tracked(Some((started, refused))), Tracked(None));
    let tracked decision = decision.tracked_unwrap();
    (returned, called, Tracked(decision), invoked)
}

#[inline]
#[allow(clippy::too_many_arguments, reason = "each ghost receipt is its own argument")]
pub(super) fn finish_fire<T, C: FnOnce(T)>(
    progress: &Progress,
    ticket: Tracked<Pending>,
    first: bool,
    pending: Option<Entry<T>>,
    Tracked(fire): Tracked<FireTrace>,
    Tracked(site): Tracked<RecordedSite>,
    Tracked(claim): Tracked<FirstClaim>,
    runner: C,
) -> ((result, called, completed, invoked): FireResult<T>)
    requires
        progress.wf(),
        progress.owns(ticket@),
        claim.instance_id() == progress.id(),
        first ==> claim.value() == ticket@.element().0,
        !first ==> pending.is_none(),
        ticket@.callbacks() =~= callback_set(pending),
        fire.valid(progress.key()),
        first == fire.first,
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
        completed@.is_some() == first,
        completed@.is_some() ==> {
            &&& completed@.unwrap().instance_id() == progress.id()
            &&& completed@.unwrap().element() == ticket@.element().0
        },
        !first ==> called@.is_none(),
        invoked@.is_some() == called@.is_some(),
        invoked@.is_some() ==> {
            &&& invoked@.unwrap().instance_id() == progress.id()
            &&& invoked@.unwrap().element() == called@.unwrap().1
        },
    opens_invariants any
{
    let (result, called, ticket, invoked) = deliver(progress, ticket, first, pending, runner);
    let tracked receipt = RecordedCall { id: ticket@.element().0, fire: Some(fire), site, recheck: None };
    let tracked first_claim = if first { Some(claim) } else { None };
    let (_, completed) = progress.finish(ticket, Tracked(receipt), Tracked(None), Tracked(first_claim));
    (result, called, completed, invoked)
}

/// Why a registration took the path it took. A registration that ran at once holds the first
/// fire's claim. A refusal holds the earlier registered callback it found in the slot, or the failed
/// claim of the slot together with an unfired read that followed it.
#[allow(dead_code, reason = "the evidence is erased in native builds")]
pub tracked struct Evidence {
    pub tracked claim: Option<FirstClaim>,
    pub tracked occupant: Option<Placed>,
    pub tracked failed: Option<FailedRead>,
    pub ghost attempt: Option<Event>,
    pub ghost read: Option<Event>,
}

impl Evidence {
    pub open spec fn refusal(self, key: ProtocolKey, ledger: InstanceId, own: nat) -> bool {
        &&& self.occupant.is_some() != self.failed.is_some()
        &&& self.occupant.is_some() ==> {
            &&& self.occupant.unwrap().instance_id() == ledger
            &&& self.occupant.unwrap().element() != own
        }
        &&& self.failed.is_some() ==> self.unfired_after_failed_claim(key)
    }

    pub open spec fn unfired_after_failed_claim(self, key: ProtocolKey) -> bool {
        &&& self.failed.is_some()
        &&& self.attempt.is_some()
        &&& self.read.is_some()
        &&& key.failed(self.failed.unwrap(), self.attempt.unwrap())
        &&& self.read.unwrap().occurred()
        &&& self.read.unwrap().execution() == execution()
        &&& match self.read.unwrap().kind() {
            EventKind::Load { location, source } => location == key.publication.loc() && source <= key.initial,
            _ => false,
        }
    }

    pub open spec fn fired(self, ledger: InstanceId) -> bool {
        &&& self.claim.is_some()
        &&& self.claim.unwrap().instance_id() == ledger
    }
}

} // verus!
