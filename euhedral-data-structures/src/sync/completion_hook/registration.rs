// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

#[cfg(verus_keep_ghost)]
use super::{
    CallState, Phase, ProtocolKey,
    fired::{contents, permitted, writing},
    progress::{RecordedCall, callback_id, callback_set, identity, valid_callback},
};
use super::{
    fired::{Access, FiredFlag},
    progress::{
        Call, Entry, FirstClaim, FirstFireReceipt, MaybeRan, Offer, Pending, Placed, Progress,
        Publication, RegistrationDecision, RegistrationStart, Runs, StartedRegistration,
        Submission, UnsharedMode,
    },
    slot,
};
#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::slot_occupancy::SlotSide;
use crate::sync::claim_cell::{
    ClaimCursor, FailedRead, RecordedSite, ReleaseOwner, ReleaseSite, ReleasedMessage,
};
use crate::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;
#[cfg(verus_keep_ghost)]
use vstd::tokens::UniqueElementToken;

verus! {

type SlotAccess<T> = (ViewSeen, Option<ClaimCursor<Option<Entry<T>>>>);
type RegistrationBeginning<'a, T> = (
    Registration<'a, T>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<Submission>, Tracked<Offer<T>>, Tracked<ReleaseSite>,
    Tracked<RegistrationStart>, Tracked<Evidence>,
);
type PreparedRegistration<T> = (
    Result<(), Entry<T>>, Option<Entry<T>>, Ghost<bool>, Tracked<Pending>, Tracked<RecheckTrace>, Tracked<RecordedSite>,
    Tracked<Option<Placed>>, Tracked<Option<FirstClaim>>,
);
type PreparedFire<T> = (
    bool, Option<Entry<T>>, Tracked<Pending>, Tracked<FireTrace>, Tracked<RecordedSite>, Tracked<FirstClaim>, Tracked<Publication>,
);
type Installed<T> = (Result<(), Entry<T>>, Tracked<Pending>, Tracked<Option<Placed>>);
type Invocation<T> = Ghost<Option<(T, nat)>>;
type FireResult<T> = (
    bool, Invocation<T>, Tracked<Option<FirstFireReceipt>>, Tracked<MaybeRan<T>>, Tracked<Option<Already>>, Tracked<Runs>, Tracked<Publication>, Tracked<ViewSeen>,
);
type FirstFireResult<T> = (
    Hook<T>, bool, Invocation<T>, Tracked<FirstFireReceipt>, Tracked<MaybeRan<T>>, Tracked<Runs>, Tracked<Publication>, Tracked<ViewSeen>,
);
type Registered<T> = (
    Result<(), T>, Invocation<T>, Tracked<RegistrationDecision>, Tracked<MaybeRan<T>>, Tracked<Runs>,
);
type Registering<T> = (
    Result<(), T>, Tracked<RegistrationDecision>, Tracked<Evidence>, Invocation<T>, Tracked<MaybeRan<T>>, Tracked<Runs>,
    Tracked<Offer<T>>,
);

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
    pub open spec fn later_write(self, key: ProtocolKey) -> bool {
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& match self.publication.kind() {
            EventKind::Write { location, timestamp, seq_cst } => {
                &&& location == key.publication.loc()
                &&& seq_cst
                &&& key.initial + 1 < timestamp
            },
            _ => false,
        }
    }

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
pub struct Hook<T> {
    pub(super) fired: FiredFlag,
    pub(super) slot: ClaimCell<Option<Entry<T>>>,
}

impl<T> Hook<T> {
    pub(super) open spec fn unshared_wf(&self) -> bool {
        &&& self.fired.base_wf()
        &&& self.slot.intact()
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

    pub closed spec fn wf(&self) -> bool {
        self.unshared_wf() && self.fired.wf() && self.slot.shared_access()
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.fired.ledger().id()
    }

    pub closed spec fn key(&self) -> ProtocolKey {
        self.fired.ledger().key()
    }

    pub closed spec fn fired_loc(&self) -> CellId {
        self.fired.loc()
    }

    pub closed spec fn fired_initial(&self) -> nat {
        self.fired.initial()
    }

    pub closed spec fn fired_namespace(&self) -> int {
        self.fired.namespace()
    }

    pub closed spec fn slot_namespace(&self) -> int {
        self.slot.namespace()
    }

    pub closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.fired.timestamp(view)
    }

    pub open spec fn published(&self, write: Publication, operation: nat, first: bool) -> bool {
        &&& write.instance_id() == self.id()
        &&& write.key() == operation
        &&& write.value().occurred()
        &&& write.value().execution() == execution()
        &&& match write.value().kind() {
            EventKind::Write { location, timestamp, seq_cst } => {
                &&& location == self.key().publication.loc()
                &&& seq_cst
                &&& if first { timestamp == self.key().initial + 1 } else { self.key().initial + 1 < timestamp }
            },
            _ => false,
        }
    }

    pub open spec fn advances_publication(
        &self,
        write: Publication,
        before: ThreadView,
        after: ThreadView,
    ) -> bool {
        &&& self.timestamp(after).is_some()
        &&& match write.value().kind() {
            EventKind::Write { timestamp, .. } => {
                &&& timestamp <= self.timestamp(after).unwrap()
                &&& self.timestamp(before).is_some() ==> self.timestamp(before).unwrap() < timestamp
            },
            _ => false,
        }
    }

    pub(super) proof fn reveal_wf(&self)
        requires self.wf(),
        ensures
            self.unshared_wf(),
            self.slot.shared_access(),
            self.fired.wf(),
            self.id() == self.fired.ledger().id(),
            self.key() == self.fired.ledger().key(),
            self.fired_loc() == self.fired.loc(),
            self.fired_initial() == self.fired.initial(),
            self.fired_namespace() == self.fired.namespace(),
            self.slot_namespace() == self.slot.namespace(),
    {}

    pub proof fn protocol_key_agrees(&self)
        requires self.wf(),
        ensures
            self.key().initial == self.fired_initial(),
            self.key().publication.loc() == self.fired_loc(),
            forall|view: ThreadView| #[trigger] self.key().timestamp(view) == self.timestamp(view),
    {
        self.fired.protocol_key_agrees();
    }

    pub proof fn first_receipt_matches_claim(
        tracked &self,
        tracked receipt: &FirstFireReceipt,
        tracked claim: &FirstClaim,
    )
        requires
            self.wf(),
            receipt.instance_id() == self.id(),
            claim.instance_id() == self.id(),
        ensures
            claim.value() == receipt.element(),
    {
        self.fired.protocol_key_agrees();
        self.fired.tracked_ledger().first_receipt_matches_claim(receipt, claim);
    }

    #[inline]
    pub const fn new(Ghost(slot_namespace): Ghost<int>) -> (hook: Self)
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
            Tracked(Some(occupancy)), Ghost((|item: Option<Entry<T>>| callback_id(item), false)),
        );
        let fired = FiredFlag::new(&slot, seed, Ghost(slot_namespace + 1));
        Self { fired, slot }
    }

    #[inline]
    pub fn register<C: FnOnce(T)>(&self, offered: T, runner: C)
        -> ((result, decision, evidence, called, invoked, runs, offer): Registering<T>)
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            result.is_err() ==> result.unwrap_err() == offered,
            decision@.instance_id() == self.id(),
            decision@.element().1 == result.is_ok(),
            result.is_err() ==> evidence@.refusal(
                self.key(), self.id(), decision@.element().0,
            ),
            result.is_ok() ==> {
                ||| called@.is_some() && called@.unwrap().0 == offered && called@.unwrap().1 == decision@.element().0
                ||| evidence@.placed_own(self.id(), decision@.element().0)
            },
            result.is_err() && called@.is_some() ==> called@.unwrap().1 != decision@.element().0,
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(self.id(), called@.unwrap().1, called@.unwrap().0)
                &&& evidence@.fired(self.id())
            },
            runs@.instance_id() == self.id(),
            runs@.key() == decision@.element().0,
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
            offer@.names(self.id(), decision@.element().0, offered),
        opens_invariants any
    {
        let Tracked(mut call) = self.fired.progress().open_call();
        let tracked mut access = (ViewSeen::new(), None, None);
        self.register_call(offered, runner, Tracked(&mut call), Tracked(&mut access))
    }

    /// Registration on a thread with a view of the firing write runs the offered callback inline.
    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn register_after<C: FnOnce(T)>(&self, offered: T, runner: C, Tracked(view): Tracked<ViewSeen>)
        -> ((result, decision, evidence, called, invoked, runs, offer): Registering<T>)
        requires
            self.wf(), self.timestamp(view@).is_some(), self.fired_initial() < self.timestamp(view@).unwrap(),
            forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            result.is_ok(),
            decision@.instance_id() == self.id(), decision@.element().1,
            called@ == Some((offered, decision@.element().0)),
            call_ensures(runner, (offered,), ()),
            invoked@.is_some(),
            invoked@.unwrap().instance_id() == self.id(),
            invoked@.unwrap().element() == decision@.element().0,
            invoked@.unwrap().offer.names(self.id(), decision@.element().0, offered),
            evidence@.fired(self.id()),
            runs@.instance_id() == self.id(), runs@.key() == decision@.element().0,
            runs@.value() == Set::empty().insert(decision@.element().0),
            offer@.names(self.id(), decision@.element().0, offered),
        opens_invariants any
    {
        let Tracked(mut call) = self.fired.progress().open_call();
        let tracked mut access = (view, None, None);
        self.register_call(offered, runner, Tracked(&mut call), Tracked(&mut access))
    }

    #[inline]
    pub fn fire<C: FnOnce(T)>(&self, runner: C, Tracked(previous): Tracked<Option<ViewSeen>>)
        -> ((first, called, receipt, invoked, already, runs, publication, observed): FireResult<T>)
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            self.published(publication@, runs@.key(), first),
            self.advances_publication(
                publication@, if previous.is_some() { previous.unwrap()@ } else { ThreadView::empty() }, observed@@,
            ),
            receipt@.is_some() == first,
            receipt@.is_some() ==> receipt@.unwrap().instance_id() == self.id(),
            already@.is_some() == !first,
            already@.is_some() ==> already@.unwrap().holds(self.key(), self.id()),
            !first ==> already@.unwrap().publication == publication@.value(),
            !first ==> already@.unwrap().claim.value() != runs@.key(),
            !first ==> called@.is_none(),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(self.id(), called@.unwrap().1, called@.unwrap().0)
            },
            runs@.instance_id() == self.id(),
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
            receipt@.is_some() ==> receipt@.unwrap().element() == runs@.key(),
        opens_invariants any
    {
        let Tracked(mut call) = self.fired.progress().open_call();
        let tracked initial = if previous.is_some() { previous.tracked_unwrap() } else { ViewSeen::new() };
        self.fire_call(runner, Tracked(&mut call), Tracked(initial))
    }

    /// Does the one operation of a `register`: it is handed an idle right and must give it back done.
    #[inline]
    pub(super) fn register_call<C: FnOnce(T)>(
        &self, offered: T, runner: C, Tracked(call): Tracked<&mut Call>,
        Tracked(access): Tracked<&mut Access<'_, Option<Entry<T>>>>,
    )
        -> ((result, decision, evidence, called, invoked, runs, offer): Registering<T>)
        requires self.unshared_wf(), permitted(&self.fired, &self.slot, *old(access)),  self.fired.ledger().call_is(*old(call), CallState::idle()), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            permitted(&self.fired, &self.slot, *final(access)),
            self.fired.timestamp(old(access).0@).is_some()
                && self.fired.initial() < self.fired.timestamp(old(access).0@).unwrap()
                ==> result.is_ok() && called@ == Some((offered, decision@.element().0)),
            final(access).1.is_some() == old(access).1.is_some(),
            old(access).1.is_some() ==> {
                &&& result.is_ok() == contents(*old(access)).is_none()
                &&& called@.is_none()
                &&& result.is_err() ==> identity(contents(*old(access))).unwrap().1 != decision@.element().0
                &&& identity(contents(*final(access))) == if result.is_ok() {
                    Some((offered, decision@.element().0))
                } else { identity(contents(*old(access))) }
            },
            self.fired.ledger().call_is(*final(call), CallState::done(runs@.key())),
            result.is_err() ==> result.unwrap_err() == offered,
            decision@.instance_id() == self.fired.ledger().id(),
            decision@.element().1 == result.is_ok(),
            result.is_err() ==> evidence@.refusal(
                self.fired.ledger().key(), self.fired.ledger().id(), decision@.element().0,
            ),
            result.is_ok() ==> {
                ||| called@.is_some() && called@.unwrap().0 == offered && called@.unwrap().1 == decision@.element().0
                ||| evidence@.placed_own(self.fired.ledger().id(), decision@.element().0)
            },
            result.is_err() && called@.is_some() ==> called@.unwrap().1 != decision@.element().0,
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.fired.ledger().id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(self.fired.ledger().id(), called@.unwrap().1, called@.unwrap().0)
                &&& evidence@.fired(self.fired.ledger().id())
            },
            runs@.instance_id() == self.fired.ledger().id(),
            runs@.key() == decision@.element().0,
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
            offer@.names(self.fired.ledger().id(), decision@.element().0, offered),
        opens_invariants any
    {
        let mut order = LocalOrder::begin();
        let (decision, view, ticket, submission, Tracked(offer), site, started, Tracked(begun)) =
            begin(&self.fired, &self.slot, &mut order, Tracked(&mut *call), Ghost(offered), Tracked(&mut *access));
        let entry = Entry::new(offered, submission, Tracked(offer.duplicate()));
        let progress = self.fired.progress();
        proof {
            progress.submission_owner_agrees(entry.permit());
            assert(self.slot.valid(Some(entry)));
            assert(self.slot.valid(None));
        }
        let tracked evidence;
        let (result, called, completed, invoked, runs) = match decision {
            Registration::Run => {
                proof { evidence = begun; }
                finish_registration(
                    progress, Tracked(&mut *call), ticket, Ok(()), Some(entry), without_recheck(),
                    (unused_site(site), started, Tracked(&evidence.claim)), runner,
                )
            }
            Registration::Refused => {
                proof { evidence = begun; }
                finish_registration(
                    progress, Tracked(&mut *call), ticket, Err(entry), None, without_recheck(),
                    (unused_site(site), started, Tracked(&evidence.claim)), runner,
                )
            }
            Registration::Held(guard) => {
                let (result, pending, _, ticket, trace, recorded, Tracked(placed), Tracked(fire_claim)) =
                    finish(&self.fired, &self.slot, guard, entry, &mut order, (view, ticket, site), Tracked(&mut *access));
                proof {
                    if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); }
                    evidence = Evidence { claim: fire_claim, occupant: placed, failed: None, attempt: None, read: None };
                }
                finish_registration(
                    progress, Tracked(&mut *call), ticket, result, pending, with_recheck(trace),
                    (recorded, started, Tracked(&evidence.claim)), runner,
                )
            }
        };
        (result, completed, Tracked(evidence), called, invoked, runs, Tracked(offer))
    }

    /// Does the one operation of a `fire`: it is handed an idle right and must give it back done.
    #[inline]
    pub(super) fn fire_call<C: FnOnce(T)>(
        &self, runner: C, Tracked(call): Tracked<&mut Call>, Tracked(initial): Tracked<ViewSeen>,
    ) -> ((first, called, receipt, invoked, already, runs, publication, observed): FireResult<T>)
        requires self.wf(), self.fired.ledger().call_is(*old(call), CallState::idle()), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            self.fired.ledger().call_is(*final(call), CallState::done(runs@.key())),
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            self.fired.ledger().published(publication@, runs@.key(), first),
            self.fired.advances_publication(publication@, initial@, observed@@),
            receipt@.is_some() == first,
            receipt@.is_some() ==> receipt@.unwrap().instance_id() == self.fired.ledger().id(),
            already@.is_some() == !first,
            already@.is_some() ==> already@.unwrap().holds(self.fired.ledger().key(), self.fired.ledger().id()),
            !first ==> already@.unwrap().publication == publication@.value(),
            !first ==> already@.unwrap().claim.value() != runs@.key(),
            !first ==> called@.is_none(),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.fired.ledger().id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(self.fired.ledger().id(), called@.unwrap().1, called@.unwrap().0)
            },
            runs@.instance_id() == self.fired.ledger().id(),
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
            receipt@.is_some() ==> receipt@.unwrap().element() == runs@.key(),
        opens_invariants any
    {
        let mut order = LocalOrder::begin();
        assert(self.slot.valid(None));
        let tracked mut publisher = initial;
        let (first, pending, ticket, trace, recorded, claim, publication) = prepare_fire(
            &self.fired, &self.slot, &mut order, Tracked(&mut *call), Tracked(&mut publisher),
        );
        let progress = self.fired.progress();
        proof { if pending.is_some() { progress.submission_owner_agrees(pending.unwrap().permit()); } }
        finish_fire(
            progress, Tracked(&mut *call), ticket, first, pending, trace, recorded, claim, publication,
            Tracked(publisher), runner,
        )
    }
}

/// A freshly constructed [`Hook`] before sharing, certifying that its initial [`fire_first`](Self::fire_first)
/// wins the first publication with zero runtime overhead.
#[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
#[verifier::reject_recursive_types(T)]
pub struct UnsharedHook<T> {
    #[allow(dead_code, reason = "the ordered slot state is erased")]
    access: Tracked<SlotAccess<T>>,
    hook: Hook<T>,
    #[allow(dead_code, reason = "the unshared mode token is erased")]
    unshared: Tracked<UnsharedMode>,
}

impl<T> UnsharedHook<T> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.hook.unshared_wf()
        &&& self.hook.slot.permits(self.access@.1, self.access@.0@)
        &&& !self.hook.fired.ledger().is_shared()
        &&& self.unshared@.instance_id() == self.hook.fired.ledger().id()
    }

    pub closed spec fn ordered(&self) -> bool {
        self.access@.1.is_some()
    }

    pub closed spec fn pending(&self) -> Option<(T, nat)> {
        identity(self.access@.1.unwrap()@.unwrap().1.unwrap().0@)
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.hook.id()
    }

    pub closed spec fn key(&self) -> ProtocolKey {
        self.hook.key()
    }

    pub closed spec fn fired_loc(&self) -> CellId {
        self.hook.fired_loc()
    }

    pub closed spec fn fired_initial(&self) -> nat {
        self.hook.fired_initial()
    }

    pub closed spec fn fired_namespace(&self) -> int {
        self.hook.fired_namespace()
    }

    pub closed spec fn slot_namespace(&self) -> int {
        self.hook.slot_namespace()
    }

    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub const fn new(Ghost(slot_namespace): Ghost<int>) -> (fresh: Self)
        ensures fresh.wf(), !fresh.ordered(),
    {
        Self::with_access(Ghost(slot_namespace), Ghost(false))
    }

    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub const fn with_access(Ghost(slot_namespace): Ghost<int>, Ghost(ordered): Ghost<bool>) -> (fresh: Self)
        ensures fresh.wf(), fresh.ordered() == ordered, ordered ==> fresh.pending().is_none(),
    {
        let (seed, Tracked(occupancy)) = Progress::seed();
        let ghost owner = seed@.id();
        let ghost predicate = |item: Option<Entry<T>>| valid_callback(owner, item);
        let ghost effect = |item: Option<Entry<T>>, role: Option<ReleaseOwner>| {
            item.is_some() ==> role.is_some() && role.unwrap().is_registration()
        };
        #[allow(unused_mut, reason = "only the ghost cursor moves out")]
        let mut slot = ClaimCell::new_with_predicate(
            None, Ghost(slot_namespace), Ghost(predicate), Ghost(Some(seed@.sites.id())), Ghost(effect),
            Tracked(Some(occupancy)), Ghost((|item: Option<Entry<T>>| callback_id(item), ordered)),
        );
        let tracked access = if ordered {
            let tracked (view, cursor) = slot.take_initial(None);
            (view, Some(cursor))
        } else {
            (ViewSeen::new(), None)
        };
        let (fired, unshared) = FiredFlag::new_unshared(&slot, seed, Ghost(slot_namespace + 1));
        Self { hook: Hook { fired, slot }, unshared, access: Tracked(access) }
    }

    /// Transitions an unshared hook into a shared [`Hook`] with zero runtime instructions.
    #[inline(always)]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn share(self) -> (hook: Hook<T>)
        requires self.wf(),
        ensures
            hook.wf(),
            hook.id() == self.id(),
            hook.key() == self.key(),
            hook.fired_loc() == self.fired_loc(),
            hook.fired_initial() == self.fired_initial(),
            hook.fired_namespace() == self.fired_namespace(),
            hook.slot_namespace() == self.slot_namespace(),
        opens_invariants [self.slot_namespace()]
        no_unwind
    {
        #[allow(unused_mut, reason = "only the ghost cursor moves back")]
        let mut hook = self.hook;
        let tracked credit = create_open_invariant_credit();
        proof {
            let tracked (_, access) = self.access.get();
            if access.is_some() {
                hook.slot.share_access(credit, access.tracked_unwrap());
            }
        }
        let _unshared = self.unshared;
        Hook { fired: hook.fired.share(_unshared), slot: hook.slot }
    }

    /// Registers a callback before sharing the hook.
    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn register_unshared<C: FnOnce(T)>(&self, offered: T, runner: C)
        -> ((result, decision, evidence, called, invoked, runs, offer): Registering<T>)
        requires self.wf(), !self.ordered(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            result.is_err() ==> result.unwrap_err() == offered,
            decision@.instance_id() == self.id(),
            decision@.element().1 == result.is_ok(),
            result.is_err() ==> evidence@.refusal(
                self.key(), self.id(), decision@.element().0,
            ),
            result.is_ok() ==> {
                ||| called@.is_some() && called@.unwrap().0 == offered && called@.unwrap().1 == decision@.element().0
                ||| evidence@.placed_own(self.id(), decision@.element().0)
            },
            result.is_err() && called@.is_some() ==> called@.unwrap().1 != decision@.element().0,
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == self.id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(self.id(), called@.unwrap().1, called@.unwrap().0)
                &&& evidence@.fired(self.id())
            },
            runs@.instance_id() == self.id(),
            runs@.key() == decision@.element().0,
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
            offer@.names(self.id(), decision@.element().0, offered),
        opens_invariants any
    {
        let Tracked(mut call) = self.hook.fired.progress().open_call();
        let tracked mut access = (ViewSeen::new(), None, None);
        self.hook.register_call(offered, runner, Tracked(&mut call), Tracked(&mut access))
    }

    /// While an exclusive owner retains the cursor, registration cannot lose to another claimant.
    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn register_ordered<C: FnOnce(T)>(&mut self, offered: T, runner: C)
        -> ((result, decision, evidence, called, invoked, runs, offer): Registering<T>)
        requires old(self).wf(), old(self).ordered(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            final(self).wf(), final(self).ordered(),
            final(self).key() == old(self).key(), final(self).id() == old(self).id(),
            result.is_ok() == old(self).pending().is_none(),
            result.is_err() ==> result.unwrap_err() == offered,
            final(self).pending() == if result.is_ok() { Some((offered, decision@.element().0)) } else { old(self).pending() },
            decision@.instance_id() == old(self).id(), decision@.element().1 == result.is_ok(),
            offer@.names(old(self).id(), decision@.element().0, offered),
            result.is_err() ==> evidence@.refusal(old(self).key(), old(self).id(), decision@.element().0),
            result.is_err() ==> old(self).pending().unwrap().1 != decision@.element().0,
            called@.is_none(), invoked@.is_none(),
            runs@.instance_id() == old(self).id(), runs@.key() == decision@.element().0, runs@.value().is_empty(),
        opens_invariants any
    {
        let Tracked(mut call) = self.hook.fired.progress().open_call();
        let tracked mut access = (self.access.borrow().0, Some(self.access.borrow_mut().1.tracked_take()), Some(self.unshared.borrow()));
        let result = self.hook.register_call(offered, runner, Tracked(&mut call), Tracked(&mut access));
        proof { *self.access.borrow_mut() = (access.0, access.1); }
        result
    }

    /// Fires a freshly constructed unshared hook, proving this call wins the first publication and
    /// returning the transitioned shared [`Hook`].
    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    #[allow(
        clippy::unnecessary_unwrap,
        reason = "Option::unwrap avoids a Verus guarded enum-move assume"
    )]
    pub fn fire_first<C: FnOnce(T)>(self, runner: C)
        -> ((hook, first, called, receipt, invoked, runs, publication, observed): FirstFireResult<T>)
        requires self.wf(), forall|callback: T| #[trigger] call_requires(runner, (callback,)),
        ensures
            hook.wf(),
            hook.id() == self.id(),
            hook.key() == self.key(),
            hook.fired_loc() == self.fired_loc(),
            hook.fired_initial() == self.fired_initial(),
            hook.fired_namespace() == self.fired_namespace(),
            hook.slot_namespace() == self.slot_namespace(),
            first,
            self.ordered() ==> called@ == self.pending(),
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            hook.published(publication@, runs@.key(), true),
            hook.advances_publication(publication@, ThreadView::empty(), observed@@),
            receipt@.instance_id() == hook.id(),
            receipt@.element() == runs@.key(),
            invoked@.is_some() == called@.is_some(),
            invoked@.is_some() ==> {
                &&& invoked@.unwrap().instance_id() == hook.id()
                &&& invoked@.unwrap().element() == called@.unwrap().1
                &&& invoked@.unwrap().offer.names(hook.id(), called@.unwrap().1, called@.unwrap().0)
            },
            runs@.instance_id() == hook.id(),
            runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
        opens_invariants any
    {
        let mut hook = self.hook;
        let unshared = self.unshared;
        let tracked (before, mut cursor) = self.access.get();
        let tracked mut publisher = before.join(ViewSeen::new());
        proof {
            ThreadView::join_contains(before@, ThreadView::empty());
            hook.slot.preserve_ready(cursor, before@, publisher@);
            if hook.fired.timestamp(ThreadView::empty()).is_some() {
                hook.fired.timestamp_monotone(ThreadView::empty(), publisher@);
            }
        }
        let (first, called, Tracked(completed), invoked, runs, write, observed) = {
            let Tracked(mut call) = hook.fired.progress().open_call();
            let mut order = LocalOrder::begin();
            assert(hook.slot.valid(None));
            let (claim, publication, _attempted, Tracked(failed), view, pending, recorded, first_claim) =
                hook.fired.publish_first_and_claim(&hook.slot, &mut order, Tracked(&mut call), Tracked(&mut publisher), unshared, Tracked(&mut cursor));
            let tracked drained;
            #[allow(clippy::unnecessary_unwrap)]
            let (callback, pending) = if claim.is_some() {
                let guard = claim.unwrap();
                let (callback, _write, Tracked(message), pending) = take_after_fire(
                    &hook.fired, guard, &mut order, view, Ghost(ReleaseOwner::drain(pending@.element().0)),
                    hook.fired.progress(), pending,
                );
                proof { drained = Some(DrainRelease { write: _write@, message }); }
                (callback, pending)
            } else {
                proof { drained = None; }
                (None, pending)
            };
            let ghost phase = if callback.is_some() { Phase::Invoking } else { Phase::Returning };
            let pending = hook.fired.progress().advance(pending, Ghost(phase));
            proof {
                hook.fired.protocol_key_agrees();
                if failed.is_some() {
                    hook.slot.failure_witness_identity(failed.unwrap(), _attempted@);
                }
                if drained.is_some() {
                    let release = drained.unwrap();
                    hook.slot.release_witness_identity(release.message, release.write);
                    assert(hook.fired.ledger().key().timestamp(release.message.element().view)
                        == hook.fired.timestamp(release.message.element().view));
                }
                if callback.is_some() {
                    hook.fired.ledger().submission_owner_agrees(callback.unwrap().permit());
                }
            }
            let tracked trace = FireTrace {
                publication: publication@.value(), first: true, claim: Some(_attempted@), failed, drained,
            };
            let (first, called, completed, invoked, _, runs, write, observed) = finish_fire(
                hook.fired.progress(), Tracked(&mut call), pending, true, callback, Tracked(trace),
                recorded, first_claim, publication, Tracked(publisher), runner,
            );
            (first, called, completed, invoked, runs, write, observed)
        };
        let tracked credit = create_open_invariant_credit();
        proof {
            if cursor.is_some() {
                hook.slot.share_access(credit, cursor.tracked_unwrap());
            }
        }
        (hook, first, called, Tracked(completed.tracked_unwrap()), invoked, runs, write, observed)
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
    Tracked(call): Tracked<&mut Call>,
    Ghost(offered): Ghost<T>,
    Tracked(access): Tracked<&mut Access<'_, Option<Entry<T>>>>,
) -> ((decision, view, ticket, submission, offer, site, started, evidence): RegistrationBeginning<'a, T>)
    requires
        fired.ledger().call_is(*old(call), CallState::idle()),
        fired.base_wf(),
        slot.intact(), permitted(fired, slot, *old(access)),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        fired.ledger().key().names(slot),
    ensures
        final(access).1.is_some() == old(access).1.is_some(),
        old(access).1.is_some() ==> decision is Held,
        fired.timestamp(old(access).0@).is_some() && fired.initial() < fired.timestamp(old(access).0@).unwrap()
            ==> decision is Run,
        match decision {
            Registration::Held(guard) => {
                &&& writing(fired, slot, *final(access), guard.claim_timestamp())
                &&& old(access).1.is_some() ==> *guard.payload_value() == contents(*old(access))
            },
            _ => permitted(fired, slot, *final(access)),
        },
        fired.ledger().call_is(*final(call), CallState::busy(ticket@.element().0)),
        fired.ledger().owns(ticket@),
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        offer@.names(fired.ledger().id(), submission@.element(), offered),
        ticket@.callbacks() == Set::empty().insert(submission@.element()),
        ticket@.ran().is_empty(),
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
        started@.instance_id() == fired.ledger().id(),
        started@.element() == ticket@.element().0,
        ticket@.visit@.is_some() == !(decision is Held),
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
    let (ticket, submission, offer, site, started) = start_registration(fired, Tracked(call), Ghost(offered));
    let tracked mut view = access.0;
    let (already, _, _, Tracked(fire_claim)) = fired.recheck(order, Tracked(&mut view));
    proof {
        fired.protocol_key_agrees();
        slot.preserve_ready(access.1, access.0@, view@);
        if already && access.1.is_some() {
            fired.tracked_ledger().unshared_excludes_first_claim(access.2.tracked_unwrap(), fire_claim.tracked_borrow());
        }
    }
    if already {
        let ticket = fired.progress().advance(ticket, Ghost(Phase::Invoking));
        let tracked evidence = Evidence { claim: fire_claim, occupant: None, failed: None, attempt: None, read: None };
        return (Registration::Run, Tracked(view), ticket, submission, offer, site, started, Tracked(evidence));
    }
    let Tracked(mut ticket) = ticket;
    let ghost entered = ticket;
    proof {
        fired.protocol_key_agrees();
        fired.ledger().visit_custody(entered, entered.visit);
    }
    let (claim, Ghost(attempt), Tracked(claimed_by), Tracked(failed)) =
        slot.try_claim_visiting(order, Tracked(&mut view), Tracked(&mut ticket.visit), Tracked(&mut access.1), Tracked(None));
    proof { fired.ledger().visit_custody(entered, ticket.visit); }
    if let Some(guard) = claim {
        let tracked evidence = Evidence { claim: None, occupant: None, failed: None, attempt: None, read: None };
        return (Registration::Held(guard), Tracked(view), Tracked(ticket), submission, offer, site, started, Tracked(evidence));
    }
    let (already, Ghost(read), Tracked(read_by), Tracked(fire_claim)) = fired.recheck(order, Tracked(&mut view));
    if already {
        let ticket = fired.progress().advance(Tracked(ticket), Ghost(Phase::Invoking));
        let tracked evidence = Evidence { claim: fire_claim, occupant: None, failed: None, attempt: None, read: None };
        (Registration::Run, Tracked(view), ticket, submission, offer, site, started, Tracked(evidence))
    } else {
        let ticket = fired.progress().advance(Tracked(ticket), Ghost(Phase::Returning));
        proof {
            fired.protocol_key_agrees();
            slot.failure_witness_identity(failed.unwrap(), attempt);
            claimed_by.agrees(read_by);
        }
        let tracked evidence = Evidence {
            claim: None, occupant: None, failed, attempt: Some(attempt), read: Some(read),
        };
        (Registration::Refused, Tracked(view), ticket, submission, offer, site, started, Tracked(evidence))
    }
}

#[inline]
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
        progress.base_wf(), progress.owns(ticket@), ticket@.callbacks().contains(offered.permit().element()),
    ensures
        final(guard).active(), final(guard).ready(view@), final(guard).custody_matches(),
        final(guard).cell() == old(guard).cell(),
        final(guard).claim_view() == old(guard).claim_view(),
        final(guard).claim_timestamp() == old(guard).claim_timestamp(),
        final(guard).cell().valid(*final(guard).payload_value()),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        match result {
            Ok(()) => {
                &&& old(guard).payload_value().is_none() && *final(guard).payload_value() == Some(offered)
                &&& pending@.callbacks() == ticket@.callbacks().remove(offered.permit().element())
                &&& pending@.ran() == ticket@.ran()
                &&& pending@.visit == ticket@.visit
                &&& occupant@.is_some()
                &&& occupant@.unwrap().instance_id() == progress.id()
                &&& occupant@.unwrap().element() == offered.permit().element()
            },
            Err(refused) => {
                &&& refused == offered && *old(guard).payload_value() == *final(guard).payload_value()
                &&& pending@.callbacks() == ticket@.callbacks()
                &&& pending@.ran() == ticket@.ran()
                &&& pending@.visit == ticket@.visit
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
    let ticket = match &result {
        Err(_) => {
            let Tracked(seen) = progress.observe_occupied(Tracked(ticket.borrow()), guard.tracker());
            proof { occupant = Some(seen); }
            progress.place(ticket, guard.tracker(), Ghost(placed))
        }
        Ok(_) => {
            let ticket = progress.place(ticket, guard.tracker(), Ghost(placed));
            let Tracked(seen) = progress.observe_occupied(Tracked(ticket.borrow()), guard.tracker());
            proof { occupant = Some(seen); }
            ticket
        }
    };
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
        progress.base_wf(), progress.owns(ticket@), guard.cell().valid_release(None, Some(owner)),
    ensures
        taken == *guard.payload_value(),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        pending@.callbacks() =~= ticket@.callbacks().union(callback_set(taken)),
        pending@.ran() == ticket@.ran(),
        pending@.visit@.is_some(),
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
    let Tracked(mut pending) = progress.take(ticket, guard.tracker());
    assert(*guard.payload_value() == None);
    let ghost holding = pending;
    let (write, message) = guard.release_with_view(order, Tracked(view), Ghost(owner), Tracked(&mut pending.visit));
    proof { progress.visit_custody(holding, pending.visit); }
    (taken, write, message, Tracked(pending))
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
        progress.base_wf(), progress.owns(ticket@),
        guard.cell().valid_release(None, Some(owner)),
        _fired.timestamp(guard.claim_view()).is_some(),
        _fired.initial() < _fired.timestamp(guard.claim_view()).unwrap(),
    ensures
        taken == *guard.payload_value(),
        progress.owns(pending@), pending@.element() == ticket@.element(),
        pending@.callbacks() =~= ticket@.callbacks().union(callback_set(taken)),
        pending@.ran() == ticket@.ran(),
        pending@.visit@.is_some(),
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
    Tracked(call): Tracked<&mut Call>,
    publisher: Tracked<&mut ViewSeen>,
) -> ((first, callback, pending, trace, recorded, claim, publication): PreparedFire<T>)
    requires fired.wf(), fired.ledger().call_is(*old(call), CallState::idle()), slot.intact(), slot.shared_access(), fired.ledger().key().names(slot), slot.valid(None),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] slot.payload_identity(item) == callback_id(item),
        forall|operation: nat| #[trigger] slot.valid_release(None, Some(ReleaseOwner::drain(operation))),
    ensures
        fired.ledger().call_is(*final(call), CallState::busy(pending@.element().0)),
        fired.ledger().owns(pending@),
        pending@.element().1 == if callback.is_some() { Phase::Invoking } else { Phase::Returning },
        !first ==> callback.is_none(),
        slot.valid(callback),
        pending@.callbacks() =~= callback_set(callback),
        pending@.ran().is_empty(),
        pending@.visit@.is_some(),
        first == trace@.first,
        recorded@.instance_id() == fired.ledger().registry(),
        recorded@.element() == (pending@.element().0, None),
        trace@.valid(fired.ledger().key()),
        claim@.instance_id() == fired.ledger().id(),
        (claim@.value() == pending@.element().0) == first,
        fired.ledger().published(publication@, pending@.element().0, first),
        fired.advances_publication(publication@, old(publisher@)@, final(publisher@)@),
        trace@.publication == publication@.value(),
        !first ==> trace@.later_write(fired.ledger().key()),
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (already, claim, publication, _attempted, Tracked(failed), view, pending, recorded, first_claim) = fired.publish_and_claim(slot, order, Tracked(call), publisher);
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
    let tracked trace = FireTrace { publication: publication@.value(), first: !already, claim: _attempted@, failed, drained };
    (!already, callback, pending, Tracked(trace), recorded, first_claim, publication)
}

#[inline]
pub(super) fn start_registration<T>(fired: &FiredFlag, Tracked(call): Tracked<&mut Call>, Ghost(offered): Ghost<T>)
    -> ((ticket, submission, offer, site, started): StartedRegistration<T>)
    requires fired.base_wf(), fired.ledger().call_is(*old(call), CallState::idle()),
    ensures
        fired.ledger().call_is(*final(call), CallState::busy(ticket@.element().0)),
        fired.ledger().owns(ticket@),
        ticket@.element().1 == Phase::Registering,
        fired.ledger().owns_submission(submission@),
        submission@.element() == ticket@.element().0,
        offer@.names(fired.ledger().id(), submission@.element(), offered),
        ticket@.callbacks() == Set::empty().insert(submission@.element()),
        ticket@.ran().is_empty(),
        ticket@.visit@.is_some(),
        site@.wf(),
        site@.instance.id() == fired.ledger().registry(),
        site@.site.element() == ticket@.element().0,
        started@.instance_id() == fired.ledger().id(),
        started@.element() == ticket@.element().0,
    opens_invariants [fired.namespace()]
    no_unwind
{
    fired.progress().begin_registration(Tracked(call), Ghost(offered))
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
    (view, ticket, site): (Tracked<ViewSeen>, Tracked<Pending>, Tracked<ReleaseSite>),
    Tracked(access): Tracked<&mut Access<'_, Option<Entry<T>>>>,
) -> ((result, callback, rechecked, pending, trace, recorded, placed, fire_claim): PreparedRegistration<T>)
    requires
        fired.base_wf(),
        slot.intact(), writing(fired, slot, *old(access), guard.claim_timestamp()),
        fired.ledger().key().names(slot),
        guard.active(), guard.custody_matches(),
        slot.occupant_owner() == Some(fired.ledger().occupant_owner()),
        forall|item: Option<Entry<T>>| #[trigger] slot.payload_identity(item) == callback_id(item),
        ticket@.callbacks() == Set::empty().insert(offered.permit().element()),
        ticket@.ran().is_empty(),
        guard.cell() == slot,
        guard.ready(view@@),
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
        permitted(fired, slot, *final(access)),
        final(access).1.is_some() == old(access).1.is_some(),
        old(access).1.is_some() ==> {
            &&& result.is_ok() == guard.payload_value().is_none()
            &&& callback.is_none()
            &&& result.is_err() ==> identity(*guard.payload_value()).unwrap().1 != offered.permit().element()
            &&& contents(*final(access)) == if result.is_ok() { Some(offered) } else { *guard.payload_value() }
        },
        result.is_err() ==> result == Err(offered),
        slot.valid(callback),
        pending@.callbacks() =~= callback_set(callback).union(if result.is_err() {
            Set::empty().insert(offered.permit().element())
        } else {
            Set::empty()
        }),
        pending@.ran().is_empty(),
        pending@.visit@.is_some(),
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
        placed@.is_some(),
        placed@.unwrap().instance_id() == fired.ledger().id(),
        result.is_err() ==> placed@.unwrap().element() != offered.permit().element(),
        result.is_ok() ==> placed@.unwrap().element() == offered.permit().element(),
        callback.is_some() ==> {
            &&& fire_claim@.is_some()
            &&& fire_claim@.unwrap().instance_id() == fired.ledger().id()
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let (result, ticket, occupant) = install(&mut guard, offered, view, fired.progress(), ticket);
    let ticket = fired.progress().advance(ticket, Ghost(Phase::Rechecking));
    let (_rechecked, claim, _unlock, _fence, _read, _retry, Tracked(failed), view, ticket, Tracked(unlocked), recorded, Tracked(fire_claim)) =
        fired.recheck_and_retry(slot, guard, order, view, (ticket, site), Tracked(access));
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
    (result, callback, Ghost(_rechecked), ticket, Tracked(trace), recorded, occupant, Tracked(fire_claim))
}

#[inline]
#[allow(dead_code, reason = "used by the test-only native entry")]
pub(super) fn claim_ref(_claim: &Tracked<Option<FirstClaim>>) -> (shared: Tracked<&Option<FirstClaim>>)
    ensures *shared@ == _claim@,
    opens_invariants none
    no_unwind
{
    Tracked(_claim.borrow())
}

#[inline]
#[allow(dead_code, reason = "used by the test-only native entry")]
pub(super) fn lend_call(_call: &mut Tracked<Call>) -> (lent: Tracked<&mut Call>)
    ensures *lent@ == old(_call)@, *final(lent@) == final(_call)@,
    opens_invariants none
    no_unwind
{
    Tracked(_call.borrow_mut())
}

#[inline]
#[allow(dead_code, reason = "used by the test-only native entry")]
pub(super) fn ghost_of<T>(_value: &T) -> (value: Ghost<T>)
    ensures value@ == *_value,
    opens_invariants none
    no_unwind
{
    Ghost(*_value)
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
#[allow(clippy::too_many_arguments, reason = "each ghost receipt is its own argument")]
pub(super) fn finish_registration<T, C: FnOnce(T)>(
    progress: &Progress,
    Tracked(call): Tracked<&mut Call>,
    ticket: Tracked<Pending>,
    result: Result<(), Entry<T>>,
    pending: Option<Entry<T>>,
    Tracked(recheck): Tracked<Option<RecheckTrace>>,
    release: (Tracked<RecordedSite>, Tracked<RegistrationStart>, Tracked<&Option<FirstClaim>>),
    runner: C,
) -> ((returned, called, decision, invoked, runs): Registered<T>)
    requires
        progress.base_wf(),
        progress.owns(ticket@),
        ticket@.visit@.is_some(),
        progress.call_is(*old(call), CallState::busy(ticket@.element().0)),
        release.1@.instance_id() == progress.id(),
        release.1@.element() == ticket@.element().0,
        ticket@.callbacks() =~= callback_set(pending).union(if result.is_err() {
            Set::empty().insert(result.unwrap_err().permit().element())
        } else { Set::empty() }),
        ticket@.ran().is_empty(),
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
        valid_callback(progress.id(), pending),
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(runner, (pending.unwrap().value(),))
            &&& (*release.2@).is_some()
            &&& (*release.2@).unwrap().instance_id() == progress.id()
        },
    ensures
        progress.call_is(*final(call), CallState::done(runs@.key())),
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
            &&& invoked@.unwrap().offer.names(progress.id(), called@.unwrap().1, called@.unwrap().0)
        },
        runs@.instance_id() == progress.id(),
        runs@.key() == ticket@.element().0,
        runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
    opens_invariants any
{
    let Tracked(site) = release.0;
    let Tracked(started) = release.1;
    let Tracked(claim) = release.2;
    let (outcome, called, ticket, invoked) = progress.deliver(ticket, result, pending, Tracked(claim), runner);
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
    let (Tracked(decision), _, runs) = progress.finish(Tracked(call), ticket, Tracked(receipt), Tracked(None), Tracked(Some((started, refused))), Tracked(None));
    let tracked decision = decision.tracked_unwrap();
    (returned, called, Tracked(decision), invoked, runs)
}

#[inline]
#[allow(clippy::too_many_arguments, reason = "each ghost receipt is its own argument")]
pub(super) fn finish_fire<T, C: FnOnce(T)>(
    progress: &Progress,
    Tracked(call): Tracked<&mut Call>,
    ticket: Tracked<Pending>,
    first: bool,
    pending: Option<Entry<T>>,
    Tracked(fire): Tracked<FireTrace>,
    Tracked(site): Tracked<RecordedSite>,
    Tracked(claim): Tracked<FirstClaim>,
    publication: Tracked<Publication>,
    publisher: Tracked<ViewSeen>,
    runner: C,
) -> ((result, called, completed, invoked, already, runs, write, observed): FireResult<T>)
    requires
        progress.wf(),
        progress.owns(ticket@),
        ticket@.visit@.is_some(),
        progress.call_is(*old(call), CallState::busy(ticket@.element().0)),
        claim.instance_id() == progress.id(),
        (claim.value() == ticket@.element().0) == first,
        progress.published(publication@, ticket@.element().0, first),
        fire.publication == publication@.value(),
        !first ==> pending.is_none() && fire.later_write(progress.key()),
        ticket@.callbacks() =~= callback_set(pending),
        ticket@.ran().is_empty(),
        fire.valid(progress.key()),
        first == fire.first,
        site.instance_id() == progress.registry(),
        site.element() == (ticket@.element().0, None),
        ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
        valid_callback(progress.id(), pending),
        pending.is_some() ==> {
            &&& progress.owns_submission(pending.unwrap().permit())
            &&& call_requires(runner, (pending.unwrap().value(),))
        },
    ensures
        progress.call_is(*final(call), CallState::done(runs@.key())),
        result == first,
        runs@.key() == ticket@.element().0,
        progress.published(write@, runs@.key(), result),
        write@ == publication@,
        observed@ == publisher@,
        write@.value() == fire.publication,
        !result ==> already@.unwrap().publication == write@.value(),
        !result ==> already@.unwrap().claim.value() != runs@.key(),
        called@ == identity(pending),
        called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
        completed@.is_some() == first,
        completed@.is_some() ==> {
            &&& completed@.unwrap().instance_id() == progress.id()
            &&& completed@.unwrap().element() == ticket@.element().0
        },
        already@.is_some() == !first,
        already@.is_some() ==> already@.unwrap().holds(progress.key(), progress.id()),
        !first ==> called@.is_none(),
        invoked@.is_some() == called@.is_some(),
        invoked@.is_some() ==> {
            &&& invoked@.unwrap().instance_id() == progress.id()
            &&& invoked@.unwrap().element() == called@.unwrap().1
            &&& invoked@.unwrap().offer.names(progress.id(), called@.unwrap().1, called@.unwrap().0)
        },
        runs@.instance_id() == progress.id(),
        runs@.value() == if called@.is_some() { Set::empty().insert(called@.unwrap().1) } else { Set::empty() },
        completed@.is_some() ==> completed@.unwrap().element() == runs@.key(),
    opens_invariants any
{
    let tracked shown = Some(claim);
    let (result, called, ticket, invoked) = progress.deliver(ticket, first, pending, Tracked(&shown), runner);
    let tracked receipt = RecordedCall { id: ticket@.element().0, fire: Some(fire), site, recheck: None };
    let tracked first_claim;
    let tracked already;
    proof {
        if first {
            first_claim = shown;
            already = None;
        } else {
            first_claim = None;
            already = Some(Already { claim: shown.tracked_unwrap(), publication: publication@.value() });
        }
    }
    let (_, completed, runs) = progress.finish(Tracked(call), ticket, Tracked(receipt), Tracked(Some(publication.borrow())), Tracked(None), Tracked(first_claim));
    (result, called, completed, invoked, Tracked(already), runs, publication, publisher)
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
        &&& sequenced_before(self.attempt.unwrap(), self.read.unwrap())
        &&& self.read.unwrap().occurred()
        &&& self.read.unwrap().execution() == execution()
        &&& match self.read.unwrap().kind() {
            EventKind::Load { location, source } => location == key.publication.loc() && source <= key.initial,
            _ => false,
        }
    }

    pub open spec fn placed_own(self, ledger: InstanceId, own: nat) -> bool {
        &&& self.occupant.is_some()
        &&& self.occupant.unwrap().instance_id() == ledger
        &&& self.occupant.unwrap().element() == own
    }

    pub open spec fn fired(self, ledger: InstanceId) -> bool {
        &&& self.claim.is_some()
        &&& self.claim.unwrap().instance_id() == ledger
    }
}

/// What a call that found the hook already fired holds: the first fire's claim and the later
/// publication write that it read.
#[allow(dead_code, reason = "the evidence is erased in native builds")]
pub tracked struct Already {
    pub tracked claim: FirstClaim,
    pub ghost publication: Event,
}

impl Already {
    pub open spec fn holds(self, key: ProtocolKey, ledger: InstanceId) -> bool {
        &&& self.claim.instance_id() == ledger
        &&& self.publication.occurred()
        &&& self.publication.execution() == execution()
        &&& match self.publication.kind() {
            EventKind::Write { location, timestamp, seq_cst } => {
                &&& location == key.publication.loc()
                &&& seq_cst
                &&& key.initial + 1 < timestamp
            },
            _ => false,
        }
    }
}

} // verus!
