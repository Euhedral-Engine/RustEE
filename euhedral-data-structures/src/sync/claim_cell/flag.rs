// verus: proven
//! Acquires and returns the exclusive token at the native claim flag.

use super::IsThread;
#[cfg(verus_keep_ghost)]
use super::ownership::{
    ClaimOwnership, ReleaseData, append_message, claim_history, initialized, ordered_messages,
    released_claim, successful_claim,
};
#[cfg(verus_keep_ghost)]
use super::slot_occupancy::SlotSide;
use super::{SlotToken, Visit};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::EventKind;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

use super::{
    ClaimToken, FailedRead, FlagInvariant, FlagRead, Instance, PayloadPointsTo, RecordedSite,
    ReleaseOwner, ReleaseSite, ReleasedMessage, SharedMode, UnsharedMode,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewAt;

verus! {

/// A free cursor records the actual storage and the thread view that published it.
/// The successful claim consumes that state until the guard returns the value.
/// Sharing relinquishes the right to exclude another successful claim.
type PayloadState<T> = Option<(nat, Option<(Ghost<T>, ThreadView)>)>;
pub type ClaimCursor<T> = GhostVar<PayloadState<T>>;
#[allow(dead_code, reason = "the payload authority is erased in native builds")]
pub(super) type PayloadAuthority<T> = GhostVarAuth<PayloadState<T>>;
pub type ViewPredicate<T> = spec_fn(T, ThreadView) -> bool;
pub(super) type PayloadPolicy<T> = (spec_fn(T) -> bool, ViewPredicate<T>);
pub(super) type AccessPolicy<T> = (spec_fn(T) -> Option<nat>, bool);
type Access<T> = (ViewSeen, ClaimCursor<T>);

pub type ReleaseValue<T> = GhostVar<Ghost<T>>;
#[allow(dead_code, reason = "the release value is erased in native builds")]
pub(super) type ValueAuthority<T> = GhostVarAuth<Ghost<T>>;
pub type Previous<'a, T> = Option<(&'a ReleasedMessage, &'a ReleaseValue<T>)>;
pub(super) type FlagRelease<T> = (
    Ghost<Event>, Tracked<IsThread>, Tracked<ReleasedMessage>,
    Tracked<Option<RecordedSite>>, Tracked<ReleaseValue<T>>,
);

type ClaimResult<T> = (
    bool,
    Tracked<Option<(ClaimToken, PayloadPointsTo<T>)>>,
    Ghost<Event>,
    Tracked<IsThread>,
    Tracked<Option<FailedRead>>,
    Tracked<Option<SlotToken>>,
);

#[allow(dead_code, reason = "used by UnsharedClaimCell in Verus builds")]
type InitialClaimResult<T> = (
    Tracked<(ClaimToken, PayloadPointsTo<T>)>,
    Ghost<Event>,
    Tracked<IsThread>,
    Tracked<SharedMode>,
);

#[allow(dead_code, reason = "the retained history is used only by verified callers")]
pub(super) tracked struct Suspended {
    point: AtomicPointsTo<bool>,
    current: super::FlagCurrent,
    namespace: Ghost<int>,
    payload_id: Ghost<CellId>,
}

#[verifier::reject_recursive_types(T)]
pub(super) struct ClaimFlag<T> {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    instance: Tracked<Instance>,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    inv: Tracked<Option<FlagInvariant<T>>>,
    #[allow(dead_code, reason = "an exclusive borrow keeps the flag history out of the invariant")]
    suspended: Tracked<Option<Suspended>>,
    #[allow(dead_code, reason = "the last exclusive edit reaches every borrower of this cell")]
    base: Tracked<ViewSeen>,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    shared: Tracked<Option<SharedMode>>,
    #[allow(dead_code, reason = "the caller can take or share this erased permission")]
    access: Tracked<Option<Access<T>>>,
}

impl<T> ClaimFlag<T> {
    pub closed spec fn base_wf(&self) -> bool {
        &&& self.inv@.is_some()
        &&& self.suspended@.is_none()
        &&& self.inv@.unwrap().constant().9.0 == self.base@@
        &&& self.inv@.unwrap().constant().0 == self.loc()
        &&& self.inv@.unwrap().constant().1 == self.instance@.id()
        &&& self.instance@.atomic().loc() == self.loc()
    }

    pub closed spec fn is_shared(&self) -> bool {
        self.shared@.is_some() && self.shared@.unwrap().instance_id() == self.instance@.id()
    }

    pub open spec fn wf(&self) -> bool {
        self.base_wf() && self.is_shared()
    }

    pub closed spec fn local_edit(&self) -> nat {
        self.inv@.unwrap().constant().9.1
    }

    pub open spec fn follows(&self, write: Previous<'_, T>, view: ThreadView) -> bool {
        write.is_some() ==> {
            let (message, value) = write.unwrap();
            &&& message.instance_id() == self.proof_instance()
            &&& message.element().payload == value.id()
            &&& self.local_edit() < message.element().stamp
            &&& self.timestamp(view).is_some()
            &&& message.element().stamp <= self.timestamp(view).unwrap()
        }
    }

    pub closed spec fn cursor_id(&self) -> Loc {
        self.inv@.unwrap().constant().8
    }

    pub closed spec fn shared_access(&self) -> bool {
        &&& self.access@.is_some()
        &&& self.access@.unwrap().1.id() == self.cursor_id()
        &&& self.access@.unwrap().1@.is_none()
    }

    pub open spec fn ready(&self, cursor: ClaimCursor<T>, view: ThreadView) -> bool {
        &&& cursor.id() == self.cursor_id()
        &&& cursor@.is_some()
        &&& cursor@.unwrap().1.is_some()
        &&& view.contains(cursor@.unwrap().1.unwrap().1)
        &&& self.timestamp(view).is_some()
        &&& self.timestamp(view).unwrap() >= cursor@.unwrap().0
    }

    pub open spec fn permits(&self, cursor: Option<ClaimCursor<T>>, view: ThreadView) -> bool {
        if cursor.is_some() { self.ready(cursor.unwrap(), view) } else { self.shared_access() }
    }

    pub open spec fn returning(&self, cursor: Option<ClaimCursor<T>>, claim: nat) -> bool {
        cursor.is_some() ==> cursor.unwrap().id() == self.cursor_id()
            && cursor.unwrap()@ == Some((claim, None))
    }

    pub closed spec fn initial(&self, value: T) -> bool {
        &&& self.access@.is_some()
        &&& self.ready(self.access@.unwrap().1, self.access@.unwrap().0@)
        &&& self.access@.unwrap().1@.unwrap().1.unwrap().0@ == value
    }

    pub(super) proof fn take_initial(tracked &mut self, value: T) -> (tracked access: Access<T>)
        requires old(self).wf(), old(self).initial(value),
        ensures
            final(self).wf(),
            final(self).cursor_id() == old(self).cursor_id(),
            final(self).local_edit() == old(self).local_edit(),
            final(self).loc() == old(self).loc(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).namespace() == old(self).namespace(),
            final(self).payload() == old(self).payload(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|value: T| #[trigger] final(self).payload_identity(value) == old(self).payload_identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] final(self).valid_release(value, owner) == old(self).valid_release(value, owner),
            forall|value: T| #[trigger] final(self).valid(value) == old(self).valid(value),
            forall|v: ThreadView| #[trigger] final(self).timestamp(v) == old(self).timestamp(v),
            final(self).ready(access.1, access.0@),
            access.1@.unwrap().1.unwrap().0@ == value,
    {
        self.access.borrow_mut().tracked_take()
    }

    pub(super) proof fn share_access(tracked &mut self, tracked credit: OpenInvariantCredit, tracked cursor: ClaimCursor<T>)
        requires old(self).wf(), cursor.id() == old(self).cursor_id(),
        ensures
            final(self).wf(),
            final(self).cursor_id() == old(self).cursor_id(),
            final(self).local_edit() == old(self).local_edit(),
            final(self).loc() == old(self).loc(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).namespace() == old(self).namespace(),
            final(self).payload() == old(self).payload(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|value: T| #[trigger] final(self).payload_identity(value) == old(self).payload_identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] final(self).valid_release(value, owner) == old(self).valid_release(value, owner),
            forall|value: T| #[trigger] final(self).valid(value) == old(self).valid(value),
            forall|v: ThreadView| #[trigger] final(self).timestamp(v) == old(self).timestamp(v),
            final(self).shared_access(),
        opens_invariants [old(self).namespace()]
    {
        let tracked mut right = cursor;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().tracked_borrow().inner() => state => {
            state.1.1.1.1.0.update(&mut right, None);
        });
        *self.access.borrow_mut() = Some((ViewSeen::new(), right));
    }

    /// Taking the storage out suspends all atomic claims until its owner lends it again.
    pub(super) closed spec fn suspended(&self, id: CellId) -> bool {
        &&& self.inv@.is_none()
        &&& self.suspended@.is_some()
        &&& self.is_shared()
        &&& self.instance@.atomic().loc() == self.loc()
        &&& {
            let state = self.suspended@.unwrap();
            let current = state.current.value();
            &&& state.payload_id@ == id
            &&& state.point.loc() == self.loc()
            &&& state.current.instance_id() == self.proof_instance()
            &&& current.3 == state.point.hist()
            &&& !current.1
            &&& current.4.is_some() ==> !current.4.unwrap().owner.is_registration()
            &&& claim_history(state.point.hist(), (current.0, current.1))
            &&& state.point.hist().get_thread_view(current.0) == Some(current.2)
            &&& ordered_messages(state.point.hist())
            &&& self.timestamp(self.base@@).is_some()
            &&& self.timestamp(self.base@@).unwrap() >= current.0
        }
    }

    pub(super) proof fn suspend(
        tracked &mut self,
        tracked cursor: ClaimCursor<T>,
        tracked seen: ViewSeen,
    ) -> (tracked permission: PayloadPointsTo<T>)
        requires
            old(self).wf(), old(self).occupant_owner().is_none(), old(self).registry().is_none(),
            old(self).ready(cursor, seen@),
        ensures
            final(self).suspended(old(self).payload()),
            final(self).loc() == old(self).loc(),
            final(self).proof_instance() == old(self).proof_instance(),
            permission.id() == old(self).payload(),
            *permission.value() == cursor@.unwrap().1.unwrap().0@,
        opens_invariants [old(self).namespace()]
    {
        broadcast use group_view_history;
        let ghost namespace = self.namespace();
        let ghost payload_id = self.payload();
        let tracked inv = self.inv.borrow_mut().tracked_take();
        let tracked (point, (current, ((stored, _), (_, (authority, _))))) = inv.into_inner();
        authority.agree(&cursor);
        let tracked permission = stored.tracked_unwrap().into_inner(seen);
        *self.base.borrow_mut() = seen;
        *self.suspended.borrow_mut() = Some(Suspended {
            point, current, namespace: Ghost(namespace), payload_id: Ghost(payload_id),
        });
        permission
    }

    /// Exclusive edits need no flag writes. The next borrower also observes the
    /// Rust handoff that ended exclusive access, even before its first claim.
    pub(super) proof fn resume(tracked &mut self, tracked permission: PayloadPointsTo<T>)
        requires old(self).suspended(permission.id()),
        ensures
            final(self).wf(),
            final(self).payload() == permission.id(),
            final(self).loc() == old(self).loc(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).occupant_owner().is_none(),
            final(self).registry().is_none(),
            final(self).initial(*permission.value()),
            forall|v: T| #[trigger] final(self).valid(v),
            forall|v: T, o: ReleaseOwner| #[trigger] final(self).valid_release(v, Some(o)),
            forall|v: T| #[trigger] final(self).valid_release(v, None) == (v == *permission.value()),
    {
        broadcast use group_view_history;
        let tracked local = self.base.get();
        let tracked Suspended { point, current, namespace, payload_id } =
            self.suspended.borrow_mut().tracked_take();
        let ghost value = *permission.value();
        let tracked (stored, base) = ViewAt::new_incl(permission, local);
        let tracked (authority, cursor) = PayloadAuthority::<T>::new(
            Some((current.value().0, Some((Ghost(value), base@)))),
        );
        self.timestamp_monotone(local@, base@);
        let tracked inv = FlagInvariant::<T>::new(
            (self.loc(), self.proof_instance(), payload_id@, (|_: T| true, |_: T, _: ThreadView| true), None,
                |p: T, owner: Option<ReleaseOwner>| owner.is_none() ==> p == value,
                None, |_: T| None, authority.id(), (base@, current.value().0, base@)),
            (point, (current, ((Some(stored), None), (None, (authority, None))))), namespace@,
        );
        *self.inv.borrow_mut() = Some(inv);
        *self.base.borrow_mut() = base;
        *self.access.borrow_mut() = Some((base, cursor));
    }

    pub closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) proof fn proof_state(tracked &self)
        -> (tracked state: (&FlagInvariant<T>, &Instance))
        requires self.wf(),
        ensures
            state.0.namespace() == self.namespace(),
            state.0.constant().0 == self.loc(),
            state.0.constant().1 == self.proof_instance(),
            state.0.constant().4 == self.registry(),
            state.0.constant().6 == self.occupant_owner(),
            forall|value: T| #[trigger] self.payload_identity(value) == (state.0.constant().7)(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] self.valid_release(value, owner)
                == (state.0.constant().5)(value, owner),
            state.1.id() == self.proof_instance(),
    {
        (self.inv.borrow().tracked_borrow(), self.instance.borrow())
    }

    pub closed spec fn registry(&self) -> Option<InstanceId> {
        self.inv@.unwrap().constant().4
    }

    pub closed spec fn valid_release(&self, value: T, owner: Option<ReleaseOwner>) -> bool {
        (self.inv@.unwrap().constant().5)(value, owner)
    }

    pub open spec fn valid_site(&self, owner: ReleaseOwner, site: Option<ReleaseSite>) -> bool {
        &&& owner.is_registration() == site.is_some()
        &&& site.is_some() ==> {
            &&& site.unwrap().wf()
            &&& Some(site.unwrap().instance.id()) == self.registry()
            &&& site.unwrap().site.element() == owner.operation
        }
    }

    pub closed spec fn occupant_owner(&self) -> Option<InstanceId> {
        self.inv@.unwrap().constant().6
    }

    /// What a claim leaves in the slot and its release takes back: a visit, where the slot has an
    /// occupant owner.
    pub open spec fn lends(&self, visit: Option<SlotToken>) -> bool {
        &&& visit.is_some() == self.occupant_owner().is_some()
        &&& visit.is_some() ==> visit.unwrap().holds_visit(self.occupant_owner().unwrap())
    }

    pub closed spec fn payload_identity(&self, value: T) -> Option<nat> {
        (self.inv@.unwrap().constant().7)(value)
    }

    pub closed spec fn valid(&self, value: T) -> bool {
        (self.inv@.unwrap().constant().3.0)(value)
    }

    pub closed spec fn publication_view(&self, token: ClaimToken) -> ThreadView {
        if self.local_edit() + 1 == token.value().0 {
            self.inv@.unwrap().constant().9.2
        } else {
            token.value().2.unwrap().publication_view
        }
    }

    pub closed spec fn valid_at(&self, value: T, view: ThreadView) -> bool {
        (self.inv@.unwrap().constant().3.1)(value, view)
    }

    pub closed spec fn payload(&self) -> CellId {
        self.inv@.unwrap().constant().2
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.unwrap().namespace()
    }

    pub closed spec fn proof_instance(&self) -> InstanceId {
        self.instance@.id()
    }

    pub proof fn failure_witness_identity(&self, witness: FailedRead, attempt: Event)
        ensures self.witnesses_failure(witness, attempt) == (
            witness.instance_id() == self.proof_instance()
            && attempt.occurred()
            && attempt.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution()
            && attempt.kind() == (EventKind::FailedCas { location: self.loc(), source: witness.element() })
        ),
    {}

    pub proof fn release_witness_identity(&self, witness: ReleasedMessage, write: Event)
        ensures self.witnesses_release(witness, write) == (
            witness.instance_id() == self.proof_instance()
            && write.occurred()
            && write.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution()
            && write.kind() == (EventKind::Write { location: self.loc(), timestamp: witness.element().stamp, seq_cst: false })
        ),
    {}

    pub closed spec fn owns(&self, token: ClaimToken) -> bool {
        token.instance_id() == self.instance@.id()
    }

    pub closed spec fn witnesses_failure(&self, witness: FailedRead, attempt: Event) -> bool {
        &&& witness.instance_id() == self.instance@.id()
        &&& attempt.occurred()
        &&& attempt.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution()
        &&& attempt.kind() == (EventKind::FailedCas { location: self.loc(), source: witness.element() })
    }

    pub(super) proof fn read_observed_state(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked observed: &FlagRead,
    ) -> ((history, current): (AtomicHistory<bool>, (nat, bool)))
        requires
            self.base_wf(),
            observed.instance_id() == self.proof_instance(),
        ensures
            history.get_value(observed.element().0) == Some(observed.element().1),
            super::ownership::claim_history(history, current),
        opens_invariants [self.namespace()]
    {
        let mut snapshot = arbitrary();
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (points_to, (current, payload)) = state;
            self.instance.borrow().observed_state_in_history(observed.element(), &current, observed);
            snapshot = (points_to.hist(), (current.value().0, current.value().1));
            state = (points_to, (current, payload));
        });
        snapshot
    }

    pub(super) proof fn intervening_claim(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked released: &ReleasedMessage,
        tracked guard: Option<&ClaimToken>,
        tracked failed: Option<&FailedRead>,
    ) -> (tracked other: FlagRead)
        requires
            self.wf(), released.instance_id() == self.proof_instance(),
            if guard.is_some() {
                &&& self.owns(*guard.unwrap())
                &&& guard.unwrap().value().0 > released.element().stamp + 1
            } else {
                &&& failed.is_some()
                &&& failed.unwrap().instance_id() == self.proof_instance()
                &&& failed.unwrap().element() > released.element().stamp
            },
        ensures
            other.instance_id() == self.proof_instance(),
            other.element() == (released.element().stamp + 1, true),
        opens_invariants [self.namespace()]
    {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let tracked instance = self.instance.borrow();
        let tracked inv = self.inv.borrow().tracked_borrow();
        let tracked result;
        open_atomic_invariant_in_proof!(credit => inv.inner() => state => {
            let stamp = released.element().stamp;
            instance.release_is_in_history(released.element(), &state.1.0, released);
            if guard.is_some() {
                let tracked held = guard.tracked_unwrap();
                instance.guard_is_current(held.value(), &state.1.0, held);
            } else {
                let tracked miss = failed.tracked_unwrap();
                instance.failure_is_in_history(miss.element(), &state.1.0, miss);
                assert(state.0.hist().get_value(miss.element()) == Some(true));
                assert(state.0.hist().get(miss.element()).is_some());
                assert(state.0.hist().contains_timestamp(miss.element()));
                assert(miss.element() <= state.1.0.value().0);
            }
            assert(stamp < state.1.0.value().0);
            assert(state.0.hist().get(stamp) == Some((false, released.element().view)));
            assert(state.0.hist().get_value(stamp) == Some(false));
            assert(state.0.hist().get_value(stamp + 1) == Some(true));
            result = instance.observe_state(stamp + 1, true, &state.1.0);
        });
        result
    }

    pub(super) proof fn read_failed_source(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked witness: &FailedRead,
        attempt: Event,
    ) -> ((history, current): (AtomicHistory<bool>, (nat, bool)))
        requires
            self.wf(),
            self.witnesses_failure(*witness, attempt),
        ensures
            history.get_value(witness.element()) == Some(true),
            super::ownership::claim_history(history, current),
        opens_invariants [self.namespace()]
    {
        let mut snapshot = arbitrary();
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (points_to, (current, payload)) = state;
            self.instance.borrow().failure_is_in_history(witness.element(), &current, witness);
            snapshot = (points_to.hist(), (current.value().0, current.value().1));
            state = (points_to, (current, payload));
        });
        snapshot
    }

    pub closed spec fn witnesses_release(&self, message: ReleasedMessage, write: Event) -> bool {
        &&& message.instance_id() == self.instance@.id()
        &&& write.occurred()
        &&& write.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution()
        &&& write.kind() == (EventKind::Write { location: self.loc(), timestamp: message.element().stamp, seq_cst: false })
    }

    pub(super) proof fn acquire_includes_release(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked held: &ClaimToken,
        tracked message: &ReleasedMessage,
        write: Event,
    )
        requires
            self.wf(),
            self.owns(*held),
            self.witnesses_release(*message, write),
            message.element().stamp < held.value().0,
        ensures
            held.value().1.contains(message.element().view),
            held.value().0 == message.element().stamp + 1 ==> held.value().2 == Some(message.element()),
        opens_invariants [self.namespace()]
    {
        broadcast use group_view_history;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (points_to, (current, payload)) = state;
            self.instance.borrow().guard_is_current(held.value(), &current, held);
            self.instance.borrow().immediate_predecessor(held.value(), message.element(), message, held);
            self.instance.borrow().release_is_in_history(message.element(), &current, message);
            let history = points_to.hist();
            assert(history.get(message.element().stamp) == Some((false, message.element().view)));
            assert(history.get(held.value().0) == Some((true, held.value().1)));
            assert(history.thread_view(held.value().0).contains(history.thread_view(message.element().stamp)));
            state = (points_to, (current, payload));
        });
    }

    pub closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.instance@.atomic().get_timestamp(view)
    }

    pub proof fn timestamp_monotone(&self, before: ThreadView, after: ThreadView)
        requires
            after.contains(before),
            self.timestamp(before).is_some(),
        ensures
            self.timestamp(after).is_some(),
            self.timestamp(before).unwrap() <= self.timestamp(after).unwrap(),
    {
        self.instance@.atomic().get_timestamp_monotonic(after, before);
    }

    #[inline]
    pub(super) const fn new_unshared(
        Tracked(birth): Tracked<(PayloadPointsTo<T>, ViewSeen)>,
        Ghost(namespace): Ghost<int>,
        Ghost(predicate): Ghost<PayloadPolicy<T>>,
        Ghost(registry): Ghost<Option<InstanceId>>,
        Ghost(release): Ghost<spec_fn(T, Option<ReleaseOwner>) -> bool>,
        Tracked(occupancy): Tracked<Option<SlotToken>>,
        Ghost(access): Ghost<AccessPolicy<T>>,
    ) -> ((flag, unshared): (Self, Tracked<UnsharedMode>))
        requires (predicate.0)(*birth.0.value()), (predicate.1)(*birth.0.value(), birth.1@),
            release(*birth.0.value(), None),
            occupancy.is_some() ==> occupancy.unwrap().holds_slot(occupancy.unwrap().instance_id())
                && occupancy.unwrap().value() == (access.0)(*birth.0.value()),
        ensures
            flag.base_wf(),
            !flag.is_shared(),
            unshared@.instance_id() == flag.proof_instance(),
            flag.namespace() == namespace,
            flag.payload() == birth.0.id(),
            access.1 ==> flag.initial(*birth.0.value()),
            !access.1 ==> flag.shared_access(),
            flag.registry() == registry,
            flag.occupant_owner() == if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] flag.payload_identity(value) == (access.0)(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == (predicate.0)(value),
            forall|value: T, v: ThreadView| #[trigger] flag.valid_at(value, v) == (predicate.1)(value, v),
    {
        let tracked (payload, initial_view) = birth;
        let ghost payload_id = payload.id();
        let ghost initial_value = *payload.value();
        let tracked (frozen, initialized_at) = ViewAt::new_incl(payload, initial_view);
        let (atomic, Tracked(points_to), Tracked(view), Ghost(initial)) =
            PAtomicWeakBool::new_incl(false, Tracked(initialized_at));
        proof {
            initialized(points_to.hist(), initial, view@);
        }
        let tracked (
            Tracked(instance),
            Tracked(current),
            _,
            _,
            _,
            _,
            Tracked(unshared),
            _,
            _,
        ) = ClaimOwnership::Instance::start(initial, view@, points_to);
        let tracked (authority, cursor) = PayloadAuthority::<T>::new(
            if access.1 { Some((initial, Some((Ghost(initial_value), view@)))) } else { None },
        );
        let tracked base = ViewSeen::new();
        proof {
            broadcast use group_view_history;
            instance.atomic().get_timestamp_loc(points_to, view@);
        }
        let tracked inv = FlagInvariant::<T>::new(
            (atomic.loc(), instance.id(), payload_id, predicate, registry, release,
                if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None }, access.0, authority.id(), (base@, initial, initial_view@)),
            (points_to, (current, ((Some(frozen), None), (occupancy, (authority, None))))), namespace,
        );
        (
            ClaimFlag {
                atomic, instance: Tracked(instance), inv: Tracked(Some(inv)), shared: Tracked(None),
                access: Tracked(Some((view, cursor))), suspended: Tracked(None), base: Tracked(base),
            },
            Tracked(unshared.tracked_unwrap()),
        )
    }

    #[inline(always)]
    pub(super) const fn share(self, Tracked(unshared): Tracked<UnsharedMode>) -> (flag: Self)
        requires self.base_wf(), unshared.instance_id() == self.proof_instance(),
        ensures
            flag.wf(),
            flag.loc() == self.loc(),
            flag.shared_access() == self.shared_access(),
            forall|v: T| #[trigger] flag.initial(v) == self.initial(v),
            flag.proof_instance() == self.proof_instance(),
            flag.namespace() == self.namespace(),
            flag.payload() == self.payload(),
            flag.registry() == self.registry(),
            flag.occupant_owner() == self.occupant_owner(),
            forall|value: T| #[trigger] flag.payload_identity(value) == self.payload_identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == self.valid_release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == self.valid(value),
            forall|value: T, v: ThreadView| #[trigger] flag.valid_at(value, v) == self.valid_at(value, v),
            forall|token: ClaimToken| #[trigger] flag.owns(token) == self.owns(token),
            forall|v: ThreadView| #[trigger] flag.timestamp(v) == self.timestamp(v),
        opens_invariants none
        no_unwind
    {
        let tracked shared = self.instance.borrow().share(unshared);
        ClaimFlag {
            atomic: self.atomic,
            instance: self.instance,
            inv: self.inv,
            suspended: self.suspended,
            base: self.base,
            shared: Tracked(Some(shared)),
            access: self.access,
        }
    }

    #[inline(always)]
    #[allow(dead_code, reason = "used by UnsharedClaimCell in Verus builds")]
    pub(super) fn install_shared(&mut self, Tracked(shared): Tracked<SharedMode>)
        requires old(self).base_wf(), shared.instance_id() == old(self).proof_instance(),
        ensures
            final(self).wf(),
            final(self).loc() == old(self).loc(),
            final(self).shared_access() == old(self).shared_access(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).namespace() == old(self).namespace(),
            final(self).payload() == old(self).payload(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|value: T| #[trigger] final(self).payload_identity(value) == old(self).payload_identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] final(self).valid_release(value, owner) == old(self).valid_release(value, owner),
            forall|value: T| #[trigger] final(self).valid(value) == old(self).valid(value),
            forall|token: ClaimToken| #[trigger] final(self).owns(token) == old(self).owns(token),
            forall|v: ThreadView| #[trigger] final(self).timestamp(v) == old(self).timestamp(v),
        opens_invariants none
        no_unwind
    {
        self.shared = Tracked(Some(shared));
    }

    #[inline]
    pub(super) const fn new(
        Tracked(birth): Tracked<(PayloadPointsTo<T>, ViewSeen)>,
        Ghost(namespace): Ghost<int>,
        Ghost(predicate): Ghost<PayloadPolicy<T>>,
        Ghost(registry): Ghost<Option<InstanceId>>,
        Ghost(release): Ghost<spec_fn(T, Option<ReleaseOwner>) -> bool>,
        Tracked(occupancy): Tracked<Option<SlotToken>>,
        Ghost(access): Ghost<AccessPolicy<T>>,
    ) -> (flag: Self)
        requires (predicate.0)(*birth.0.value()), (predicate.1)(*birth.0.value(), birth.1@),
            release(*birth.0.value(), None),
            occupancy.is_some() ==> occupancy.unwrap().holds_slot(occupancy.unwrap().instance_id())
                && occupancy.unwrap().value() == (access.0)(*birth.0.value()),
        ensures
            flag.wf(),
            flag.namespace() == namespace,
            flag.payload() == birth.0.id(),
            access.1 ==> flag.initial(*birth.0.value()),
            !access.1 ==> flag.shared_access(),
            flag.registry() == registry,
            flag.occupant_owner() == if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] flag.payload_identity(value) == (access.0)(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == (predicate.0)(value),
            forall|value: T, v: ThreadView| #[trigger] flag.valid_at(value, v) == (predicate.1)(value, v),
    {
        let (flag, unshared) = Self::new_unshared(
            Tracked(birth), Ghost(namespace), Ghost(predicate), Ghost(registry), Ghost(release),
            Tracked(occupancy), Ghost(access),
        );
        flag.share(unshared)
    }

    #[inline]
    pub(super) fn is_claimed(&self, Tracked(prior): Tracked<Option<ViewSeen>>, Tracked(cursor): Tracked<Option<&ClaimCursor<T>>>)
        -> ((claimed, observed, seen): (bool, Tracked<FlagRead>, Tracked<ViewSeen>))
        requires self.base_wf(), cursor.is_some() ==> prior.is_some() && self.ready(*cursor.unwrap(), prior.unwrap()@),
        ensures
            cursor.is_some() ==> !claimed && observed@.element().0 == cursor.unwrap()@.unwrap().0,
            observed@.instance_id() == self.proof_instance(),
            observed@.element().1 == claimed,
            self.timestamp(seen@@).is_some(),
            observed@.element().0 <= self.timestamp(seen@@).unwrap(),
            prior.is_some() ==> seen@@.contains(prior.unwrap()@),
            prior.is_some() && self.timestamp(prior.unwrap()@).is_some()
                ==> self.timestamp(prior.unwrap()@).unwrap() <= observed@.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let tracked mut view = if prior.is_some() { prior.tracked_unwrap() } else { ViewSeen::new() };
        let claimed;
        let tracked observed;
        open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
            proof { self.instance@.atomic().get_timestamp_loc(state.0, view@); }
            let (value, Ghost(load)) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            claimed = value;
            proof {
                if cursor.is_some() {
                    state.1.1.1.1.0.agree(cursor.tracked_unwrap());
                    assert(state.0.hist().get(load.timestamp).is_some());
                    assert(state.0.hist().contains_timestamp(load.timestamp));
                    assert(load.timestamp == state.1.0.value().0);
                    assert(state.0.hist().get_value(load.timestamp) == Some(false));
                }
                observed = self.instance.borrow().observe_state(load.timestamp, value, &state.1.0);
                self.instance@.atomic().get_timestamp_loc(state.0, view@);
            }
        });
        (claimed, Tracked(observed), Tracked(view))
    }

    #[inline]
    #[allow(dead_code, reason = "used by UnsharedClaimCell in Verus builds")]
    pub(super) fn claim_initial(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(unshared): Tracked<UnsharedMode>,
    ) -> ((token, attempt, thread, shared): InitialClaimResult<T>)
        requires
            self.base_wf(), self.shared_access(),
            self.occupant_owner().is_none(),
            unshared.instance_id() == self.proof_instance(),
        ensures
            final(view)@.contains(old(view)@),
            shared@.instance_id() == self.proof_instance(),
            self.owns(token@.0),
            token@.1.id() == self.payload(),
            self.valid(*token@.1.value()),
            self.valid_release(*token@.1.value(), None),
            final(view)@.contains(token@.0.value().1),
            token@.0.value().1.contains(final(view)@),
            self.timestamp(final(view)@).is_some(),
            token@.0.value().0 <= self.timestamp(final(view)@).unwrap(),
            self.timestamp(old(view)@).is_some()
                ==> self.timestamp(old(view)@).unwrap() < token@.0.value().0,
            attempt@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: token@.0.value().0, seq_cst: true,
            }),
            attempt@.occurred(),
            attempt@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            attempt@.thread() == thread@@,
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(order).last().unwrap(), attempt@,
                ),
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        proof {
            let ghost previous = view@;
            *view = view.join(self.base.get());
            self.instance@.atomic().get_timestamp_monotonic(view@, previous);
        }
        let tracked mut token = None;
        let tracked mut shared = None;
        let attempt;
        let thread;
        open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (mut points_to, (mut current, ((mut payload, mut last_site), (in_slot, (authority, _))))) = state;
            let ghost before = points_to.hist();
            proof {
                authority.agree(&self.access.borrow().tracked_borrow().1);
                self.instance.borrow().unshared_is_initial(&current, &unshared);
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
            }
            let (result, Ghost(update), observed, witness) = self.atomic.compare_exchange_sc_event(
                false, true, order, Tracked(view), Tracked(&mut points_to),
            );
            #[allow(clippy::single_match, reason = "the Err arm holds the Verus impossibility proof")]
            match result {
                Ok(_) => {
                    proof {
                        let current_state = (current.value().0, current.value().1);
                        successful_claim(before, current_state, update.load_timestamp, update.store_message_view);
                        append_message(before, current_state, update.load_timestamp + 1, true, update.store_message_view);
                        let tracked (Tracked(held), Tracked(shared_mode)) = self.instance.borrow().claim_initial(
                            update.load_timestamp, update.store_message_view, &mut current, unshared,
                        );
                        let tracked frozen = payload.tracked_take();
                        let tracked acquired = frozen.into_inner(*view);
                        token = Some((held, acquired));
                        shared = Some(shared_mode);
                        last_site = None;
                        self.instance@.atomic().get_timestamp_loc(points_to, view@);
                    }
                }
                Err(_) => {
                    proof {
                        assert(before.get(update.load_timestamp).is_some());
                        assert(before.contains_timestamp(update.load_timestamp));
                        assert(update.load_timestamp == current.value().0);
                        assert(before.value(update.load_timestamp) == false);
                        assert(false);
                    }
                }
            }
            proof { state = (points_to, (current, ((payload, last_site), (in_slot, (authority, None))))); }
            attempt = observed;
            thread = witness;
        });
        (Tracked(token.tracked_unwrap()), attempt, thread, Tracked(shared.tracked_unwrap()))
    }

    #[inline]
    pub(super) fn claim(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(visit): Tracked<&mut Visit>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
        Tracked(prior): Tracked<Previous<'_, T>>,
    ) -> ((claimed, token, attempt, thread, failed, occupancy): ClaimResult<T>)
        requires
            self.wf(), self.follows(prior, old(view)@),
            self.lends(old(visit)@), self.permits(*old(cursor), old(view)@),
        ensures
            prior.is_some() ==> {
                let (message, value) = prior.unwrap();
                &&& !claimed ==> failed@.unwrap().element() > message.element().stamp
                &&& claimed && token@.unwrap().0.value().0 == message.element().stamp + 1
                    ==> *token@.unwrap().1.value() == value@@
            },
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& claimed
                &&& token@.unwrap().0.value().0 == old(cursor).unwrap()@.unwrap().0 + 1
                &&& *token@.unwrap().1.value() == old(cursor).unwrap()@.unwrap().1.unwrap().0@
                &&& self.returning(*final(cursor), token@.unwrap().0.value().0)
            },
            final(visit)@ == if claimed { None } else { old(visit)@ },
            final(view)@.contains(old(view)@),
            claimed == token@.is_some(),
            !claimed == failed@.is_some(),
            failed@.is_some() ==> self.witnesses_failure(failed@.unwrap(), attempt@),
            claimed ==> {
                &&& self.owns(token@.unwrap().0)
                &&& token@.unwrap().1.id() == self.payload()
                &&& self.valid(*token@.unwrap().1.value())
                &&& {
                    let claim = token@.unwrap().0.value();
                    &&& self.local_edit() < claim.0
                    &&& self.local_edit() + 1 < claim.0 ==> {
                        &&& claim.2.is_some()
                        &&& claim.2.unwrap().stamp + 1 == claim.0
                        &&& final(view)@.contains(claim.2.unwrap().view)
                    }
                    &&& self.local_edit() + 1 == claim.0 || claim.2.unwrap().published ==> {
                        let v = self.publication_view(token@.unwrap().0);
                        &&& final(view)@.contains(v)
                        &&& self.valid_at(*token@.unwrap().1.value(), v)
                    }
                }
                &&& occupancy@.is_some() == self.occupant_owner().is_some()
                &&& occupancy@.is_some() ==> {
                    &&& occupancy@.unwrap().holds_slot(self.occupant_owner().unwrap())
                    &&& occupancy@.unwrap().value() == self.payload_identity(*token@.unwrap().1.value())
                }
                &&& final(view)@.contains(token@.unwrap().0.value().1)
                &&& token@.unwrap().0.value().1.contains(final(view)@)
                &&& self.timestamp(final(view)@).is_some()
                &&& token@.unwrap().0.value().0 <= self.timestamp(final(view)@).unwrap()
                &&& self.timestamp(old(view)@).is_some()
                    ==> self.timestamp(old(view)@).unwrap() < token@.unwrap().0.value().0
                &&& attempt@.kind() == (EventKind::Write {
                    location: self.loc(), timestamp: token@.unwrap().0.value().0, seq_cst: true,
                })
            },
            !claimed ==> match attempt@.kind() {
                EventKind::FailedCas { location, .. } => location == self.loc(),
                _ => false,
            },
            attempt@.occurred(),
            attempt@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            attempt@.thread() == thread@@,
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(order).last().unwrap(), attempt@,
                ),
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let claimed;
        proof {
            let ghost previous = view@;
            *view = view.join(self.base.get());
            self.instance@.atomic().get_timestamp_monotonic(view@, previous);
        }
        let tracked mut token = None;
        let tracked mut failed = None;
        let tracked mut occupancy = None;
        let attempt;
        let thread;
        open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (mut points_to, (mut current, ((mut payload, mut last_site), (mut in_slot, (mut authority, mut published))))) = state;
            let ghost before = points_to.hist();
            proof {
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
                if prior.is_some() {
                    let tracked (release, value) = prior.tracked_unwrap();
                    self.instance.borrow().release_is_in_history(release.element(), &current, release);
                    if release.element().stamp == current.value().0 {
                        assert(!current.value().1);
                        assert(published.is_some());
                        published.tracked_borrow().agree(value);
                    }
                }
                if cursor.is_some() {
                    authority.agree(cursor.tracked_borrow());
                } else {
                    authority.agree(&self.access.borrow().tracked_borrow().1);
                }
            }
            let (result, Ghost(update), observed, witness) = self.atomic.compare_exchange_sc_event(
                false, true, order, Tracked(view), Tracked(&mut points_to),
            );
            match result {
                Ok(_) => {
                    proof {
                        let current_state = (current.value().0, current.value().1);
                        successful_claim(before, current_state, update.load_timestamp, update.store_message_view);
                        append_message(before, current_state, update.load_timestamp + 1, true, update.store_message_view);
                        let ghost source = current.value();
                        let tracked held = self.instance.borrow().claim(
                            update.load_timestamp, update.store_message_view, &mut current,
                            self.shared.borrow().tracked_borrow(),
                        );
                        let tracked frozen = payload.tracked_take();
                        let tracked acquired = frozen.into_inner(*view);
                        if source.0 == self.local_edit() || source.4.unwrap().published {
                            let v = self.publication_view(held);
                            assert(frozen.thread_view().contains(v));
                            assert(self.valid_at(*acquired.value(), v));
                            ThreadView::contains_trans(view@, frozen.thread_view(), v);
                        }
                        token = Some((held, acquired));
                        published = None;
                        last_site = None;
                        if cursor.is_some() {
                            authority.update(cursor.tracked_borrow_mut(), Some((held.value().0, None)));
                        }
                        tracked_swap(&mut in_slot, visit.borrow_mut());
                        tracked_swap(&mut occupancy, visit.borrow_mut());
                        self.instance@.atomic().get_timestamp_loc(points_to, view@);
                    }
                    claimed = true;
                },
                Err(_) => {
                    proof {
                        if cursor.is_some() {
                            assert(before.get(update.load_timestamp).is_some());
                            assert(before.contains_timestamp(update.load_timestamp));
                            assert(update.load_timestamp == current.value().0);
                            assert(before.value(update.load_timestamp) == false);
                            assert(false);
                        }
                        if prior.is_some() {
                            assert(before.get_value(update.load_timestamp) == Some(true));
                            assert(prior.unwrap().0.element().stamp < update.load_timestamp);
                        }
                        let tracked observed = self.instance.borrow().observe_failure(update.load_timestamp, &current);
                        failed = Some(observed);
                    }
                    claimed = false;
                },
            }
            proof { state = (points_to, (current, ((payload, last_site), (in_slot, (authority, published))))); }
            attempt = observed;
            thread = witness;
        });
        (claimed, Tracked(token), attempt, thread, Tracked(failed), Tracked(occupancy))
    }

    #[inline]
    pub(super) fn release(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(custody): Tracked<(ClaimToken, PayloadPointsTo<T>)>,
        Tracked(target): Tracked<(Ghost<ReleaseOwner>, Option<ReleaseSite>, Ghost<bool>)>,
        Tracked(occupancy): Tracked<&mut Visit>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
    ) -> ((unlock, thread, message, recorded, released): FlagRelease<T>)
        requires
            self.wf(),
            self.owns(custody.0), self.returning(*old(cursor), custody.0.value().0),
            custody.1.id() == self.payload(),
            self.valid(*custody.1.value()),
            target.2@ ==> self.valid_at(*custody.1.value(), old(view)@),
            self.valid_release(*custody.1.value(), Some(target.0@)),
            self.valid_site(target.0@, target.1),
            old(occupancy)@.is_some() == self.occupant_owner().is_some(),
            old(occupancy)@.is_some() ==> {
                &&& old(occupancy)@.unwrap().holds_slot(self.occupant_owner().unwrap())
                &&& old(occupancy)@.unwrap().value() == self.payload_identity(*custody.1.value())
            },
            self.timestamp(old(view)@).is_some(),
            custody.0.value().0 <= self.timestamp(old(view)@).unwrap(),
            old(view)@.contains(custody.0.value().1),
        ensures
            final(view)@.contains(old(view)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& self.ready(final(cursor).unwrap(), final(view)@)
                &&& final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *custody.1.value()
                &&& final(cursor).unwrap()@.unwrap().0 == message@.element().stamp
            },
            self.witnesses_release(message@, unlock@),
            custody.0.value().0 < message@.element().stamp,
            self.local_edit() < message@.element().stamp,
            message@.element().payload == released@.id(),
            released@@@ == *custody.1.value(),
            message@.element().owner == target.0@,
            self.lends(final(occupancy)@),
            recorded@.is_some() == target.1.is_some(),
            recorded@.is_some() ==> {
                &&& Some(recorded@.unwrap().instance_id()) == self.registry()
                &&& recorded@.unwrap().element() == (target.0@.operation, Some(message@.element()))
            },
            message@.element().acquired == (custody.0.value().0, custody.0.value().1),
            message@.element().published == target.2@,
            message@.element().publication_view == old(view)@,
            message@.element().view == final(view)@,
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.loc() && custody.0.value().0 < timestamp && !seq_cst
                    && self.timestamp(final(view)@).is_some() && timestamp <= self.timestamp(final(view)@).unwrap(),
                _ => false,
            },
            unlock@.occurred(),
            unlock@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == unlock@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(order).last().unwrap(), unlock@,
                ),
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let tracked (Ghost(owner), site, Ghost(publish)) = target;
        let tracked (held, payload) = custody;
        let tracked (publication, released) = ValueAuthority::<T>::new(Ghost(*payload.value()));
        let tracked (frozen, publish_at) = ViewAt::new_incl(payload, *view);
        proof { *view = publish_at; }
        let unlock;
        let thread;
        let tracked message;
        let tracked recorded;
        open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
            let tracked (mut points_to, (mut current, (_, (mut in_slot, (mut authority, _))))) = state;
            let ghost before = points_to.hist();
            let ghost claim = held.value();
            proof {
                self.instance.borrow().guard_is_current(claim, &current, &held);
                if cursor.is_some() {
                    authority.agree(cursor.tracked_borrow());
                }
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
            }
            let (Ghost(store), observed, witness) = self.atomic.store_event(
                false, Ordering::Release, order, Tracked(view), Tracked(&mut points_to),
            );
            proof {
                released_claim(before, claim.0, store.timestamp, store.message_view);
                append_message(before, (claim.0, true), store.timestamp, false, store.message_view);
                let data = ReleaseData {
                    stamp: store.timestamp, view: store.message_view, owner,
                    acquired: (claim.0, claim.1), payload: publication.id(), published: publish,
                    publication_view: old(view)@,
                };
                message = self.instance.borrow().release(data, claim.2, &mut current, held);
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
                recorded = if site.is_some() {
                    Some(site.tracked_unwrap().conclude(Some(data)))
                } else {
                    None
                };
                if cursor.is_some() {
                    authority.update(cursor.tracked_borrow_mut(), Some((
                        store.timestamp, Some((Ghost(*frozen.value().value()), store.message_view)),
                    )));
                }
                tracked_swap(&mut in_slot, occupancy.borrow_mut());
                state = (points_to, (current, ((Some(frozen), recorded), (in_slot, (authority, Some(publication))))));
            }
            unlock = observed;
            thread = witness;
        });
        (unlock, thread, Tracked(message), Tracked(recorded), Tracked(released))
    }
}

} // verus!
