// verus: proven
//! Binds the claim token to the Rust guard and consumes it through the native release.

#[cfg(verus_keep_ghost)]
use super::FlagRead;
use super::flag::{ClaimFlag, FlagRelease};
#[cfg(verus_keep_ghost)]
use super::slot_occupancy::SlotSide;
use super::{
    ClaimCell, ClaimGuard, ClaimPayload, ClaimToken, FailedRead, IsThread, PayloadPointsTo,
    RecordedSite, ReleaseOwner, ReleaseSite, ReleasedMessage, UnsharedMode,
};
use super::{SlotToken, Visit};
use core::marker::PhantomData;
use core::ops::{Deref, DerefMut};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder, fence_sc};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

#[repr(transparent)]
#[verifier::reject_recursive_types(T)]
pub(super) struct GuardToken<T>(pub(super) Tracked<Option<(ClaimToken, PayloadPointsTo<T>)>>);

pub type ClaimAttempt<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>, Tracked<Option<FailedRead>>);
pub type StandaloneRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>);
type FencedRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>, Tracked<Option<RecordedSite>>);

/// A freshly constructed [`ClaimCell`] before sharing, certifying that its initial claim succeeds
/// and observes the initial value.
#[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
#[verifier::reject_recursive_types(T)]
pub struct UnsharedClaimCell<T> {
    cell: ClaimCell<T>,
    #[allow(dead_code, reason = "the unshared mode token is erased")]
    unshared: Tracked<Option<UnsharedMode>>,
    #[allow(dead_code, reason = "the initial value witness is erased")]
    initial: Ghost<T>,
}

impl<T> UnsharedClaimCell<T> {
    pub closed spec fn initial_value(&self) -> T {
        self.initial@
    }

    pub closed spec fn cell(&self) -> &ClaimCell<T> {
        &self.cell
    }

    pub closed spec fn unshared(&self) -> bool {
        &&& self.cell.unshared_intact()
        &&& self.cell.occupant_owner().is_none()
        &&& self.unshared@.is_some()
        &&& self.unshared@.unwrap().instance_id() == self.cell.proof_instance()
        &&& (forall|payload: T| #[trigger] self.cell.valid(payload))
        &&& (forall|payload: T, owner: ReleaseOwner| #[trigger] self.cell.valid_release(payload, Some(owner)))
        &&& (forall|payload: T| #[trigger] self.cell.valid_release(payload, None) == (payload == self.initial@))
    }

    pub closed spec fn shared(&self) -> bool {
        &&& self.cell.wf()
        &&& self.unshared@.is_none()
        &&& (forall|payload: T| #[trigger] self.cell.valid(payload))
        &&& (forall|payload: T, owner: ReleaseOwner| #[trigger] self.cell.valid_release(payload, Some(owner)))
        &&& (forall|payload: T| #[trigger] self.cell.valid_release(payload, None) == (payload == self.initial@))
    }

    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    #[allow(unused_mut, reason = "the constructor moves the erased permission into the flag")]
    pub const fn new(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures
            cell.unshared(),
            cell.initial_value() == value,
            cell.cell().namespace() == namespace,
    {
        let ghost initial = value;
        let mut payload = ClaimPayload::initialize(value);
        let tracked permission = payload.initialized.borrow_mut().tracked_take();
        let (claimed, Tracked(unshared)) = ClaimFlag::new_unshared(
            Tracked(permission),
            Ghost(namespace),
            Ghost(|_: T| true),
            Ghost(None),
            Ghost(|payload: T, owner: Option<ReleaseOwner>| owner.is_none() ==> payload == initial),
            Tracked(None),
            Ghost(|_: T| None),
        );
        Self {
            cell: ClaimCell { claimed, value: payload },
            unshared: Tracked(Some(unshared)),
            initial: Ghost(initial),
        }
    }

    /// Transitions an unshared cell into a shared [`ClaimCell`] with zero runtime instructions.
    #[inline(always)]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn share(self) -> (cell: ClaimCell<T>)
        requires self.unshared(),
        ensures
            cell.wf(),
            cell.namespace() == self.cell().namespace(),
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] cell.valid_release(payload, Some(owner)),
            forall|payload: T| #[trigger] cell.valid_release(payload, None) == (payload == self.initial_value()),
        opens_invariants none
        no_unwind
    {
        let ghost old_cell = self.cell;
        let ghost initial = self.initial@;
        let cell = self.cell;
        let _unshared = self.unshared;
        let tracked mode = _unshared.get().tracked_unwrap();
        let out = ClaimCell { claimed: cell.claimed.share(Tracked(mode)), value: cell.value };
        proof {
            assert forall|payload: T| #[trigger] out.valid(payload) by {
                assert(old_cell.valid(payload));
            }
            assert forall|payload: T, owner: ReleaseOwner| #[trigger] out.valid_release(payload, Some(owner)) by {
                assert(old_cell.valid_release(payload, Some(owner)));
            }
            assert forall|payload: T| #[trigger] out.valid_release(payload, None) == (payload == initial) by {
                assert(old_cell.valid_release(payload, None) == (payload == initial));
            }
        }
        out
    }

    /// Unwraps the shared [`ClaimCell`] after [`claim_first`](Self::claim_first) has transitioned it.
    #[inline(always)]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn into_shared(self) -> (cell: ClaimCell<T>)
        requires self.shared(),
        ensures
            cell.wf(),
            cell == *self.cell(),
            cell.namespace() == self.cell().namespace(),
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] cell.valid_release(payload, Some(owner)),
            forall|payload: T| #[trigger] cell.valid_release(payload, None) == (payload == self.initial_value()),
        opens_invariants none
        no_unwind
    {
        self.cell
    }

    /// Claims the cell for the first time before sharing, proving the claim succeeds and observes
    /// the initial value.
    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn claim_first<'a>(
        &'a mut self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((guard, attempt, thread): (ClaimGuard<'a, T>, Ghost<Event>, Tracked<IsThread>))
        requires old(self).unshared(),
        ensures
            final(self).shared(),
            final(self).cell().wf(),
            final(self).cell().namespace() == old(self).cell().namespace(),
            final(self).cell().occupant_owner().is_none(),
            forall|payload: T| #[trigger] final(self).cell().valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] final(self).cell().valid_release(payload, Some(owner)),
            forall|payload: T| #[trigger] final(self).cell().valid_release(payload, None) == (payload == old(self).initial_value()),
            guard.cell() == final(self).cell(),
            guard.active(),
            *guard.payload_value() == old(self).initial_value(),
            final(self).cell().valid(*guard.payload_value()),
            guard.ready(final(view)@),
            guard.claim_view().contains(final(view)@),
            final(view)@.contains(old(view)@),
            attempt@.kind() == (EventKind::Write {
                location: final(self).cell().location(),
                timestamp: guard.claim_timestamp(),
                seq_cst: true,
            }),
            attempt@.occurred(),
            attempt@.execution() == execution(),
            attempt@.thread() == thread@@,
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let ghost old_cell = self.cell;
        let ghost initial = self.initial@;
        let tracked mode = self.unshared.borrow_mut().tracked_take();
        let (_token, attempt, thread, shared) =
            self.cell.claimed.claim_initial(order, Tracked(view), Tracked(mode));
        self.cell.claimed.install_shared(shared);
        let tracked (held, payload) = _token.get();
        proof {
            assert(old_cell.valid_release(*payload.value(), None));
            assert(self.cell.timestamp(view@) == old_cell.timestamp(view@));
            assert forall|payload: T| #[trigger] self.cell.valid(payload) by {
                assert(old_cell.valid(payload));
            }
            assert forall|payload: T, owner: ReleaseOwner| #[trigger] self.cell.valid_release(payload, Some(owner)) by {
                assert(old_cell.valid_release(payload, Some(owner)));
            }
            assert forall|payload: T| #[trigger] self.cell.valid_release(payload, None) == (payload == initial) by {
                assert(old_cell.valid_release(payload, None) == (payload == initial));
            }
        }
        let guard = ClaimGuard {
            cell: &self.cell,
            marker: PhantomData,
            token: GuardToken(Tracked(Some((held, payload)))),
            occupancy: Tracked(None),
        };
        (guard, attempt, thread)
    }
}

impl<T> ClaimCell<T> {
    /// The cell's internal proof state fits together prior to sharing.
    pub(super) closed spec fn unshared_intact(&self) -> bool {
        self.claimed.base_wf() && self.claimed.payload() == self.value.id()
    }

    /// The cell's own proof state fits together.
    pub closed spec fn intact(&self) -> bool {
        self.claimed.wf() && self.claimed.payload() == self.value.id()
    }

    /// Intact, and anyone may claim it: no occupant owner asks for a visit.
    pub open spec fn wf(&self) -> bool {
        self.intact() && self.occupant_owner().is_none()
    }

    pub(in crate::sync) open spec fn lends(&self, visit: Option<SlotToken>) -> bool {
        &&& visit.is_some() == self.occupant_owner().is_some()
        &&& visit.is_some() ==> visit.unwrap().holds_visit(self.occupant_owner().unwrap())
    }

    pub closed spec fn namespace(&self) -> int {
        self.claimed.namespace()
    }

    pub closed spec fn location(&self) -> vstd::cell::CellId {
        self.claimed.loc()
    }

    pub(in crate::sync) proof fn proof_state(tracked &self)
        -> (tracked state: (&super::FlagInvariant<T>, &super::Instance))
        requires self.intact(),
        ensures
            state.0.namespace() == self.namespace(),
            state.0.constant().0 == self.location(),
            state.0.constant().1 == self.proof_instance(),
            state.0.constant().4 == self.registry(),
            state.0.constant().6 == self.occupant_owner(),
            forall|value: T| #[trigger] self.payload_identity(value) == (state.0.constant().7)(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] self.valid_release(value, owner)
                == (state.0.constant().5)(value, owner),
            state.1.id() == self.proof_instance(),
    {
        self.claimed.proof_state()
    }

    pub closed spec fn proof_instance(&self) -> InstanceId {
        self.claimed.proof_instance()
    }

    pub proof fn failure_witness_identity(&self, witness: FailedRead, attempt: Event)
        ensures self.witnesses_failure(witness, attempt) == (
            witness.instance_id() == self.proof_instance()
            && attempt.occurred()
            && attempt.execution() == execution()
            && attempt.kind() == (EventKind::FailedCas { location: self.location(), source: witness.element() })
        ),
    {
        self.claimed.failure_witness_identity(witness, attempt);
    }

    pub proof fn release_witness_identity(&self, witness: ReleasedMessage, write: Event)
        ensures self.witnesses_release(witness, write) == (
            witness.instance_id() == self.proof_instance()
            && write.occurred()
            && write.execution() == execution()
            && write.kind() == (EventKind::Write { location: self.location(), timestamp: witness.element().stamp, seq_cst: false })
        ),
    {
        self.claimed.release_witness_identity(witness, write);
    }

    pub closed spec fn witnesses_failure(&self, witness: FailedRead, attempt: Event) -> bool {
        self.claimed.witnesses_failure(witness, attempt)
    }

    pub proof fn read_observed_state(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked observed: &FlagRead,
    ) -> ((history, current): (AtomicHistory<bool>, (nat, bool)))
        requires
            self.intact(),
            observed.instance_id() == self.proof_instance(),
        ensures
            history.get_value(observed.element().0) == Some(observed.element().1),
            super::ownership::claim_history(history, current),
        opens_invariants [self.namespace()]
    {
        self.claimed.read_observed_state(credit, observed)
    }

    pub proof fn read_failed_source(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked witness: &FailedRead,
        attempt: Event,
    ) -> ((history, current): (AtomicHistory<bool>, (nat, bool)))
        requires
            self.intact(),
            self.witnesses_failure(*witness, attempt),
        ensures
            history.get_value(witness.element()) == Some(true),
            super::ownership::claim_history(history, current),
        opens_invariants [self.namespace()]
    {
        self.claimed.read_failed_source(credit, witness, attempt)
    }

    pub closed spec fn witnesses_release(&self, message: ReleasedMessage, write: Event) -> bool {
        self.claimed.witnesses_release(message, write)
    }

    pub closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.claimed.timestamp(view)
    }

    pub proof fn timestamp_monotone(
        &self,
        before: ThreadView,
        after: ThreadView,
    )
        requires
            after.contains(before),
            self.timestamp(before).is_some(),
        ensures
            self.timestamp(after).is_some(),
            self.timestamp(before).unwrap() <= self.timestamp(after).unwrap(),
    {
        self.claimed.timestamp_monotone(before, after);
    }

    pub closed spec fn occupant_owner(&self) -> Option<InstanceId> {
        self.claimed.occupant_owner()
    }

    pub(in crate::sync) closed spec fn payload_identity(&self, value: T) -> Option<nat> {
        self.claimed.payload_identity(value)
    }

    pub(in crate::sync) closed spec fn registry(&self) -> Option<InstanceId> {
        self.claimed.registry()
    }

    pub closed spec fn valid_release(&self, value: T, owner: Option<ReleaseOwner>) -> bool {
        self.claimed.valid_release(value, owner)
    }

    pub(in crate::sync) open spec fn valid_site(&self, owner: ReleaseOwner, site: Option<ReleaseSite>) -> bool {
        &&& owner.is_registration() == site.is_some()
        &&& site.is_some() ==> {
            &&& site.unwrap().wf()
            &&& Some(site.unwrap().instance.id()) == self.registry()
            &&& site.unwrap().site.element() == owner.operation
        }
    }

    pub closed spec fn valid(&self, value: T) -> bool {
        self.claimed.valid(value)
    }

    pub(in crate::sync) const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures
            cell.wf(),
            cell.namespace() == namespace,
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] cell.valid_release(payload, Some(owner)),
            forall|payload: T| #[trigger] cell.valid_release(payload, None) == (payload == value),
    {
        let ghost initial = value;
        Self::new_with_predicate(
            value,
            Ghost(namespace),
            Ghost(|_: T| true),
            Ghost(None),
            Ghost(|payload: T, owner: Option<ReleaseOwner>| owner.is_none() ==> payload == initial),
            Tracked(None),
            Ghost(|_: T| None),
        )
    }

    #[allow(unused_mut, reason = "the constructor moves the erased permission into the flag")]
    pub(in crate::sync) const fn new_with_predicate(
        value: T,
        Ghost(namespace): Ghost<int>,
        Ghost(predicate): Ghost<spec_fn(T) -> bool>,
        Ghost(registry): Ghost<Option<InstanceId>>,
        Ghost(release): Ghost<spec_fn(T, Option<ReleaseOwner>) -> bool>,
        occupancy: Tracked<Option<SlotToken>>,
        Ghost(identity): Ghost<spec_fn(T) -> Option<nat>>,
    ) -> (cell: Self)
        requires predicate(value), release(value, None),
            occupancy@.is_some() ==> occupancy@.unwrap().holds_slot(occupancy@.unwrap().instance_id())
                && occupancy@.unwrap().value() == identity(value),
        ensures
            cell.intact(),
            cell.namespace() == namespace,
            cell.registry() == registry,
            cell.occupant_owner() == if occupancy@.is_some() { Some(occupancy@.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] cell.payload_identity(value) == identity(value),
            forall|payload: T| #[trigger] cell.valid(payload) == predicate(payload),
            forall|payload: T, owner: Option<ReleaseOwner>| #[trigger] cell.valid_release(payload, owner) == release(payload, owner),
    {
        let mut value = ClaimPayload::initialize(value);
        let tracked permission = value.initialized.borrow_mut().tracked_take();
        let claimed = ClaimFlag::new(Tracked(permission), Ghost(namespace), Ghost(predicate), Ghost(registry), Ghost(release), occupancy, Ghost(identity));
        Self { claimed, value }
    }

    /// What an attempt to claim this slot returned, from the view before it to the view after it.
    pub open spec fn claim_outcome(
        &self,
        (guard, attempt, thread, failed): (Option<ClaimGuard<'_, T>>, Event, IsThread, Option<FailedRead>),
        before: ThreadView,
        after: ThreadView,
    ) -> bool {
        &&& guard.is_some() ==> {
            &&& guard.unwrap().cell() == self
            &&& guard.unwrap().active()
            &&& self.valid(*guard.unwrap().payload_value())
            &&& guard.unwrap().ready(after)
            &&& guard.unwrap().claim_view().contains(after)
            &&& attempt.kind() == (EventKind::Write {
                location: self.location(), timestamp: guard.unwrap().claim_timestamp(), seq_cst: true,
            })
            &&& self.timestamp(before).is_some()
                ==> self.timestamp(before).unwrap() < guard.unwrap().claim_timestamp()
        }
        &&& after.contains(before)
        &&& guard.is_none() == failed.is_some()
        &&& failed.is_some() ==> self.witnesses_failure(failed.unwrap(), attempt)
        &&& guard.is_none() ==> match attempt.kind() {
            EventKind::FailedCas { location, .. } => location == self.location(),
            _ => false,
        }
        &&& attempt.occurred()
        &&& attempt.execution() == execution()
        &&& attempt.thread() == thread@
    }

    #[doc(hidden)]
    #[inline]
    pub fn try_claim_event<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((guard, attempt, thread, failed): ClaimAttempt<'a, T>)
        requires self.wf(),
        ensures
            self.claim_outcome((guard, attempt@, thread@, failed@), old(view)@, final(view)@),
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut visit: Visit;
        proof { visit = Tracked(None); }
        self.try_claim_visiting(order, Tracked(view), Tracked(&mut visit))
    }

    /// As [`try_claim_event`](Self::try_claim_event), for a slot that has an occupant owner: a claim
    /// leaves the caller's visit in the slot until the guard is released.
    #[inline]
    pub(in crate::sync) fn try_claim_visiting<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(visit): Tracked<&mut Visit>,
    ) -> ((guard, attempt, thread, failed): ClaimAttempt<'a, T>)
        requires self.intact(), self.lends(old(visit)@),
        ensures
            final(visit)@ == if guard.is_some() { None } else { old(visit)@ },
            self.claim_outcome((guard, attempt@, thread@, failed@), old(view)@, final(view)@),
            guard.is_some() ==> guard.unwrap().custody_matches(),
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (claimed, token, attempt, thread, failed, occupancy) = self.claimed.claim(order, Tracked(view), Tracked(visit));
        if claimed {
            (Some(ClaimGuard { cell: self, marker: PhantomData, token: GuardToken(token), occupancy }), attempt, thread, failed)
        } else {
            (None, attempt, thread, failed)
        }
    }
}

impl<T> ClaimGuard<'_, T> {
    pub closed spec fn cell(&self) -> &ClaimCell<T> {
        self.cell
    }

    pub closed spec fn active(&self) -> bool {
        &&& self.holds_payload()
        &&& self.occupancy@.is_some() == self.cell.occupant_owner().is_some()
        &&& self.occupancy@.is_some() ==> self.occupancy@.unwrap().holds_slot(self.cell.occupant_owner().unwrap())
    }

    pub(in crate::sync) closed spec fn occupancy(&self) -> Option<SlotToken> {
        self.occupancy@
    }

    pub(in crate::sync) open spec fn custody_matches(&self) -> bool {
        self.occupancy().is_some() ==> self.occupancy().unwrap().value() == self.cell().payload_identity(*self.payload_value())
    }

    pub(in crate::sync) proof fn tracker_matches_cell(&self)
        requires self.active(),
        ensures
            self.occupancy().is_some() == self.cell().occupant_owner().is_some(),
            self.occupancy().is_some() ==> self.occupancy().unwrap().holds_slot(self.cell().occupant_owner().unwrap()),
    {}

    #[inline]
    pub(in crate::sync) fn tracker(&mut self) -> (tracker: Tracked<&mut SlotToken>)
        requires old(self).active(), old(self).occupancy().is_some(),
        ensures
            final(self).cell() == old(self).cell(),
            final(self).payload_value() == old(self).payload_value(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            final(self).active() == final(tracker@).holds_slot(old(self).cell().occupant_owner().unwrap()),
            final(self).occupancy().is_some(),
            *tracker@ == old(self).occupancy().unwrap(),
            *final(tracker@) == final(self).occupancy().unwrap(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.occupancy.borrow_mut().tracked_borrow_mut())
    }

    pub closed spec fn payload_value(&self) -> &T {
        self.token.0@.unwrap().1.value()
    }

    pub closed spec fn claim_timestamp(&self) -> nat {
        self.token.0@.unwrap().0.value().0
    }

    pub closed spec fn claim_view(&self) -> ThreadView {
        self.token.0@.unwrap().0.value().1
    }

    pub proof fn acquire_includes_release(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked message: &ReleasedMessage,
        write: Event,
    )
        requires
            self.active(),
            self.cell().witnesses_release(*message, write),
            message.element().stamp < self.claim_timestamp(),
        ensures self.claim_view().contains(message.element().view),
        opens_invariants [self.cell().namespace()]
    {
        let tracked (ref held, _) = *self.token.0.borrow().tracked_borrow();
        self.cell.claimed.acquire_includes_release(credit, held, message, write);
    }

    pub open spec fn ready(&self, view: ThreadView) -> bool {
        &&& self.cell().timestamp(view).is_some()
        &&& self.claim_timestamp() <= self.cell().timestamp(view).unwrap()
        &&& view.contains(self.claim_view())
    }

    #[inline]
    pub(super) fn borrow_payload(&self) -> (value: &T)
        ensures *value == *self.payload_value(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        let view = self.use_view();
        let tracked held = self.token.0.borrow().tracked_borrow();
        self.cell.value.borrow(Tracked(held), view)
    }

    #[inline]
    pub(super) fn borrow_payload_mut(&mut self) -> (value: &mut T)
        ensures
            final(self).active() == old(self).active(),
            final(self).occupancy() == old(self).occupancy(),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).payload_value(),
            *final(value) == *final(self).payload_value(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let view = self.use_view();
        self.borrow_payload_mut_with_view(view)
    }

    #[inline]
    pub(in crate::sync) fn borrow_payload_mut_with_view(
        &mut self,
        Tracked(view): Tracked<ViewSeen>,
    ) -> (value: &mut T)
        requires old(self).ready(view@),
        ensures
            final(self).active() == old(self).active(),
            final(self).ready(view@),
            final(self).occupancy() == old(self).occupancy(),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).payload_value(),
            *final(value) == *final(self).payload_value(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.cell.value.borrow_mut(&mut self.token, Tracked(view))
    }

    #[inline]
    pub(in crate::sync) fn release_with_view(
        self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
        Tracked(visit): Tracked<&mut Visit>,
    ) -> ((write, message): (Ghost<Event>, Tracked<ReleasedMessage>))
        requires self.active(), self.ready(view@), self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(owner)), !owner.is_registration(),
            self.custody_matches(),
        ensures
            self.cell().lends(final(visit)@),
            self.cell().witnesses_release(message@, write@),
            self.claim_timestamp() < message@.element().stamp,
            message@.element().owner == owner,
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            message@.element().view.contains(view@),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        let (cell, mut token, mut occupancy) = self.into_parts();
        let tracked mut view = view;
        let (write, _, message, _) = release_parts_with_view(
            cell, &mut token, &mut occupancy, order, Tracked(&mut view), Ghost(owner), Tracked(None),
        );
        proof { tracked_swap(visit.borrow_mut(), occupancy.borrow_mut()); }
        (write, message)
    }

    #[doc(hidden)]
    #[inline]
    pub fn release_seq_cst_event(self, order: &mut LocalOrder)
        -> ((unlock, fence, thread, view, message): StandaloneRelease)
        requires
            self.active(),
            self.cell().wf(),
            self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            self.cell().witnesses_release(message@, unlock@),
            unlock@.occurred(),
            fence@.occurred(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == execution(),
            fence@.kind() == EventKind::Fence,
            fence@.thread() == thread@@,
            final(order).last() == Some(fence@),
            sequenced_before(unlock@, fence@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(view@@).is_some()
                    && timestamp <= self.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        proof { self.tracker_matches_cell(); }
        let view = self.use_view();
        let tracked mut visit: Visit;
        proof { visit = Tracked(None); }
        let (unlock, fence, thread, view, message, _) = self.release_seq_cst_with_view(order, view, Ghost(ReleaseOwner::standalone()), Tracked(None), Tracked(&mut visit));
        (unlock, fence, thread, view, message)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_with_view(
        self,
        order: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
        site: Tracked<Option<ReleaseSite>>,
        Tracked(visit): Tracked<&mut Visit>,
    )
        -> ((unlock, fence, thread, view, message, recorded): FencedRelease)
        requires self.active(), self.ready(initial_view@), self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(owner)),
            self.cell().valid_site(owner, site@), self.custody_matches(),
        ensures
            self.cell().lends(final(visit)@),
            view@@.contains(initial_view@),
            self.cell().witnesses_release(message@, unlock@),
            message@.element().owner == owner,
            recorded@.is_some() == site@.is_some(),
            recorded@.is_some() ==> {
                &&& Some(recorded@.unwrap().instance_id()) == self.cell().registry()
                &&& recorded@.unwrap().element() == (owner.operation, Some(message@.element()))
            },
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            unlock@.occurred(),
            fence@.occurred(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == execution(),
            fence@.kind() == EventKind::Fence,
            fence@.thread() == thread@@,
            final(order).last() == Some(fence@),
            sequenced_before(unlock@, fence@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(view@@).is_some()
                    && timestamp <= self.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let (cell, mut token, mut occupancy) = self.into_parts();
        let tracked mut current_view = initial_view;
        let (unlock, _releasing, message, recorded) = release_parts_with_view(
            cell, &mut token, &mut occupancy, order, Tracked(&mut current_view), Ghost(owner), site,
        );
        let ghost released_at = current_view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut current_view));
        proof {
            _releasing.get().agrees(_fencing.get());
            cell.claimed.timestamp_monotone(released_at, current_view@);
        }
        proof { tracked_swap(visit.borrow_mut(), occupancy.borrow_mut()); }
        (unlock, barrier, _fencing, Tracked(current_view), message, recorded)
    }
}

#[inline]
pub(super) fn release_parts<T>(
    cell: &ClaimCell<T>,
    token: &mut GuardToken<T>,
    occupancy: &mut Tracked<Option<SlotToken>>,
    Tracked(view): Tracked<ViewSeen>,
    order: &mut LocalOrder,
) -> ((unlock, thread, seen): (Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>))
    requires
        cell.intact(),
        old(token).0@.is_some(),
        cell.claimed.owns(old(token).0@.unwrap().0),
        old(token).0@.unwrap().1.id() == cell.value.id(),
        cell.timestamp(view@).is_some(),
        old(token).0@.unwrap().0.value().0 <= cell.timestamp(view@).unwrap(),
        view@.contains(old(token).0@.unwrap().0.value().1),
        cell.valid(*old(token).0@.unwrap().1.value()),
        cell.valid_release(*old(token).0@.unwrap().1.value(), Some(ReleaseOwner::standalone())),
        old(occupancy)@.is_some() == cell.occupant_owner().is_some(),
        old(occupancy)@.is_some() ==> {
            &&& old(occupancy)@.unwrap().holds_slot(cell.occupant_owner().unwrap())
            &&& old(occupancy)@.unwrap().value() == cell.payload_identity(*old(token).0@.unwrap().1.value())
        },
    ensures
        final(token).0@.is_none(),
        unlock@.occurred(),
        unlock@.execution() == execution(),
        unlock@.thread() == thread@@,
        final(order).last() == Some(unlock@),
        match unlock@.kind() {
            EventKind::Write { location, timestamp, seq_cst } =>
                location == cell.location()
                && old(token).0@.unwrap().0.value().0 < timestamp
                && !seq_cst
                && cell.timestamp(seen@@).is_some()
                && timestamp <= cell.timestamp(seen@@).unwrap(),
            _ => false,
        },
    opens_invariants [cell.namespace()]
    no_unwind
{
    let tracked mut view = view;
    let (unlock, thread, _, _) = release_parts_with_view(
        cell, token, occupancy, order, Tracked(&mut view), Ghost(ReleaseOwner::standalone()), Tracked(None),
    );
    (unlock, thread, Tracked(view))
}

#[inline]
fn release_parts_with_view<T>(
    cell: &ClaimCell<T>,
    _token: &mut GuardToken<T>,
    _occupancy: &mut Tracked<Option<SlotToken>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<&mut ViewSeen>,
    Ghost(owner): Ghost<ReleaseOwner>,
    site: Tracked<Option<ReleaseSite>>,
) -> ((unlock, thread, message, recorded): FlagRelease)
    requires
        cell.intact(),
        old(_token).0@.is_some(),
        cell.claimed.owns(old(_token).0@.unwrap().0),
        old(_token).0@.unwrap().1.id() == cell.value.id(),
        cell.timestamp(old(view)@).is_some(),
        old(_token).0@.unwrap().0.value().0 <= cell.timestamp(old(view)@).unwrap(),
        old(view)@.contains(old(_token).0@.unwrap().0.value().1),
        cell.valid(*old(_token).0@.unwrap().1.value()),
        cell.valid_release(*old(_token).0@.unwrap().1.value(), Some(owner)),
        cell.valid_site(owner, site@),
        old(_occupancy)@.is_some() == cell.occupant_owner().is_some(),
        old(_occupancy)@.is_some() ==> {
            &&& old(_occupancy)@.unwrap().holds_slot(cell.occupant_owner().unwrap())
            &&& old(_occupancy)@.unwrap().value() == cell.payload_identity(*old(_token).0@.unwrap().1.value())
        },
    ensures
        final(_token).0@.is_none(),
        cell.lends(final(_occupancy)@),
        final(view)@.contains(old(view)@),
        cell.witnesses_release(message@, unlock@),
        old(_token).0@.unwrap().0.value().0 < message@.element().stamp,
        message@.element().owner == owner,
        recorded@.is_some() == site@.is_some(),
        recorded@.is_some() ==> {
            &&& Some(recorded@.unwrap().instance_id()) == cell.registry()
            &&& recorded@.unwrap().element() == (owner.operation, Some(message@.element()))
        },
        message@.element().acquired == old(_token).0@.unwrap().0.value(),
        message@.element().view == final(view)@,
        unlock@.occurred(),
        unlock@.execution() == execution(),
        unlock@.thread() == thread@@,
        final(order).last() == Some(unlock@),
        match unlock@.kind() {
            EventKind::Write { location, timestamp, seq_cst } =>
                location == cell.location()
                && old(_token).0@.unwrap().0.value().0 < timestamp
                && !seq_cst
                && cell.timestamp(final(view)@).is_some()
                && timestamp <= cell.timestamp(final(view)@).unwrap(),
            _ => false,
        },
    opens_invariants [cell.namespace()]
    no_unwind
{
    let tracked custody = _token.0.borrow_mut().tracked_take();
    cell.claimed.release(order, Tracked(view), Tracked(custody), Ghost(owner), site, Tracked(_occupancy))
}

impl<T> Deref for ClaimGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> (value: &T)
        ensures *value == *self.payload_value(),
    {
        self.borrow_payload()
    }
}

impl<T> DerefMut for ClaimGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> (value: &mut T)
        ensures
            final(self).active() == old(self).active(),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).payload_value(),
            *final(value) == *final(self).payload_value(),
    {
        self.borrow_payload_mut()
    }
}

} // verus!

#[verus_verify]
impl<T> ClaimCell<T> {
    /// A free cell holding `value`.
    #[verus_spec(cell =>
        with Ghost(namespace): Ghost<int>
        ensures
            cell.wf(),
            cell.namespace() == namespace,
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] cell.valid_release(payload, Some(owner)),
            forall|payload: T| #[trigger] cell.valid_release(payload, None) == (payload == value),
    )]
    pub const fn new(value: T) -> Self {
        #[allow(
            unused_mut,
            reason = "Verus assigns the caller namespace in proof mode"
        )]
        let mut ns = verus_exec_expr! { Ghost(0int) };
        proof! { *ns.borrow_mut() = namespace; }
        Self::new_with_namespace(value, ns)
    }

    /// Claims the state or returns `None` after reading a claimed flag. The flag may change before
    /// the call returns. Never waits.
    #[inline]
    #[verus_spec(guard =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> outcome: Tracked<(Ghost<Event>, IsThread, Option<FailedRead>)>
        requires self.wf(),
        ensures
            self.claim_outcome((guard, outcome@.0@, outcome@.1, outcome@.2), old(view)@, final(view)@),
    )]
    pub fn try_claim(&self) -> Option<ClaimGuard<'_, T>> {
        let mut order = LocalOrder::begin();
        let (guard, _attempt, _thread, _failed) =
            verus_exec_expr! { self.try_claim_event(&mut order, Tracked(view)) };
        proof_decl! {
            let tracked outcome = (_attempt, _thread.get(), _failed.get());
        }
        proof_with! { |= Tracked(outcome) }
        guard
    }

    /// Whether a claim is held now; a hint, since it may change before the caller acts on it.
    #[inline]
    #[verus_spec(claimed =>
        with Tracked(prior): Tracked<Option<ViewSeen>>
            -> outcome: Tracked<(FlagRead, ViewSeen)>
        requires self.intact(),
        ensures
            outcome@.0.instance_id() == self.proof_instance(),
            outcome@.0.element().1 == claimed,
            self.timestamp(outcome@.1@).is_some(),
            outcome@.0.element().0 <= self.timestamp(outcome@.1@).unwrap(),
            prior.is_some() ==> outcome@.1@.contains(prior.unwrap()@),
            prior.is_some() && self.timestamp(prior.unwrap()@).is_some()
                ==> self.timestamp(prior.unwrap()@).unwrap() <= outcome@.0.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub fn is_claimed(&self) -> bool {
        let (claimed, _observed, _seen) =
            verus_exec_expr! { self.claimed.is_claimed(Tracked(prior)) };
        proof_decl! {
            let tracked outcome = (_observed.get(), _seen.get());
        }
        proof_with! { |= Tracked(outcome) }
        claimed
    }

    /// The state, for the cell's exclusive owner.
    #[inline]
    #[verus_spec(value =>
        opens_invariants none
        no_unwind
    )]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// The state, for the cell's owner.
    #[inline]
    #[verus_spec(value =>
        opens_invariants none
        no_unwind
    )]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

#[verus_verify]
impl<T: Default> Default for ClaimCell<T> {
    #[verus_spec(cell =>
        ensures
            cell.wf(),
            cell.namespace() == 0,
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: ReleaseOwner| #[trigger] cell.valid_release(payload, Some(owner)),
    )]
    fn default() -> Self {
        proof_with! { Ghost(0) }
        Self::new(T::default())
    }
}

#[verus_verify]
impl<T> ClaimGuard<'_, T> {
    /// Gives the claim back with a release store followed by a sequentially consistent fence.
    /// The fence orders the release before later rechecks.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the release receipts to the unit return"
    )]
    #[verus_spec(_ =>
        with -> outcome: Tracked<(Ghost<Event>, Ghost<Event>, IsThread, ViewSeen, ReleasedMessage)>
        requires
            self.active(),
            self.cell().wf(),
            self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            self.cell().witnesses_release(outcome@.4, outcome@.0@),
            outcome@.0@.occurred(),
            outcome@.1@.occurred(),
            outcome@.0@.execution() == outcome@.1@.execution(),
            outcome@.1@.execution() == execution(),
            outcome@.1@.kind() == EventKind::Fence,
            outcome@.1@.thread() == outcome@.2@,
            sequenced_before(outcome@.0@, outcome@.1@),
            match outcome@.0@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(outcome@.3@).is_some()
                    && timestamp <= self.cell().timestamp(outcome@.3@).unwrap(),
                _ => false,
            },
    )]
    pub fn release_seq_cst(self) {
        let mut order = LocalOrder::begin();
        let (_unlock, _fence, _thread, _view, _message) = self.release_seq_cst_event(&mut order);
        proof_decl! {
            let tracked outcome = (_unlock, _fence, _thread.get(), _view.get(), _message.get());
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }
}

// The guard token is erased proof state; moving `ClaimGuard` moves only `&ClaimCell<T>` and never moves `T`.
impl<T> Unpin for GuardToken<T> {}

#[allow(
    dead_code,
    reason = "checks public ClaimCell, UnsharedClaimCell, and ClaimGuard contracts end-to-end"
)]
#[verus_verify]
#[verus_spec(
    requires true,
    ensures true,
)]
fn check_public_claim_cell<T>(initial: T, replacement: T) {
    let mut fresh = UnsharedClaimCell::new(initial, verus_exec_expr! { Ghost(0int) });
    let mut order = LocalOrder::begin();
    proof_decl! {
        let tracked mut view = ViewSeen::new();
    }
    let (mut guard, _, _) = verus_exec_expr! { fresh.claim_first(&mut order, Tracked(&mut view)) };
    proof! {
        assert(*guard.payload_value() == initial);
    }
    let _initial_ref = &*guard;
    proof! {
        assert(*_initial_ref == initial);
    }
    *guard = replacement;
    proof! {
        assert(*guard.payload_value() == replacement);
    }
    proof_decl! {
        let tracked release_outcome: (Ghost<Event>, Ghost<Event>, IsThread, ViewSeen, ReleasedMessage);
    }
    {
        proof_with! { => Tracked(release_outcome) }
        guard.release_seq_cst();
    }
    let mut cell = fresh.into_shared();
    proof_decl! {
        let tracked read_outcome: (FlagRead, ViewSeen);
    }
    let _claimed = {
        proof_with! { Tracked(Some(release_outcome.3)) => Tracked(read_outcome) }
        cell.is_claimed()
    };
    proof! {
        assert(read_outcome.0.element().1 == _claimed);
    }
    {
        proof_decl! {
            let tracked mut claim_view = read_outcome.1;
            let tracked claim_outcome: (Ghost<Event>, IsThread, Option<FailedRead>);
        }
        let second = {
            proof_with! { Tracked(&mut claim_view) => Tracked(claim_outcome) }
            cell.try_claim()
        };
        #[allow(
            clippy::unnecessary_unwrap,
            reason = "Option::unwrap avoids a Verus guarded enum-move assume"
        )]
        if second.is_some() {
            let second_guard = second.unwrap();
            proof_decl! {
                let tracked second_release: (Ghost<Event>, Ghost<Event>, IsThread, ViewSeen, ReleasedMessage);
            }
            proof_with! { => Tracked(second_release) }
            second_guard.release_seq_cst();
        }
    }
    let _mut_ref = cell.get_mut();
    let _owned = cell.into_inner();
}
