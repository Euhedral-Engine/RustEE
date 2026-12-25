// verus: proven
//! Binds the claim token to the Rust guard and consumes it through the native release.

use super::flag::{ClaimFlag, FlagRelease};
#[cfg(verus_keep_ghost)]
use super::slot_occupancy::SlotSide;
use super::{
    ClaimCell, ClaimGuard, ClaimPayload, ClaimToken, FailedRead, IsThread, PayloadPointsTo,
    RecordedSite, ReleaseOwner, ReleaseSite, ReleasedMessage,
};
use super::{SlotToken, Visit};
use core::marker::PhantomData;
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

type ClaimAttempt<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>, Tracked<Option<FailedRead>>);
type StandaloneRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>);
type FencedRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>, Tracked<Option<RecordedSite>>);

impl<T> ClaimCell<T> {
    /// The cell's own proof state fits together.
    pub closed spec fn intact(&self) -> bool {
        self.claimed.wf() && self.claimed.payload() == self.value.id()
    }

    /// Intact, and anyone may claim it: no occupant owner asks for a visit.
    pub open(in crate::sync) spec fn wf(&self) -> bool {
        self.intact() && self.occupant_owner().is_none()
    }

    pub(in crate::sync) open spec fn lends(&self, visit: Option<SlotToken>) -> bool {
        &&& visit.is_some() == self.occupant_owner().is_some()
        &&& visit.is_some() ==> visit.unwrap().holds_visit(self.occupant_owner().unwrap())
    }

    pub closed spec fn namespace(&self) -> int {
        self.claimed.namespace()
    }

    pub(in crate::sync) closed spec fn location(&self) -> vstd::cell::CellId {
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

    pub(in crate::sync) closed spec fn proof_instance(&self) -> InstanceId {
        self.claimed.proof_instance()
    }

    pub(in crate::sync) proof fn failure_witness_identity(&self, witness: FailedRead, attempt: Event)
        ensures self.witnesses_failure(witness, attempt) == (
            witness.instance_id() == self.proof_instance()
            && attempt.occurred()
            && attempt.execution() == execution()
            && attempt.kind() == (EventKind::FailedCas { location: self.location(), source: witness.element() })
        ),
    {
        self.claimed.failure_witness_identity(witness, attempt);
    }

    pub(in crate::sync) proof fn release_witness_identity(&self, witness: ReleasedMessage, write: Event)
        ensures self.witnesses_release(witness, write) == (
            witness.instance_id() == self.proof_instance()
            && write.occurred()
            && write.execution() == execution()
            && write.kind() == (EventKind::Write { location: self.location(), timestamp: witness.element().stamp, seq_cst: false })
        ),
    {
        self.claimed.release_witness_identity(witness, write);
    }

    pub(in crate::sync) closed spec fn witnesses_failure(&self, witness: FailedRead, attempt: Event) -> bool {
        self.claimed.witnesses_failure(witness, attempt)
    }

    pub(in crate::sync) proof fn read_failed_source(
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

    pub(in crate::sync) closed spec fn witnesses_release(&self, message: ReleasedMessage, write: Event) -> bool {
        self.claimed.witnesses_release(message, write)
    }

    pub(in crate::sync) closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.claimed.timestamp(view)
    }

    pub(in crate::sync) proof fn timestamp_monotone(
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

    pub(in crate::sync) closed spec fn occupant_owner(&self) -> Option<InstanceId> {
        self.claimed.occupant_owner()
    }

    pub(in crate::sync) closed spec fn payload_identity(&self, value: T) -> Option<nat> {
        self.claimed.payload_identity(value)
    }

    pub(in crate::sync) closed spec fn registry(&self) -> Option<InstanceId> {
        self.claimed.registry()
    }

    pub(in crate::sync) closed spec fn valid_release(&self, value: T, owner: Option<ReleaseOwner>) -> bool {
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

    pub(in crate::sync) closed spec fn valid(&self, value: T) -> bool {
        self.claimed.valid(value)
    }

    pub(in crate::sync) const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures
            cell.wf(),
            cell.namespace() == namespace,
            cell.occupant_owner().is_none(),
            forall|payload: T| #[trigger] cell.valid(payload),
            forall|payload: T, owner: Option<ReleaseOwner>| #[trigger] cell.valid_release(payload, owner),
    {
        Self::new_with_predicate(value, Ghost(namespace), Ghost(|_: T| true), Ghost(None), Ghost(|_: T, _: Option<ReleaseOwner>| true), Tracked(None), Ghost(|_: T| None))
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
    pub(in crate::sync) open spec fn claim_outcome(
        &self,
        (guard, attempt, thread, failed): (Option<ClaimGuard<'_, T>>, Event, IsThread, Option<FailedRead>),
        before: ThreadView,
        after: ThreadView,
    ) -> bool {
        &&& guard.is_some() ==> {
            &&& guard.unwrap().cell() == self
            &&& guard.unwrap().active()
            &&& self.valid(*guard.unwrap().payload_value())
            &&& guard.unwrap().custody_matches()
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

    #[inline]
    pub(in crate::sync) fn try_claim_event<'a>(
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
    pub(in crate::sync) closed spec fn cell(&self) -> &ClaimCell<T> {
        self.cell
    }

    pub(in crate::sync) closed spec fn active(&self) -> bool {
        &&& self.cell.intact()
        &&& self.token.0@.is_some()
        &&& self.cell.claimed.owns(self.token.0@.unwrap().0)
        &&& self.token.0@.unwrap().1.id() == self.cell.value.id()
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

    pub(in crate::sync) closed spec fn payload_value(&self) -> &T {
        self.token.0@.unwrap().1.value()
    }

    pub(in crate::sync) closed spec fn claim_timestamp(&self) -> nat {
        self.token.0@.unwrap().0.value().0
    }

    pub(in crate::sync) closed spec fn claim_view(&self) -> ThreadView {
        self.token.0@.unwrap().0.value().1
    }

    pub(in crate::sync) proof fn acquire_includes_release(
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

    pub(in crate::sync) open spec fn ready(&self, view: ThreadView) -> bool {
        &&& self.cell().timestamp(view).is_some()
        &&& self.claim_timestamp() <= self.cell().timestamp(view).unwrap()
        &&& view.contains(self.claim_view())
    }

    #[inline]
    pub(super) fn borrow_payload(&self) -> (value: &T)
        requires self.active(),
        ensures *value == *self.token.0@.unwrap().1.value(),
        opens_invariants none
        no_unwind
    {
        let view = self.use_view();
        let tracked held = self.token.0.borrow().tracked_borrow();
        self.cell.value.borrow(Tracked(held), view)
    }

    #[inline]
    pub(super) fn borrow_payload_mut(&mut self) -> (value: &mut T)
        requires old(self).active(),
        ensures
            final(self).active(),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).token.0@.unwrap().1.value(),
            *final(value) == *final(self).token.0@.unwrap().1.value(),
        opens_invariants none
        no_unwind
    {
        let view = self.use_view();
        self.borrow_payload_mut_with_view(view)
    }

    #[inline]
    pub(in crate::sync) fn borrow_payload_mut_with_view(
        &mut self,
        Tracked(view): Tracked<ViewSeen>,
    ) -> (value: &mut T)
        requires old(self).active(), old(self).ready(view@),
        ensures
            final(self).active(),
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
        let tracked held = self.token.0.borrow_mut().tracked_borrow_mut();
        self.cell.value.borrow_mut(Tracked(held), Tracked(view))
    }

    #[inline]
    pub(super) fn release_inner(&mut self, order: &mut LocalOrder)
        -> ((unlock, thread, view): (Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>))
        requires old(self).active(), old(self).cell().valid(*old(self).payload_value()),
            old(self).cell().valid_release(*old(self).payload_value(), Some(ReleaseOwner::standalone())),
            old(self).custody_matches(),
        ensures
            final(self).token.0@.is_none(),
            final(self).cell() == old(self).cell(),
            unlock@.occurred(),
            unlock@.execution() == execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == old(self).cell().claimed.loc()
                    && old(self).token.0@.unwrap().0.value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(view@@).is_some()
                    && timestamp <= old(self).cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let Tracked(mut view) = self.use_view();
        let (unlock, thread, _, _) = self.release_inner_with_view(order, Tracked(&mut view), Ghost(ReleaseOwner::standalone()), Tracked(None));
        (unlock, thread, Tracked(view))
    }

    #[inline]
    fn release_inner_with_view(
        &mut self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
        site: Tracked<Option<ReleaseSite>>,
    ) -> ((unlock, thread, message, recorded): FlagRelease)
        requires old(self).active(), old(self).ready(old(view)@), old(self).cell().valid(*old(self).payload_value()),
            old(self).cell().valid_release(*old(self).payload_value(), Some(owner)),
            old(self).cell().valid_site(owner, site@), old(self).custody_matches(),
        ensures
            final(self).token.0@.is_none(),
            final(self).cell().lends(final(self).occupancy()),
            final(view)@.contains(old(view)@),
            old(self).cell().witnesses_release(message@, unlock@),
            old(self).claim_timestamp() < message@.element().stamp,
            message@.element().owner == owner,
            recorded@.is_some() == site@.is_some(),
            recorded@.is_some() ==> {
                &&& Some(recorded@.unwrap().instance_id()) == old(self).cell().registry()
                &&& recorded@.unwrap().element() == (owner.operation, Some(message@.element()))
            },
            message@.element().acquired == (old(self).claim_timestamp(), old(self).claim_view()),
            message@.element().view == final(view)@,
            final(self).cell() == old(self).cell(),
            unlock@.occurred(),
            unlock@.execution() == execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == old(self).cell().claimed.loc()
                    && old(self).token.0@.unwrap().0.value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(final(view)@).is_some()
                    && timestamp <= old(self).cell().timestamp(final(view)@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let tracked custody = self.token.0.borrow_mut().tracked_take();
        self.cell.claimed.release(order, Tracked(view), Tracked(custody), Ghost(owner), site, Tracked(&mut self.occupancy))
    }

    #[inline]
    pub(in crate::sync) fn release_with_view(
        mut self,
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
        let tracked mut view = view;
        let (write, _, message, _) = self.release_inner_with_view(order, Tracked(&mut view), Ghost(owner), Tracked(None));
        proof { tracked_swap(visit.borrow_mut(), self.occupancy.borrow_mut()); }
        self.finish_release();
        (write, message)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_event(self, order: &mut LocalOrder)
        -> ((unlock, fence, thread, view, message): StandaloneRelease)
        requires self.active(), self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(ReleaseOwner::standalone())),
            self.custody_matches(),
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
        let view = self.use_view();
        let tracked mut visit: Visit;
        proof { visit = Tracked(None); }
        let (unlock, fence, thread, view, message, _) = self.release_seq_cst_with_view(order, view, Ghost(ReleaseOwner::standalone()), Tracked(None), Tracked(&mut visit));
        (unlock, fence, thread, view, message)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_with_view(
        mut self,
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
        let tracked mut current_view = initial_view;
        let (unlock, _releasing, message, recorded) = self.release_inner_with_view(order, Tracked(&mut current_view), Ghost(owner), site);
        let ghost released_at = current_view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut current_view));
        proof {
            _releasing.get().agrees(_fencing.get());
            self.cell.claimed.timestamp_monotone(released_at, current_view@);
        }
        proof { tracked_swap(visit.borrow_mut(), self.occupancy.borrow_mut()); }
        self.finish_release();
        (unlock, barrier, _fencing, Tracked(current_view), message, recorded)
    }


}

} // verus!

// The guard token is erased proof state; moving `ClaimGuard` moves only `&ClaimCell<T>` and never moves `T`.
impl<T> Unpin for GuardToken<T> {}
