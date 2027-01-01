// verus: proven
//! Binds the claim token to the Rust guard and consumes it through the native release.

#[cfg(verus_keep_ghost)]
use super::flag::ViewPredicate;
use super::flag::{ClaimCursor, ClaimFlag, FlagRelease, Previous, ReleaseValue};
#[cfg(verus_keep_ghost)]
use super::slot_occupancy::SlotSide;
use super::{
    ClaimCell, ClaimGuard, ClaimPayload, ClaimToken, FailedRead, IsThread, PayloadPointsTo,
    RecordedSite, ReleaseOwner, ReleaseSite, ReleasedMessage, UnsharedMode,
};
#[cfg(verus_keep_ghost)]
use super::{FlagRead, ReleaseData};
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
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

#[repr(transparent)]
#[verifier::reject_recursive_types(T)]
pub(super) struct GuardToken<T>(pub(super) Tracked<Option<(ClaimToken, PayloadPointsTo<T>)>>);

pub type ClaimAttempt<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>, Tracked<Option<FailedRead>>);
pub type StandaloneRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>);
type FencedRelease<T> = (
    Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>,
    Tracked<Option<RecordedSite>>, Tracked<ReleaseValue<T>>,
);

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
        &&& self.cell.shared_access()
        &&& self.unshared@.is_some()
        &&& self.unshared@.unwrap().instance_id() == self.cell.proof_instance()
        &&& (forall|payload: T| #[trigger] self.cell.valid(payload))
        &&& (forall|payload: T, owner: ReleaseOwner| #[trigger] self.cell.valid_release(payload, Some(owner)))
        &&& (forall|payload: T| #[trigger] self.cell.valid_release(payload, None) == (payload == self.initial@))
    }

    pub closed spec fn shared(&self) -> bool {
        &&& self.cell.wf()
        &&& self.cell.shared_access()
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
            Tracked((permission, ViewSeen::new())),
            Ghost(namespace),
            Ghost((|_: T| true, |_: T, _: ThreadView| true)),
            Ghost(None),
            Ghost(|payload: T, owner: Option<ReleaseOwner>| owner.is_none() ==> payload == initial),
            Tracked(None),
            Ghost((|_: T| None, false)),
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
            cell == *self.cell(), cell.shared_access(),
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
            final(self).cell().wf(), final(self).cell().shared_access(),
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
        &&& self.claimed.wf() && self.claimed.payload() == self.value.id()
    }

    /// This standalone cell has no external registry of claim releases.
    pub closed spec fn standalone(&self) -> bool {
        self.wf() && self.registry().is_none()
    }

    pub closed spec fn exclusive(&self) -> bool {
        &&& self.claimed.suspended(self.value.id())
        &&& self.value.initialized@.is_some()
        &&& self.value.initialized@.unwrap().id() == self.value.id()
    }

    pub closed spec fn exclusive_value(&self) -> T {
        *self.value.initialized@.unwrap().value()
    }

    pub proof fn take_back(tracked &mut self, tracked cursor: ClaimCursor<T>, tracked seen: ViewSeen)
        requires old(self).standalone(), old(self).ready(cursor, seen@),
        ensures
            final(self).exclusive(),
            final(self).exclusive_value() == cursor@.unwrap().1.unwrap().0@,
            final(self).location() == old(self).location(),
            final(self).proof_instance() == old(self).proof_instance(),
        opens_invariants [old(self).namespace()]
    {
        let tracked permission = self.claimed.suspend(cursor, seen);
        *self.value.initialized.borrow_mut() = Some(permission);
    }

    pub proof fn lend_again(tracked &mut self)
        requires old(self).exclusive(),
        ensures
            final(self).wf(), final(self).standalone(),
            final(self).location() == old(self).location(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).initial(old(self).exclusive_value()),
            forall|v: T| #[trigger] final(self).valid(v),
            forall|v: T, o: ReleaseOwner| #[trigger] final(self).valid_release(v, Some(o)),
    {
        self.claimed.resume(self.value.initialized.borrow_mut().tracked_take());
    }

    pub closed spec fn shared_access(&self) -> bool {
        self.claimed.shared_access()
    }

    /// A direct mutable borrow can change the value without writing the flag.
    pub closed spec fn local_edit(&self) -> nat {
        self.claimed.local_edit()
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

    pub open spec fn after_release(
        &self,
        write: Previous<'_, T>,
        guard: Option<ClaimGuard<'_, T>>,
        failed: Option<FailedRead>,
    ) -> bool {
        write.is_some() ==> {
            let (message, value) = write.unwrap();
            if guard.is_none() {
                failed.is_some() && failed.unwrap().element() > message.element().stamp
            } else {
                &&& guard.unwrap().claim_timestamp() > message.element().stamp
                &&& guard.unwrap().claim_timestamp() == message.element().stamp + 1
                    ==> *guard.unwrap().payload_value() == value@@
            }
        }
    }

    /// With a release in view, a failed claim or a non-adjacent successor
    /// certifies the intervening claim immediately after the release.
    pub proof fn intervening_claim(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked released: &ReleasedMessage,
        tracked guard: Option<&ClaimGuard<'_, T>>,
        tracked failed: Option<&FailedRead>,
    ) -> (tracked other: FlagRead)
        requires
            self.wf(), released.instance_id() == self.proof_instance(),
            if guard.is_some() {
                &&& guard.unwrap().active()
                &&& guard.unwrap().cell() == self
                &&& guard.unwrap().claim_timestamp() > released.element().stamp + 1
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
        let tracked held = if guard.is_some() {
            Some(&guard.tracked_unwrap().token.0.borrow().tracked_borrow().0)
        } else {
            None
        };
        self.claimed.intervening_claim(credit, released, held, failed)
    }

    pub closed spec fn cursor_id(&self) -> Loc {
        self.claimed.cursor_id()
    }

    pub closed spec fn initial(&self, value: T) -> bool {
        self.claimed.initial(value)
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
        if cursor.is_some() {
            self.ready(cursor.unwrap(), view)
        } else {
            self.shared_access()
        }
    }

    pub open spec fn returning(&self, cursor: Option<ClaimCursor<T>>, claim: nat) -> bool {
        cursor.is_some() ==> cursor.unwrap().id() == self.cursor_id()
            && cursor.unwrap()@ == Some((claim, None))
    }

    /// Later observations preserve the visibility required for an ordered claim.
    pub(in crate::sync) proof fn preserve_ready(&self, cursor: Option<ClaimCursor<T>>, before: ThreadView, after: ThreadView)
        requires self.permits(cursor, before), after.contains(before),
        ensures self.permits(cursor, after),
    {
        if cursor.is_some() {
            self.timestamp_monotone(before, after);
            ThreadView::contains_trans(after, before, cursor.unwrap()@.unwrap().1.unwrap().1);
        }
    }

    pub proof fn take_initial(tracked &mut self, value: T) -> (tracked access: (ViewSeen, ClaimCursor<T>))
        requires old(self).intact(), old(self).initial(value),
        ensures
            final(self).intact(), final(self).wf() == old(self).wf(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|v: T| #[trigger] final(self).payload_identity(v) == old(self).payload_identity(v),
            final(self).location() == old(self).location(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).namespace() == old(self).namespace(),
            final(self).cursor_id() == old(self).cursor_id(),
            final(self).local_edit() == old(self).local_edit(),
            forall|view: ThreadView| #[trigger] final(self).timestamp(view) == old(self).timestamp(view),
            final(self).standalone() == old(self).standalone(),
            forall|v: T, o: Option<ReleaseOwner>| #[trigger] final(self).valid_release(v, o) == old(self).valid_release(v, o),
            forall|v: T| #[trigger] final(self).valid(v) == old(self).valid(v),
            final(self).ready(access.1, access.0@),
            access.1@.unwrap().1.unwrap().0@ == value,
    {
        self.claimed.take_initial(value)
    }

    pub proof fn share_access(tracked &mut self, tracked credit: OpenInvariantCredit, tracked cursor: ClaimCursor<T>)
        requires old(self).intact(), cursor.id() == old(self).cursor_id(),
        ensures
            final(self).intact(), final(self).wf() == old(self).wf(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|v: T| #[trigger] final(self).payload_identity(v) == old(self).payload_identity(v),
            final(self).location() == old(self).location(),
            final(self).proof_instance() == old(self).proof_instance(),
            final(self).namespace() == old(self).namespace(),
            final(self).cursor_id() == old(self).cursor_id(),
            final(self).local_edit() == old(self).local_edit(),
            forall|view: ThreadView| #[trigger] final(self).timestamp(view) == old(self).timestamp(view),
            final(self).standalone() == old(self).standalone(),
            forall|v: T, o: Option<ReleaseOwner>| #[trigger] final(self).valid_release(v, o) == old(self).valid_release(v, o),
            forall|v: T| #[trigger] final(self).valid(v) == old(self).valid(v),
            final(self).shared_access(),
        opens_invariants [old(self).namespace()]
    {
        self.claimed.share_access(credit, cursor);
    }

    /// A standalone cell has no occupant owner that asks for a visit.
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

    pub closed spec fn payload_identity(&self, value: T) -> Option<nat> {
        self.claimed.payload_identity(value)
    }

    pub closed spec fn registry(&self) -> Option<InstanceId> {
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

    pub closed spec fn valid_at(&self, value: T, view: ThreadView) -> bool {
        self.claimed.valid_at(value, view)
    }

    pub(in crate::sync) const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures
            cell.wf(), cell.standalone(), cell.initial(value),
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
            Ghost((|_: T| None, true)),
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
        Ghost(access): Ghost<super::flag::AccessPolicy<T>>,
    ) -> (cell: Self)
        requires predicate(value), release(value, None),
            occupancy@.is_some() ==> occupancy@.unwrap().holds_slot(occupancy@.unwrap().instance_id())
                && occupancy@.unwrap().value() == (access.0)(value),
        ensures
            cell.intact(),
            access.1 ==> cell.initial(value),
            !access.1 ==> cell.shared_access(),
            cell.namespace() == namespace,
            cell.registry() == registry,
            cell.occupant_owner() == if occupancy@.is_some() { Some(occupancy@.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] cell.payload_identity(value) == (access.0)(value),
            forall|payload: T| #[trigger] cell.valid(payload) == predicate(payload),
            forall|payload: T, owner: Option<ReleaseOwner>| #[trigger] cell.valid_release(payload, owner) == release(payload, owner),
    {
        let mut value = ClaimPayload::initialize(value);
        let tracked permission = value.initialized.borrow_mut().tracked_take();
        let claimed = ClaimFlag::new(
            Tracked((permission, ViewSeen::new())), Ghost(namespace), Ghost((predicate, |_: T, _: ThreadView| true)),
            Ghost(registry), Ghost(release), occupancy, Ghost(access),
        );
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
            &&& guard.unwrap().previous_release().is_none()
                == (guard.unwrap().claim_timestamp() == self.local_edit() + 1)
            &&& guard.unwrap().previous_release().is_some() ==> {
                let source = guard.unwrap().previous_release().unwrap();
                &&& source.stamp + 1 == guard.unwrap().claim_timestamp()
                &&& after.contains(source.view)
            }
            &&& guard.unwrap().published() ==> {
                let v = guard.unwrap().publication_view();
                &&& after.contains(v)
                &&& self.valid_at(*guard.unwrap().payload_value(), v)
            }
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
        requires self.wf(), self.shared_access(),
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
        self.try_claim_visiting(order, Tracked(view), Tracked(&mut visit), Tracked(&mut None), Tracked(None))
    }

    /// As [`try_claim_event`](Self::try_claim_event), for a slot that has an occupant owner: a claim
    /// leaves the caller's visit in the slot until the guard is released.
    #[inline]
    pub(in crate::sync) fn try_claim_visiting<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(visit): Tracked<&mut Visit>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
        Tracked(prior): Tracked<Previous<'_, T>>,
    ) -> ((guard, attempt, thread, failed): ClaimAttempt<'a, T>)
        requires self.intact(), self.lends(old(visit)@), self.permits(*old(cursor), old(view)@),
            self.follows(prior, old(view)@),
        ensures
            self.after_release(prior, guard, failed@),
            final(visit)@ == if guard.is_some() { None } else { old(visit)@ },
            self.claim_outcome((guard, attempt@, thread@, failed@), old(view)@, final(view)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& guard.is_some()
                &&& guard.unwrap().claim_timestamp() == old(cursor).unwrap()@.unwrap().0 + 1
                &&& *guard.unwrap().payload_value() == old(cursor).unwrap()@.unwrap().1.unwrap().0@
                &&& self.returning(*final(cursor), guard.unwrap().claim_timestamp())
            },
            guard.is_some() ==> guard.unwrap().custody_matches(),
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (claimed, token, attempt, thread, failed, occupancy) = self.claimed.claim(order, Tracked(view), Tracked(visit), Tracked(cursor), Tracked(prior));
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

    /// The predecessor of this claim, except at construction or after an exclusive edit.
    pub closed spec fn previous_release(&self) -> Option<ReleaseData> {
        if self.claim_timestamp() == self.cell().local_edit() + 1 {
            None
        } else {
            self.token.0@.unwrap().0.value().2
        }
    }

    pub closed spec fn publication_view(&self) -> ThreadView {
        self.cell.claimed.publication_view(self.token.0@.unwrap().0)
    }

    pub open spec fn published(&self) -> bool {
        self.previous_release().is_none() || self.previous_release().unwrap().published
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
        ensures
            self.claim_view().contains(message.element().view),
            self.cell().local_edit() < message.element().stamp && message.element().stamp + 1 == self.claim_timestamp()
                ==> self.previous_release() == Some(message.element()),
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
            !message@.element().published,
            self.claim_timestamp() < message@.element().stamp,
            message@.element().owner == owner,
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            message@.element().view.contains(view@),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        let (cell, mut token, mut occupancy) = self.into_parts();
        let tracked mut view = view;
        let (write, _, message, _, _) = release_parts_with_view(
            cell, &mut token, &mut occupancy, order, Tracked(&mut view), Tracked((Ghost(owner), None, Ghost(false))), Tracked(&mut None),
        );
        proof { tracked_swap(visit.borrow_mut(), occupancy.borrow_mut()); }
        (write, message)
    }

    pub open spec fn fenced_release(
        &self,
        unlock: Event,
        fence: Event,
        thread: IsThread,
        view: ThreadView,
        last: Option<Event>,
    ) -> bool {
        &&& unlock.occurred()
        &&& fence.occurred()
        &&& unlock.execution() == fence.execution()
        &&& fence.execution() == execution()
        &&& fence.kind() == EventKind::Fence
        &&& unlock.thread() == thread@
        &&& fence.thread() == thread@
        &&& last == Some(fence)
        &&& sequenced_before(unlock, fence)
        &&& match unlock.kind() {
            EventKind::Write { location, timestamp, seq_cst } =>
                location == self.cell().location()
                && self.claim_timestamp() < timestamp
                && !seq_cst
                && self.cell().timestamp(view).is_some()
                && timestamp <= self.cell().timestamp(view).unwrap(),
            _ => false,
        }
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
            !message@.element().published,
            self.fenced_release(unlock@, fence@, thread@, view@@, final(order).last()),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        proof { self.tracker_matches_cell(); }
        let view = self.use_view();
        let tracked mut visit: Visit;
        proof { visit = Tracked(None); }
        let (unlock, fence, thread, view, message, _, _) = self.release_seq_cst_with_view(
            order, view, Ghost((ReleaseOwner::standalone(), false)), Tracked(None),
            Tracked(&mut visit), Tracked(&mut None),
        );
        (unlock, fence, thread, view, message)
    }

    #[doc(hidden)]
    #[inline]
    pub fn release_seq_cst_event_with_view(
        self,
        order: &mut LocalOrder,
        Tracked(seen): Tracked<&mut ViewSeen>,
    )
        -> ((unlock, fence, thread, view, message): StandaloneRelease)
        requires
            self.active(),
            self.ready(old(seen)@),
            self.cell().valid_at(*self.payload_value(), old(seen)@),
            self.cell().wf(),
            self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            self.cell().witnesses_release(message@, unlock@),
            message@.element().published,
            message@.element().publication_view == old(seen)@,
            self.cell().local_edit() < message@.element().stamp,
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            message@.element().owner == ReleaseOwner::standalone(),
            message@.element().view.contains(old(seen)@),
            final(seen)@ == view@@,
            final(seen)@.contains(old(seen)@),
            self.fenced_release(unlock@, fence@, thread@, view@@, final(order).last()),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        proof { self.tracker_matches_cell(); }
        let tracked mut visit: Visit;
        proof { visit = Tracked(None); }
        let (unlock, fence, thread, view, message, _, _) = self.release_seq_cst_with_view(
            order, Tracked(*seen), Ghost((ReleaseOwner::standalone(), true)), Tracked(None),
            Tracked(&mut visit), Tracked(&mut None),
        );
        proof { *seen = view.get(); }
        (unlock, fence, thread, view, message)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_with_view(
        self,
        order: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        Ghost(target): Ghost<(ReleaseOwner, bool)>,
        _site: Tracked<Option<ReleaseSite>>,
        Tracked(visit): Tracked<&mut Visit>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
    )
        -> ((unlock, fence, thread, view, message, recorded, released): FencedRelease<T>)
        requires self.active(), self.ready(initial_view@), self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(target.0)),
            self.cell().valid_site(target.0, _site@), self.custody_matches(),
            target.1 ==> self.cell().valid_at(*self.payload_value(), initial_view@),
            self.cell().returning(*old(cursor), self.claim_timestamp()),
        ensures
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& self.cell().ready(final(cursor).unwrap(), view@@)
                &&& final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *self.payload_value()
                &&& final(cursor).unwrap()@.unwrap().0 == message@.element().stamp
            },
            self.cell().lends(final(visit)@),
            self.cell().follows(Some((&message@, &released@)), view@@),
            self.cell().local_edit() < message@.element().stamp,
            message@.element().payload == released@.id(),
            released@@@ == *self.payload_value(),
            view@@.contains(initial_view@),
            self.cell().witnesses_release(message@, unlock@),
            self.claim_timestamp() < message@.element().stamp,
            message@.element().owner == target.0,
            message@.element().published == target.1,
            message@.element().publication_view == initial_view@,
            message@.element().view.contains(initial_view@),
            recorded@.is_some() == _site@.is_some(),
            recorded@.is_some() ==> {
                &&& Some(recorded@.unwrap().instance_id()) == self.cell().registry()
                &&& recorded@.unwrap().element() == (target.0.operation, Some(message@.element()))
            },
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            self.fenced_release(unlock@, fence@, thread@, view@@, final(order).last()),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let (cell, mut token, mut occupancy) = self.into_parts();
        let tracked mut current_view = initial_view;
        let (unlock, _releasing, message, recorded, released) = release_parts_with_view(
            cell, &mut token, &mut occupancy, order, Tracked(&mut current_view), Tracked((Ghost(target.0), _site.get(), Ghost(target.1))), Tracked(cursor),
        );
        let ghost released_at = current_view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut current_view));
        proof {
            _releasing.get().agrees(_fencing.get());
            cell.claimed.timestamp_monotone(released_at, current_view@);
            cell.release_witness_identity(message@, unlock@);
        }
        proof { tracked_swap(visit.borrow_mut(), occupancy.borrow_mut()); }
        (unlock, barrier, _fencing, Tracked(current_view), message, recorded, released)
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
    let (unlock, thread, _, _, _) = release_parts_with_view(
        cell, token, occupancy, order, Tracked(&mut view), Tracked((Ghost(ReleaseOwner::standalone()), None, Ghost(false))), Tracked(&mut None),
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
    Tracked(target): Tracked<(Ghost<ReleaseOwner>, Option<ReleaseSite>, Ghost<bool>)>,
    Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
) -> ((unlock, thread, message, recorded, released): FlagRelease<T>)
    requires
        cell.intact(),
        old(_token).0@.is_some(),
        cell.claimed.owns(old(_token).0@.unwrap().0),
        old(_token).0@.unwrap().1.id() == cell.value.id(),
        cell.timestamp(old(view)@).is_some(),
        old(_token).0@.unwrap().0.value().0 <= cell.timestamp(old(view)@).unwrap(),
        old(view)@.contains(old(_token).0@.unwrap().0.value().1),
        cell.valid(*old(_token).0@.unwrap().1.value()),
        cell.valid_release(*old(_token).0@.unwrap().1.value(), Some(target.0@)),
        target.2@ ==> cell.valid_at(*old(_token).0@.unwrap().1.value(), old(view)@),
        cell.valid_site(target.0@, target.1), cell.returning(*old(cursor), old(_token).0@.unwrap().0.value().0),
        old(_occupancy)@.is_some() == cell.occupant_owner().is_some(),
        old(_occupancy)@.is_some() ==> {
            &&& old(_occupancy)@.unwrap().holds_slot(cell.occupant_owner().unwrap())
            &&& old(_occupancy)@.unwrap().value() == cell.payload_identity(*old(_token).0@.unwrap().1.value())
        },
    ensures
        final(_token).0@.is_none(),
        final(cursor).is_some() == old(cursor).is_some(),
        old(cursor).is_some() ==> {
            &&& cell.ready(final(cursor).unwrap(), final(view)@)
            &&& final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *old(_token).0@.unwrap().1.value()
            &&& final(cursor).unwrap()@.unwrap().0 == message@.element().stamp
        },
        cell.lends(final(_occupancy)@),
        final(view)@.contains(old(view)@),
        cell.witnesses_release(message@, unlock@),
        cell.local_edit() < message@.element().stamp,
        message@.element().payload == released@.id(),
        released@@@ == *old(_token).0@.unwrap().1.value(),
        old(_token).0@.unwrap().0.value().0 < message@.element().stamp,
        message@.element().owner == target.0@,
        recorded@.is_some() == target.1.is_some(),
        recorded@.is_some() ==> {
            &&& Some(recorded@.unwrap().instance_id()) == cell.registry()
            &&& recorded@.unwrap().element() == (target.0@.operation, Some(message@.element()))
        },
        message@.element().acquired == (old(_token).0@.unwrap().0.value().0, old(_token).0@.unwrap().0.value().1),
        message@.element().published == target.2@,
        message@.element().publication_view == old(view)@,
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
    cell.claimed.release(order, Tracked(view), Tracked(custody), Tracked(target), Tracked(_occupancy), Tracked(cursor))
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
    /// A shared cell whose initial value satisfies a predicate at the supplied view.
    #[doc(hidden)]
    #[verus_spec(cell =>
        with Ghost(predicate): Ghost<ViewPredicate<T>>,
            Tracked(initial): Tracked<ViewSeen>, Ghost(namespace): Ghost<int>
        requires predicate(value, initial@),
        ensures
            cell.wf(), cell.standalone(), cell.shared_access(),
            cell.namespace() == namespace,
            forall|v: T| #[trigger] cell.valid(v),
            forall|v: T, owner: ReleaseOwner| #[trigger] cell.valid_release(v, Some(owner)),
            forall|v: T, view: ThreadView| #[trigger] cell.valid_at(v, view) == predicate(v, view),
    )]
    pub fn new_for_view(value: T) -> Self {
        #[allow(
            unused_mut,
            reason = "the constructor moves the erased permission into the flag"
        )]
        let mut payload = ClaimPayload::initialize(value);
        proof_decl! {
            let tracked permission = payload.initialized.borrow_mut().tracked_take();
        }
        let claimed = verus_exec_expr! { ClaimFlag::new(
            Tracked((permission, initial)), Ghost(namespace), Ghost((|_: T| true, predicate)),
            Ghost(None), Ghost(|v: T, owner: Option<ReleaseOwner>| owner.is_none() ==> v == value),
            Tracked(None), Ghost((|_: T| None, false)),
        ) };
        Self {
            claimed,
            value: payload,
        }
    }

    /// A free cell holding `value`.
    #[verus_spec(cell =>
        with Ghost(namespace): Ghost<int>
        ensures
            cell.wf(), cell.standalone(), cell.initial(value),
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
            Tracked(prior): Tracked<Previous<'_, T>>
            -> outcome: Tracked<(Ghost<Event>, IsThread, Option<FailedRead>)>
        requires self.wf(), self.permits(*old(cursor), old(view)@), self.follows(prior, old(view)@),
        ensures
            self.after_release(prior, guard, outcome@.2),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& guard.is_some()
                &&& guard.unwrap().claim_timestamp() == old(cursor).unwrap()@.unwrap().0 + 1
                &&& *guard.unwrap().payload_value() == old(cursor).unwrap()@.unwrap().1.unwrap().0@
                &&& self.returning(*final(cursor), guard.unwrap().claim_timestamp())
            },
            self.claim_outcome((guard, outcome@.0@, outcome@.1, outcome@.2), old(view)@, final(view)@),
    )]
    pub fn try_claim(&self) -> Option<ClaimGuard<'_, T>> {
        let mut order = LocalOrder::begin();
        proof_decl! { let tracked mut visit: Visit; }
        proof! { visit = Tracked(None); }
        let (guard, _attempt, _thread, _failed) = verus_exec_expr! { self.try_claim_visiting(&mut order, Tracked(view), Tracked(&mut visit), Tracked(cursor), Tracked(prior)) };
        proof_decl! {
            let tracked outcome = (_attempt, _thread.get(), _failed.get());
        }
        proof_with! { |= Tracked(outcome) }
        guard
    }

    /// Whether a claim is held now; a hint, since it may change before the caller acts on it.
    #[inline]
    #[verus_spec(claimed =>
        with Tracked(prior): Tracked<Option<ViewSeen>>, Tracked(cursor): Tracked<Option<&ClaimCursor<T>>>
            -> outcome: Tracked<(FlagRead, ViewSeen)>
        requires self.intact(), cursor.is_some() ==> prior.is_some() && self.ready(*cursor.unwrap(), prior.unwrap()@),
        ensures
            cursor.is_some() ==> !claimed && outcome@.0.element().0 == cursor.unwrap()@.unwrap().0,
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
            verus_exec_expr! { self.claimed.is_claimed(Tracked(prior), Tracked(cursor)) };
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
            cell.wf(), cell.standalone(),
            exists|v: T| #[trigger] cell.initial(v),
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
        with Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>> -> outcome: Tracked<(Ghost<Event>, Ghost<Event>, IsThread, ViewSeen, ReleasedMessage, ReleaseValue<T>)>
        requires
            self.cell().returning(*old(cursor), self.claim_timestamp()),
            self.active(),
            self.cell().wf(),
            self.cell().valid(*self.payload_value()),
            self.cell().valid_release(*self.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& self.cell().ready(final(cursor).unwrap(), outcome@.3@)
                &&& final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *self.payload_value()
                &&& final(cursor).unwrap()@.unwrap().0 == outcome@.4.element().stamp
            },
            self.cell().witnesses_release(outcome@.4, outcome@.0@),
            !outcome@.4.element().published,
            self.cell().follows(Some((&outcome@.4, &outcome@.5)), outcome@.3@),
            outcome@.5@@ == *self.payload_value(),
            self.claim_timestamp() < outcome@.4.element().stamp,
            outcome@.0@.occurred(),
            outcome@.1@.occurred(),
            outcome@.0@.execution() == outcome@.1@.execution(),
            outcome@.1@.execution() == execution(),
            outcome@.1@.kind() == EventKind::Fence,
            outcome@.0@.thread() == outcome@.2@,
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
        proof! { self.tracker_matches_cell(); }
        let view = self.use_view();
        proof_decl! { let tracked mut visit: Visit; }
        proof! { visit = Tracked(None); }
        let (_unlock, _fence, _thread, _view, _message, _, _released) = verus_exec_expr! {
            self.release_seq_cst_with_view(&mut order, view, Ghost((ReleaseOwner::standalone(), false)), Tracked(None), Tracked(&mut visit), Tracked(cursor))
        };
        proof_decl! {
            let tracked outcome = (_unlock, _fence, _thread.get(), _view.get(), _message.get(), _released.get());
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }
}

// The guard token is erased proof state; moving `ClaimGuard` moves only `&ClaimCell<T>` and never moves `T`.
impl<T> Unpin for GuardToken<T> {}
