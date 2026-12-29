// verus: proven
//! Acquires and returns the exclusive token at the native claim flag.

use super::IsThread;
#[cfg(verus_keep_ghost)]
use super::ownership::{
    ClaimOwnership, ReleaseData, append_message, claim_history, initialized, released_claim,
    successful_claim,
};
#[cfg(verus_keep_ghost)]
use super::slot_occupancy::SlotSide;
use super::{SlotToken, Visit};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::EventKind;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::{
    ClaimToken, FailedRead, FlagInvariant, FlagRead, Instance, PayloadPointsTo, RecordedSite,
    ReleaseOwner, ReleaseSite, ReleasedMessage, SharedMode, UnsharedMode,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewAt;

verus! {

pub(super) type FlagRelease = (Ghost<Event>, Tracked<IsThread>, Tracked<ReleasedMessage>, Tracked<Option<RecordedSite>>);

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

#[verifier::reject_recursive_types(T)]
pub(super) struct ClaimFlag<T> {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    instance: Tracked<Instance>,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    inv: Tracked<FlagInvariant<T>>,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    shared: Tracked<Option<SharedMode>>,
}

impl<T> ClaimFlag<T> {
    pub closed spec fn base_wf(&self) -> bool {
        &&& self.inv@.constant().0 == self.loc()
        &&& self.inv@.constant().1 == self.instance@.id()
        &&& self.instance@.atomic().loc() == self.loc()
    }

    pub closed spec fn is_shared(&self) -> bool {
        self.shared@.is_some() && self.shared@.unwrap().instance_id() == self.instance@.id()
    }

    pub open spec fn wf(&self) -> bool {
        self.base_wf() && self.is_shared()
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
        (self.inv.borrow(), self.instance.borrow())
    }

    pub closed spec fn registry(&self) -> Option<InstanceId> {
        self.inv@.constant().4
    }

    pub closed spec fn valid_release(&self, value: T, owner: Option<ReleaseOwner>) -> bool {
        (self.inv@.constant().5)(value, owner)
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
        self.inv@.constant().6
    }

    /// What a claim leaves in the slot and its release takes back: a visit, where the slot has an
    /// occupant owner.
    pub open spec fn lends(&self, visit: Option<SlotToken>) -> bool {
        &&& visit.is_some() == self.occupant_owner().is_some()
        &&& visit.is_some() ==> visit.unwrap().holds_visit(self.occupant_owner().unwrap())
    }

    pub closed spec fn payload_identity(&self, value: T) -> Option<nat> {
        (self.inv@.constant().7)(value)
    }

    pub closed spec fn valid(&self, value: T) -> bool {
        (self.inv@.constant().3)(value)
    }

    pub closed spec fn payload(&self) -> CellId {
        self.inv@.constant().2
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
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
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            let tracked (points_to, (current, payload)) = state;
            self.instance.borrow().observed_state_in_history(observed.element(), &current, observed);
            snapshot = (points_to.hist(), (current.value().0, current.value().1));
            state = (points_to, (current, payload));
        });
        snapshot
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
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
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
        opens_invariants [self.namespace()]
    {
        broadcast use group_view_history;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            let tracked (points_to, (current, payload)) = state;
            self.instance.borrow().guard_is_current(held.value(), &current, held);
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
        Tracked(payload): Tracked<PayloadPointsTo<T>>,
        Ghost(namespace): Ghost<int>,
        Ghost(predicate): Ghost<spec_fn(T) -> bool>,
        Ghost(registry): Ghost<Option<InstanceId>>,
        Ghost(release): Ghost<spec_fn(T, Option<ReleaseOwner>) -> bool>,
        Tracked(occupancy): Tracked<Option<SlotToken>>,
        Ghost(identity): Ghost<spec_fn(T) -> Option<nat>>,
    ) -> ((flag, unshared): (Self, Tracked<UnsharedMode>))
        requires predicate(*payload.value()), release(*payload.value(), None),
            occupancy.is_some() ==> occupancy.unwrap().holds_slot(occupancy.unwrap().instance_id())
                && occupancy.unwrap().value() == identity(*payload.value()),
        ensures
            flag.base_wf(),
            !flag.is_shared(),
            unshared@.instance_id() == flag.proof_instance(),
            flag.namespace() == namespace,
            flag.payload() == payload.id(),
            flag.registry() == registry,
            flag.occupant_owner() == if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] flag.payload_identity(value) == identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == predicate(value),
    {
        let ghost payload_id = payload.id();
        let tracked (frozen, initialized_at) = ViewAt::new(payload);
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
        let tracked inv = FlagInvariant::<T>::new(
            (atomic.loc(), instance.id(), payload_id, predicate, registry, release,
                if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None }, identity),
            (points_to, (current, ((Some(frozen), None), occupancy))), namespace,
        );
        (
            ClaimFlag { atomic, instance: Tracked(instance), inv: Tracked(inv), shared: Tracked(None) },
            Tracked(unshared.tracked_unwrap()),
        )
    }

    #[inline(always)]
    pub(super) const fn share(self, Tracked(unshared): Tracked<UnsharedMode>) -> (flag: Self)
        requires self.base_wf(), unshared.instance_id() == self.proof_instance(),
        ensures
            flag.wf(),
            flag.loc() == self.loc(),
            flag.proof_instance() == self.proof_instance(),
            flag.namespace() == self.namespace(),
            flag.payload() == self.payload(),
            flag.registry() == self.registry(),
            flag.occupant_owner() == self.occupant_owner(),
            forall|value: T| #[trigger] flag.payload_identity(value) == self.payload_identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == self.valid_release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == self.valid(value),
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
            shared: Tracked(Some(shared)),
        }
    }

    #[inline(always)]
    #[allow(dead_code, reason = "used by UnsharedClaimCell in Verus builds")]
    pub(super) fn install_shared(&mut self, Tracked(shared): Tracked<SharedMode>)
        requires old(self).base_wf(), shared.instance_id() == old(self).proof_instance(),
        ensures
            final(self).wf(),
            final(self).loc() == old(self).loc(),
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
        Tracked(payload): Tracked<PayloadPointsTo<T>>,
        Ghost(namespace): Ghost<int>,
        Ghost(predicate): Ghost<spec_fn(T) -> bool>,
        Ghost(registry): Ghost<Option<InstanceId>>,
        Ghost(release): Ghost<spec_fn(T, Option<ReleaseOwner>) -> bool>,
        Tracked(occupancy): Tracked<Option<SlotToken>>,
        Ghost(identity): Ghost<spec_fn(T) -> Option<nat>>,
    ) -> (flag: Self)
        requires predicate(*payload.value()), release(*payload.value(), None),
            occupancy.is_some() ==> occupancy.unwrap().holds_slot(occupancy.unwrap().instance_id())
                && occupancy.unwrap().value() == identity(*payload.value()),
        ensures
            flag.wf(),
            flag.namespace() == namespace,
            flag.payload() == payload.id(),
            flag.registry() == registry,
            flag.occupant_owner() == if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None },
            forall|value: T| #[trigger] flag.payload_identity(value) == identity(value),
            forall|value: T, owner: Option<ReleaseOwner>| #[trigger] flag.valid_release(value, owner) == release(value, owner),
            forall|value: T| #[trigger] flag.valid(value) == predicate(value),
    {
        let (flag, unshared) = Self::new_unshared(
            Tracked(payload), Ghost(namespace), Ghost(predicate), Ghost(registry), Ghost(release),
            Tracked(occupancy), Ghost(identity),
        );
        flag.share(unshared)
    }

    #[inline]
    pub(super) fn is_claimed(&self, Tracked(prior): Tracked<Option<ViewSeen>>)
        -> ((claimed, observed, seen): (bool, Tracked<FlagRead>, Tracked<ViewSeen>))
        requires self.base_wf(),
        ensures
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
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof { self.instance@.atomic().get_timestamp_loc(state.0, view@); }
            let (value, Ghost(load)) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            claimed = value;
            proof {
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
            self.base_wf(),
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
        let tracked mut token = None;
        let tracked mut shared = None;
        let attempt;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let tracked (mut points_to, (mut current, ((mut payload, mut last_site), in_slot))) = state;
            let ghost before = points_to.hist();
            proof {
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
            proof { state = (points_to, (current, ((payload, last_site), in_slot))); }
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
    ) -> ((claimed, token, attempt, thread, failed, occupancy): ClaimResult<T>)
        requires
            self.wf(),
            self.lends(old(visit)@),
        ensures
            final(visit)@ == if claimed { None } else { old(visit)@ },
            final(view)@.contains(old(view)@),
            claimed == token@.is_some(),
            !claimed == failed@.is_some(),
            failed@.is_some() ==> self.witnesses_failure(failed@.unwrap(), attempt@),
            claimed ==> {
                &&& self.owns(token@.unwrap().0)
                &&& token@.unwrap().1.id() == self.payload()
                &&& self.valid(*token@.unwrap().1.value())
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
        let tracked mut token = None;
        let tracked mut failed = None;
        let tracked mut occupancy = None;
        let attempt;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let tracked (mut points_to, (mut current, ((mut payload, mut last_site), mut in_slot))) = state;
            let ghost before = points_to.hist();
            proof { self.instance@.atomic().get_timestamp_loc(points_to, view@); }
            let (result, Ghost(update), observed, witness) = self.atomic.compare_exchange_sc_event(
                false, true, order, Tracked(view), Tracked(&mut points_to),
            );
            match result {
                Ok(_) => {
                    proof {
                        let current_state = (current.value().0, current.value().1);
                        successful_claim(before, current_state, update.load_timestamp, update.store_message_view);
                        append_message(before, current_state, update.load_timestamp + 1, true, update.store_message_view);
                        let tracked held = self.instance.borrow().claim(
                            update.load_timestamp, update.store_message_view, &mut current,
                            self.shared.borrow().tracked_borrow(),
                        );
                        let tracked frozen = payload.tracked_take();
                        let tracked acquired = frozen.into_inner(*view);
                        token = Some((held, acquired));
                        last_site = None;
                        tracked_swap(&mut in_slot, visit.borrow_mut());
                        tracked_swap(&mut occupancy, visit.borrow_mut());
                        self.instance@.atomic().get_timestamp_loc(points_to, view@);
                    }
                    claimed = true;
                },
                Err(_) => {
                    proof {
                        let tracked observed = self.instance.borrow().observe_failure(update.load_timestamp, &current);
                        failed = Some(observed);
                    }
                    claimed = false;
                },
            }
            proof { state = (points_to, (current, ((payload, last_site), in_slot))); }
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
        Ghost(owner): Ghost<ReleaseOwner>,
        Tracked(site): Tracked<Option<ReleaseSite>>,
        Tracked(occupancy): Tracked<&mut Visit>,
    ) -> ((unlock, thread, message, recorded): FlagRelease)
        requires
            self.wf(),
            self.owns(custody.0),
            custody.1.id() == self.payload(),
            self.valid(*custody.1.value()),
            self.valid_release(*custody.1.value(), Some(owner)),
            self.valid_site(owner, site),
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
            self.witnesses_release(message@, unlock@),
            custody.0.value().0 < message@.element().stamp,
            message@.element().owner == owner,
            self.lends(final(occupancy)@),
            recorded@.is_some() == site.is_some(),
            recorded@.is_some() ==> {
                &&& Some(recorded@.unwrap().instance_id()) == self.registry()
                &&& recorded@.unwrap().element() == (owner.operation, Some(message@.element()))
            },
            message@.element().acquired == custody.0.value(),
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
        let tracked (held, payload) = custody;
        let tracked (frozen, publish_at) = ViewAt::new_incl(payload, *view);
        proof { *view = publish_at; }
        let unlock;
        let thread;
        let tracked message;
        let tracked recorded;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let tracked (mut points_to, (mut current, (_, mut in_slot))) = state;
            let ghost before = points_to.hist();
            let ghost claim = held.value();
            proof {
                self.instance.borrow().guard_is_current(claim, &current, &held);
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
            }
            let (Ghost(store), observed, witness) = self.atomic.store_event(
                false, Ordering::Release, order, Tracked(view), Tracked(&mut points_to),
            );
            proof {
                released_claim(before, claim.0, store.timestamp, store.message_view);
                append_message(before, (claim.0, true), store.timestamp, false, store.message_view);
                let data = ReleaseData { stamp: store.timestamp, view: store.message_view, owner, acquired: claim };
                message = self.instance.borrow().release(data, &mut current, held);
                self.instance@.atomic().get_timestamp_loc(points_to, view@);
                recorded = if site.is_some() {
                    Some(site.tracked_unwrap().conclude(Some(data)))
                } else {
                    None
                };
                tracked_swap(&mut in_slot, occupancy.borrow_mut());
                state = (points_to, (current, ((Some(frozen), recorded), in_slot)));
            }
            unlock = observed;
            thread = witness;
        });
        (unlock, thread, Tracked(message), Tracked(recorded))
    }
}

} // verus!
