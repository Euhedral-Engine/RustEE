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
    ClaimToken, FailedRead, FlagInvariant, Instance, PayloadPointsTo, RecordedSite, ReleaseOwner,
    ReleaseSite, ReleasedMessage,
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

#[verifier::reject_recursive_types(T)]
pub(super) struct ClaimFlag<T> {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    instance: Tracked<Instance>,
    #[allow(dead_code, reason = "the fields carry erased proof state")]
    inv: Tracked<FlagInvariant<T>>,
}

impl<T> ClaimFlag<T> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0 == self.loc()
        &&& self.inv@.constant().1 == self.instance@.id()
        &&& self.instance@.atomic().loc() == self.loc()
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
        ) = ClaimOwnership::Instance::start(initial, view@, points_to);
        let tracked inv = FlagInvariant::<T>::new(
            (atomic.loc(), instance.id(), payload_id, predicate, registry, release,
                if occupancy.is_some() { Some(occupancy.unwrap().instance_id()) } else { None }, identity),
            (points_to, (current, ((Some(frozen), None), occupancy))), namespace,
        );
        ClaimFlag { atomic, instance: Tracked(instance), inv: Tracked(inv) }
    }

    #[inline]
    pub(super) fn is_claimed(&self) -> bool
        requires self.wf(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let claimed;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (value, _) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            claimed = value;
        });
        claimed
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
