// verus: proven
//! Physical reference counts for detached epochs.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::epoch::{FieldInvariant, FieldsPred};
use super::references::ReferenceCount;
use super::trusted::{EpochAnchorNumber, EpochRefs, MetadataKey};
#[cfg(verus_keep_ghost)]
use super::trusted::{EpochFieldKey as FieldKey, EpochFields as Fields};
#[cfg(verus_keep_ghost)]
use super::trusted::{IdStart, Inventory};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

#[cfg(verus_keep_ghost)]
use super::trusted::LinkDirectory;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, ChargeKey, MemberHandle, MemberId, MemberMode,
};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{
    EpochIdentity, EpochLease, EpochLifetime, EpochZero, RetainEvent, RetainOrigin, RetainedEpoch,
    room, valid_charges,
};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{EpochReset, EpochWriter};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::EpochSlot;
#[cfg(verus_keep_ghost)]
use super::trusted::pending::PendingEpoch;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::{apply_ref_update, initial_ref_region, publish_region};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::ReferenceUnits;
#[cfg(verus_keep_ghost)]
use super::trusted::{
    UniqueElementToken, create_open_invariant_credit, wrapping_add, wrapping_sub,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key = (MetadataKey, InstanceId, int, InstanceId);
pub(super) type State = (AtomicPointsTo<u64>, (EpochRefs::state, Option<EpochAnchorNumber>));
pub(super) type Inv = ObjectiveInvariant<Key, State, EpochPred>;

pub(super) struct EpochCount {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "only proofs use the epoch number ledger")]
    model: Tracked<EpochRefs::Instance>,
    #[allow(dead_code, reason = "only proofs open the physical count invariant")]
    state: Tracked<Inv>,
}

pub(super) struct EpochPred;

impl InvariantPredicate<Key, State> for EpochPred {
    closed spec fn inv(key: Key, state: State) -> bool {
        let (point, (ledger, anchor)) = state;
        let phase = ledger.value();
        &&& point.loc() == key.0.refs.0
        &&& ledger.instance_id() == key.0.refs.1
        &&& 0 <= key.2 <= u64::MAX
        &&& phase.region.covers(point.hist())
        &&& anchor.is_some() == phase.slot.is_some()
        &&& if anchor.is_some() {
            let number = anchor.unwrap().value();
            &&& phase.anchor == Some(number)
            &&& 0 <= number < key.2
            &&& !phase.assignments.dom().contains(number)
            &&& phase.charges == phase.assignments.dom().insert(number)
            &&& phase.slot.unwrap().matches_number(anchor.unwrap())
            &&& phase.slot.unwrap().anchor_registration().unwrap().0 == key.1
            &&& phase.slot.unwrap().anchor_registration().unwrap().1 == key.2
        } else {
            phase.anchor.is_none() && phase.charges == phase.assignments.dom()
        }
        &&& phase.charges.len() == point.hist().value(phase.region.last)
        &&& point.hist().thread_view(phase.region.first) == phase.publication
        &&& point.hist().thread_view(phase.region.last).contains(phase.publication)
        &&& valid_charges(phase.assignments, key.1, key.2)
        &&& phase.slot.is_some() == !phase.charges.is_empty()
        &&& phase.slot.is_some() ==> {
            let slot = phase.slot.unwrap();
            &&& slot.key() == key.0
            &&& slot.ready(phase.publication) && slot.reset().live()
            &&& slot.reset().pending.is_some() && slot.reset().domain.is_some() && slot.reset().birth == Some(phase.region.first)
        }
    }
}

impl EpochCount {
    pub(super) closed spec fn key(&self) -> Key { self.state@.constant() }

    pub(super) closed spec fn wf(&self) -> bool {
        self.key().0.refs == (self.atomic.loc(), self.model@.id()) && self.key().0.is_epoch
        && self.key().0.budget == (self.key().1, self.key().2)
        && 0 <= self.key().2 <= u64::MAX
    }

    pub(super) closed spec fn namespace(&self) -> int { self.state@.namespace() }

    pub(super) open spec fn owns_backing(&self, backing: BackingInvariant) -> bool {
        (backing.constant().0, backing.constant().1) == (self.key().1, self.key().3) && backing.namespace() != self.namespace()
    }

    pub(super) proof fn proof_invariant(tracked &self) -> (tracked inv: &Inv)
        ensures inv.constant() == self.key(), inv.namespace() == self.namespace(),
    {
        self.state.borrow()
    }

    pub(super) proof fn writer<'a>(
        tracked &'a self, tracked state: &'a State, tracked lease: &EpochLease, view: ThreadView,
    ) -> (tracked writer: &'a EpochWriter)
        requires self.wf(), EpochPred::inv(self.key(), *state), lease.acquired(self.key().0, view),
        ensures
            writer.id() == self.key().0.writer, writer@.seen(view),
            writer@ == lease.origin.value().reset, writer@.live(),
    {
        let tracked (_, (ledger, _)) = state;
        self.model.borrow().current(lease.pin.element(), lease.origin.value(), ledger, &lease.pin, &lease.origin);
        let current = ledger.value().slot.unwrap();
        let tracked slot = self.model.borrow().live_slot(current, ledger);
        slot.forward(lease.written(), view);
        slot.writer(view)
    }

    pub(super) proof fn agree_live_pins(
        tracked &self, tracked state: &State, tracked first: &EpochLease, tracked second: &EpochLease,
        view: ThreadView,
    )
        requires
            self.wf(), EpochPred::inv(self.key(), *state),
            first.acquired(self.key().0, view), second.acquired(self.key().0, view),
        ensures
            first.pin.element().1 == second.pin.element().1,
            first.origin.value().reset == second.origin.value().reset,
    {
        let tracked (_, (ledger, _)) = state;
        let tracked model = self.model.borrow();
        model.current(first.pin.element(), first.origin.value(), ledger, &first.pin, &first.origin);
        model.current(second.pin.element(), second.origin.value(), ledger, &second.pin, &second.origin);
    }

    pub(super) proof fn vacant_state(tracked &self, tracked count: &State, tracked zero: &EpochZero)
        requires
            self.wf(), EpochPred::inv(self.key(), *count),
            zero.zero.instance_id() == self.key().0.refs.1,
        ensures count.1.0.instance_id() == self.key().0.refs.1, count.1.0.value().charges.is_empty(),
    {
        self.model.borrow().current_zero(zero.zero.value(), &count.1.0, &zero.zero);
    }

    pub(super) proof fn prove_retirable(
        tracked &self, tracked ledger: &EpochRefs::state, tracked backing: &BackingState,
        key: FieldKey, tracked fields: &Fields,
    )
        requires
            self.wf(), ledger.instance_id() == self.key().0.refs.1, ledger.value().charges.is_empty(),
            BackingPred::inv((self.key().1, self.key().3, backing.0.catalog()), *backing),
            FieldsPred::inv(key, *fields), key.3 == self.key().0, key.5 == self.key().3, !key.6,
        ensures FieldsPred::retirable(*fields),
    {
        BackingPred::opened((self.key().1, self.key().3, backing.0.catalog()), backing);
        BackingPred::vacant_epoch(backing, self.model.borrow(), ledger, self.key().0);
        FieldsPred::project_retirement(key, *fields);
        if FieldsPred::active(*fields).is_some() && !FieldsPred::retirable(*fields) {
            let tracked pending = FieldsPred::retiring_pending(key, fields);
            pending.require_support();
            let id = pending.support_ids().choose();
            assert(pending.support_ids().contains(id));
            let tracked member = pending.support(key.5, id);
            backing.0.current_member(member.element(), &backing.1.0, member);
            assert(backing.1.0.value().members.dom().contains(member.element()));
            assert(false);
        }
    }

    pub(super) open spec fn bitmap_ready(&self, bitmap: &Inventory, ready: IdStart::ready) -> bool {
        &&& bitmap.valid() && bitmap.namespace() != self.namespace()
        &&& ready.instance_id() == self.key().0.registry && ready.key() == ()
        &&& ready.value().3 == bitmap.id() && ready.value().4 == bitmap.anchor_budget()
        &&& bitmap.anchor_budget().is_some()
        &&& bitmap.anchor_budget().unwrap().0 == self.key().1
        &&& bitmap.anchor_budget().unwrap().1 == self.key().2
    }

    proof fn current_anchor(
        tracked &self, tracked bitmap: &Inventory, tracked ready: &IdStart::ready,
        tracked slot: &EpochSlot, tracked number: &EpochAnchorNumber, view: ThreadView,
    )
        requires
            self.bitmap_ready(bitmap, *ready), slot.key() == self.key().0,
            slot.ready(view), slot.matches_number(*number),
        ensures bitmap.owns_number(slot.bit_lease(), Some(*number)),
    {
        let tracked stored = slot.registered(view);
        stored.agree(ready);
        let tracked bit = slot.borrow_bit();
    }

    pub(super) proof fn expose_budget(&self)
        requires self.wf(),
        ensures self.key().0.budget == (self.key().1, self.key().2),
    {}

    pub(super) open spec fn accepts(&self, charge: epoch_charges::slots) -> bool {
        self.key().0.accepts_charge(charge)
    }
}

impl EpochCount {
    pub(super) open spec fn retained_by(&self, event: RetainEvent, before_view: ThreadView, after_view: ThreadView) -> bool {
        let (count, prior, after, update) = event;
        &&& 0 < count < u64::MAX
        &&& prior.loc() == self.key().0.refs.0 && after.loc() == self.key().0.refs.0
        &&& prior.hist().is_max_timestamp(update.load_timestamp)
        &&& after.hist().is_max_timestamp(update.load_timestamp + 1)
        &&& update.success_order == Ordering::AcqRel
        &&& update.failure_order.is_none() && update.weak.is_none()
        &&& update_success(prior, after, before_view, after_view, count,
            (count + 1) as u64, Ordering::AcqRel, update)
    }

    proof fn finish_retain(
        tracked &self, tracked state: State, before: AtomicPointsTo<u64>, tracked backing: &mut BackingState,
        tracked held: &EpochLease, tracked incoming: epoch_charges::slots,
        word: u64, caller: ThreadView, current: ThreadView, update: UpdateData,
        tracked bitmap: &Inventory, tracked ready: &IdStart::ready, tracked credit: OpenInvariantCredit,
    ) -> (tracked result: (State, RetainedEpoch))
        requires
            self.wf(), EpochPred::inv(self.key(), (before, state.1)),
            self.bitmap_ready(bitmap, *ready),
            BackingPred::inv((self.key().1, self.key().3, old(backing).0.catalog()), *old(backing)),
            held.acquired(self.key().0, caller), self.accepts(incoming),
            update.success_order == Ordering::AcqRel,
            update.failure_order.is_none(), update.weak.is_none(),
            update_success(before, state.0, caller, current, word,
                wrapping_add(word, 1), Ordering::AcqRel, update),
        ensures
            EpochPred::inv(self.key(), result.0),
            BackingPred::inv((self.key().1, self.key().3, old(backing).0.catalog()), *final(backing)),
            result.1.0.idle(), result.1.0.backing == self.key().3,
            result.1.0.acquired(self.key().0, current),
            result.1.0.pin.element() == (incoming.element(), held.pin.element().1),
            result.1.0.pin.element().0 != held.pin.element().0,
            result.1.0.written() == held.written(), result.1.0.origin == held.origin,
            result.1.0.registry == held.registry,
            self.retained_by(result.1.1@, caller, current),
            result.1.1@ == (word, before, state.0, update),
            result.1.0.point == state.0,
        opens_invariants [bitmap.namespace()]
    {
        let tracked (point, (mut ledger, anchor)) = state;
        let tracked mut charge = incoming;
        let prior = ledger.value();
        let count = prior.charges.len();
        let id = charge.element();
        self.model.borrow().current(held.pin.element(), held.origin.value(), &ledger, &held.pin, &held.origin);
        held.point.get_timestamp_loc(before, caller);
        assert(before.hist().contains_timestamp(update.load_timestamp));
        assert(before.hist().value(update.load_timestamp) == word);
        assert(word != 0);
        assert(update.load_timestamp == prior.region.last) by {
            if update.load_timestamp < prior.region.last {
                assert(before.hist().contains_timestamp(update.load_timestamp + 1));
            }
        }
        assert(word == count);
        if prior.charges.contains(id) {
            if anchor.unwrap().value() == id {
                let tracked number = anchor.tracked_borrow();
                let tracked slot = self.model.borrow().live_slot(prior.slot.unwrap(), &ledger);
                slot.forward(prior.publication, caller);
                self.current_anchor(bitmap, ready, slot, number, caller);
                bitmap.distinguish_epoch_charge(credit, slot.borrow_bit(), number, &mut charge);
            } else {
                let tracked duplicate = self.model.borrow().guard_charge(id, prior.assignments[id], &ledger);
                charge.unique(duplicate);
            }
            assert(false);
        }
        assert forall|number: int| #[trigger] prior.charges.contains(number) implies 0 <= number < self.key().2 by {
            if number != anchor.unwrap().value() {
                assert(prior.assignments.dom().contains(number));
            }
        }
        room(prior.charges, count, self.key().2, id);
        let next = wrapping_add(word, 1);
        assert(next == word + 1) by (bit_vector) requires next == (word + 1) as u64, word < u64::MAX,;
        let region = apply_ref_update(before, point, prior.region, word, next, update);
        let tracked (Tracked(pin), Tracked(release_right)) = self.model.borrow().retain(id, region, charge, &mut ledger, charge);
        let advanced = ledger.value();
        assert(advanced.charges =~= advanced.assignments.dom().insert(anchor.unwrap().value()));
        assert(valid_charges(advanced.assignments, self.key().1, self.key().2)) by {
            assert forall|number: int| #[trigger] advanced.assignments.dom().contains(number) implies {
                &&& 0 <= number < self.key().2
                &&& advanced.assignments[number].instance_id() == self.key().1
                &&& advanced.assignments[number].element() == number
            } by {
                if number == id {
                    assert(advanced.assignments[number] == incoming);
                } else {
                    assert(prior.assignments.dom().contains(number));
                    assert(advanced.assignments[number] == prior.assignments[number]);
                }
            }
        }
        assert(EpochPred::inv(self.key(), (point, (ledger, anchor))));
        BackingPred::opened((self.key().1, self.key().3, backing.0.catalog()), backing);
        let ghost key = ChargeKey {
            epoch: EpochIdentity { key: self.key().0, birth: Some(pin.element().1) },
            pending: held.origin.value().reset.pending.unwrap(),
            number: id,
        };
        let tracked permit = BackingPred::register(backing, key, release_right);
        let tracked lease = EpochLease { pin, permit: Some(permit), backing: self.key().3,
            origin: held.origin.clone(), registry: held.registry.clone(), point };
        lease.preserve_registration(held);
        ((point, (ledger, anchor)), (lease, Ghost((word, before, point, update))))
    }
}

} // verus!

#[verus_verify]
impl EpochCount {
    #[inline]
    #[verus_spec(count =>
        with Ghost(ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(limit): Ghost<int>, Ghost(backing): Ghost<InstanceId>,
            Ghost(writer): Ghost<Loc>, Ghost(registry): Ghost<InstanceId>, Ghost(index): Ghost<usize>, Tracked(initial): Tracked<ViewSeen> -> created: Tracked<(EpochZero, ViewSeen)>
        requires 0 <= limit <= u64::MAX,
        ensures
            count.wf(), count.namespace() == ns, count.key().1 == budget, count.key().2 == limit, count.key().3 == backing, count.key().0.writer == writer,
            count.key().0.registry == registry, count.key().0.index == index, count.key().0.is_epoch, count.key().0.budget == (budget, limit),
            created@.0.acquired(count.key().0.refs, created@.1@), created@.1@.contains(initial@),
    )]
    pub(super) fn new() -> Self {
        proof_decl! { let tracked created; }
        let count = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(at)) = PAtomicWeakU64::new_incl(0, Tracked(initial));
            let tracked (Tracked(model), Tracked(ledger), _, _, Tracked(zero), _) = EpochRefs::Instance::new(at, view@, Map::tracked_empty(), None);
            proof {
                initial_ref_region(point, at, view@);
                created = (EpochZero { zero: zero.tracked_unwrap(), retired: None, point }, view);
            }
            let ghost key = MetadataKey { refs: (atomic.loc(), model.id()), writer, registry, index, is_epoch: true, budget: (budget, limit) };
            let tracked state = Inv::new((key, budget, limit, backing), (point, (ledger, None)), ns);
            Self { atomic, model: Tracked(model), state: Tracked(state) }
        }};
        proof_with! { |= Tracked(created) }
        count
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(number): Tracked<EpochAnchorNumber>, Tracked(slot): Tracked<EpochSlot>,
            Tracked(fields): Tracked<&FieldInvariant>, Tracked(backing): Tracked<&BackingInvariant>, Ghost(reset): Ghost<EpochReset>, Ghost(domain): Ghost<(LinkDirectory, u32)>
            -> acquired: Tracked<(EpochLease, PendingEpoch, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, StoreData)>)>
        requires self.wf(), zero.acquired(self.key().0.refs, old(vs)@),
            0 <= number.value() < self.key().2, slot.matches_number(number),
            slot.anchor_registration().unwrap().0 == self.key().1,
            slot.anchor_registration().unwrap().1 == self.key().2,
            slot.key() == self.key().0, slot.ready(old(vs)@),
            slot.reset() == reset, reset.fresh(),
            self.owns_backing(*backing), backing.namespace() != fields.namespace(),
            fields.constant().2 == self.key().0.writer, fields.namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@), acquired@.0.pin.element().0 == number.value(),
            acquired@.0.written() == final(vs)@, acquired@.0.idle(), acquired@.0.backing == self.key().3,
            acquired@.0.origin.value().binding == Some(slot.binding()),
            acquired@.1.wf(), acquired@.1.domain() == domain, acquired@.1.covered(self.key().3),
            acquired@.1.pending() == 0, acquired@.1.cut().is_none(), acquired@.1.suffix().is_none(),
            acquired@.1.binding().is_none(), acquired@.1.sealed().is_none(), acquired@.1.installed().is_none(),
            {
                let (prior, after, event) = acquired@.2@;
                &&& acquired@.1.epoch() == (EpochIdentity { key: self.key().0, birth: Some(event.timestamp) })
                &&& acquired@.0.origin.value().reset == reset.published(acquired@.1.instance(), Some(event.timestamp), domain)
                &&& prior.loc() == self.key().0.refs.0 && after.loc() == self.key().0.refs.0
                &&& prior.hist().is_max_timestamp(zero.zero.value().0)
                &&& prior.hist().value(zero.zero.value().0) == 0
                &&& prior.hist().thread_view(zero.zero.value().0) == zero.zero.value().1
                &&& zero.zero.value().0 < event.timestamp
                &&& after.hist().is_max_timestamp(event.timestamp)
                &&& after.hist().value(event.timestamp) == 1
                &&& event.order == Ordering::Release && acquired@.0.point == after
                &&& acquired@.0.pin.element().1 == event.timestamp
                &&& store_release(prior, after, old(vs)@, final(vs)@, 1, event.timestamp, event.message_view)
            },
        opens_invariants [self.namespace(), fields.namespace(), backing.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the epoch pin to the unit result"
    )]
    pub(super) fn publish(&self) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.state.borrow().inner() => state => {
                    open_atomic_invariant!(fields.inner() => metadata => {
                        let tracked mut slot = slot;
                        let tracked (mut point, (mut ledger, _)) = state;
                        let ghost old = point;
                        let ghost caller = vs@;
                        let Ghost(event) = self.atomic.store(1, Ordering::Release, Tracked(vs), Tracked(&mut point));
                        proof {
                            let prior = zero.zero.value();
                            let id = number.value();
                            self.model.borrow().current_zero(prior, &ledger, &zero.zero);
                            assert(ledger.value().region.first == ledger.value().region.last);
                            assert(old.hist().is_max_timestamp(prior.0));
                            zero.point.get_timestamp_loc(old, caller);
                            publish_region(old, point, ledger.value().region, 1, event.timestamp, caller, event.message_view);
                            let tracked pending = PendingEpoch::start(
                                EpochIdentity { key: self.key().0, birth: Some(event.timestamp) }, domain);
                            FieldsPred::publish_reset(fields.constant(), &mut metadata, &mut slot,
                                reset, caller, event.message_view, pending.instance(), event.timestamp, domain);
                            let tracked registry = slot.registered(vs@);
                            let tracked (Tracked(pin), Tracked(release_right), Tracked(origin)) = self.model.borrow().publish_anchored(
                                id, event.timestamp, event.message_view, prior, slot, &mut ledger, zero.zero, slot,
                            );
                            BackingPred::opened(backing.constant(), &registered);
                            let ghost key = ChargeKey { epoch: pending.epoch(), pending: pending.instance(), number: id };
                            let tracked permit = BackingPred::register(&mut registered, key, release_right);
                            let tracked lease = EpochLease { pin, permit: Some(permit), backing: backing.constant().1, origin, registry, point };
                            lease.establish_registration();
                            acquired = (lease, pending, Ghost((old, point, event)));
                            state = (point, (ledger, Some(number)));
                        }
                    });
                });
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(origin): Tracked<&RetainOrigin>,
            Tracked(incoming): Tracked<epoch_charges::slots>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(bitmap): Tracked<&Inventory>, Tracked(ready): Tracked<&IdStart::ready> -> acquired: Tracked<RetainedEpoch>
        requires
            self.wf(), self.accepts(incoming), self.owns_backing(*backing),
            self.bitmap_ready(bitmap, *ready), bitmap.namespace() != backing.namespace(),
            origin.seen(backing.constant().1, old(vs)@),
            origin.identity().key == self.key().0, origin.identity().birth.is_some(),
            origin.record_namespace().is_some() ==> {
                &&& origin.record_namespace().unwrap() != self.namespace()
                &&& origin.record_namespace().unwrap() != backing.namespace()
                &&& origin.record_namespace().unwrap() != bitmap.namespace()
            },
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@),
            acquired@.0.pin.element() == (incoming.element(), origin.identity().birth.unwrap()),
            acquired@.0.idle(), acquired@.0.backing == self.key().3,
            acquired@.0.origin.value().reset == origin.reset(),
            origin.seen(backing.constant().1, final(vs)@),
            match *origin {
                RetainOrigin::Lifetime(epoch) => {
                    let held = epoch.pin().unwrap();
                    &&& acquired@.0.written() == held.written()
                    &&& acquired@.0.origin == held.origin
                    &&& acquired@.0.registry == held.registry
                    &&& acquired@.0.pin.element().0 != held.pin.element().0
                },
                RetainOrigin::Record(record, support, _) => {
                    let registered = support.snapshot().unwrap().epoch_directory.unwrap();
                    &&& acquired@.0.registry.instance_id() == registered.instance_id()
                    &&& acquired@.0.registry.value() == registered.value()
                    &&& acquired@.0.pin.element().0 != record.key().index
                },
            },
            acquired@.0.point == acquired@.1@.2,
            self.retained_by(acquired@.1@, old(vs)@, final(vs)@),
        opens_invariants [self.namespace(), backing.namespace(), bitmap.namespace(),
            if origin.record_namespace().is_some() { origin.record_namespace().unwrap() } else { self.namespace() }]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain(&self) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            let tracked record_credit = create_open_invariant_credit();
            let tracked bitmap_credit = create_open_invariant_credit();
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.state.borrow().inner() => state => {
                    let tracked (mut point, (ledger, anchor)) = state;
                    let ghost before = point;
                    let ghost caller = vs@;
                    let (_word, Ghost(update)) = self.atomic.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                    proof {
                        let tracked result;
                        match origin {
                            RetainOrigin::Lifetime(epoch) => {
                                let tracked pin = epoch.borrow_pin(caller);
                                result = self.finish_retain(
                                    (point, (ledger, anchor)), before, &mut registered, pin, incoming, _word, caller, vs@, update,
                                    bitmap, ready, bitmap_credit,
                                );
                            },
                            RetainOrigin::Record(record, support, amount) => {
                                let tracked invariant = record.proof_invariant();
                                open_atomic_invariant_in_proof!(record_credit => invariant.inner() => reference => {
                                    BackingPred::opened(backing.constant(), &registered);
                                    let tracked units = support.borrow_record(&registered);
                                    let tracked live = record.live_record(&reference, units, caller, *amount);
                                    let tracked epoch = live.borrow_epoch(caller);
                                    let tracked pin = epoch.borrow_pin(caller);
                                    let tracked registry = pin.registration();
                                    registry.agree(units.epoch_directory.tracked_borrow());
                                    result = self.finish_retain(
                                        (point, (ledger, anchor)), before, &mut registered, pin, incoming, _word, caller, vs@, update,
                                    bitmap, ready, bitmap_credit,
                                    );
                                });
                            },
                        }
                        origin.forward(backing.constant().1, caller, vs@);
                        let tracked (advanced, retained) = result;
                        state = advanced;
                        acquired = retained;
                    }
                });
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(member): Tracked<MemberHandle>,
            Tracked(incoming): Tracked<epoch_charges::slots>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(bitmap): Tracked<&Inventory>, Tracked(ready): Tracked<&IdStart::ready>
            -> acquired: Tracked<(EpochLifetime, Ghost<RetainEvent>, ReferenceUnits, MemberHandle)>
        requires
            _refs.wf(), self.wf(), member.value().record().is_some(),
            member.key().member != MemberId::Drain,
            member.value().record().unwrap().acquired(_refs, old(vs)@, 1),
            member.key().epoch.birth.is_some(), member.key().epoch.key == self.key().0,
            _refs.namespace() != self.namespace(), self.accepts(incoming),
            self.owns_backing(*backing), backing.namespace() != _refs.namespace(),
            self.bitmap_ready(bitmap, *ready), bitmap.namespace() != backing.namespace() && bitmap.namespace() != _refs.namespace(),
            member.instance_id() == backing.constant().1,
        ensures
            final(vs)@.contains(old(vs)@), acquired@.0.seen(final(vs)@),
            acquired@.0.identity() == member.key().epoch,
            acquired@.0.reset() == acquired@.2.publication.value().epoch_reset,
            acquired@.0.charge() == Some(incoming.element()),
            acquired@.0.backing() == Some(self.key().3),
            acquired@.0.pin().unwrap().permit.is_none(),
            acquired@.0.pin().unwrap().point == acquired@.1@.2,
            acquired@.2 == member.value().record().unwrap(), acquired@.2.acquired(_refs, final(vs)@, 1),
            acquired@.3.key() == member.key(), acquired@.3.instance_id() == member.instance_id(),
            acquired@.3.value() == MemberMode::Departing(acquired@.2, Some(acquired@.0.pin().unwrap().charge_key())),
            self.retained_by(acquired@.1@, old(vs)@, final(vs)@),
        opens_invariants [_refs.namespace(), self.namespace(), backing.namespace(), bitmap.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain_from_record(&self, _refs: &ReferenceCount) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            let tracked bitmap_credit = create_open_invariant_credit();
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked live = _refs.proof_invariant();
                open_atomic_invariant!(live.inner() => reference => {
                    proof { BackingPred::opened(backing.constant(), &registered); }
                    let tracked held = BackingPred::member_record(&registered, &member);
                    let tracked record = _refs.live_record(&reference, held, vs@, 1);
                    let tracked lifetime = record.borrow_epoch(vs@);
                    let tracked pin = lifetime.borrow_pin(vs@);
                    open_atomic_invariant!(self.state.borrow().inner() => state => {
                        let tracked (mut point, (ledger, anchor)) = state;
                        let ghost before = point;
                        let ghost caller = vs@;
                        let (_word, Ghost(update)) = self.atomic.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                        proof {
                            let tracked result = self.finish_retain((point, (ledger, anchor)), before, &mut registered,
                                pin, incoming, _word, caller, vs@, update, bitmap, ready, bitmap_credit);
                            state = result.0;
                            let tracked mut retained = EpochLifetime::counted(result.1.0, self.key().0, vs@);
                            let tracked permit = retained.replace_permit(None, vs@);
                            let tracked (unit, promoted) = BackingPred::move_to_direct(&mut registered, member, permit);
                            unit.forward(_refs, caller, vs@, 1);
                            acquired = (retained, result.1.1, unit, promoted);
                        }
                    });
                });
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<EpochLease>, Tracked(backing): Tracked<&BackingInvariant>, Tracked(fields): Tracked<&FieldInvariant>,
            Tracked(bitmap): Tracked<&Inventory>, Tracked(ready): Tracked<&IdStart::ready>
            -> retired: Tracked<(Option<epoch_charges::slots>, Option<(EpochZero, EpochSlot, EpochAnchorNumber)>,
                Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), held.acquired(self.key().0, old(vs)@), held.idle(),
            self.owns_backing(*backing), held.backing == self.key().3,
            fields.constant().2 == self.key().0.writer && fields.constant().3 == self.key().0,
            fields.constant().5 == self.key().3 && !fields.constant().6,
            fields.namespace() != self.namespace() && fields.namespace() != backing.namespace(),
            self.bitmap_ready(bitmap, *ready), bitmap.namespace() != backing.namespace() && bitmap.namespace() != fields.namespace(),
        ensures
            final(vs)@.contains(old(vs)@), before > 0,
            retired@.0.is_some() == (before > 1),
            retired@.0.is_some() ==> retired@.0.unwrap().element() == held.pin.element().0 && self.accepts(retired@.0.unwrap()),
            retired@.1.is_some() == (before == 1),
            retired@.1.is_some() ==> {
                let (zero, slot, number) = retired@.1.unwrap();
                &&& number.value() == held.pin.element().0
                &&& bitmap.owns_number(slot.bit_lease(), Some(number))
                &&& zero.acquired(self.key().0.refs, final(vs)@)
                &&& zero.retired == Some(held.origin)
                &&& zero.point == retired@.2@.1
                &&& zero.zero.value() == (retired@.2@.2.load_timestamp + 1, retired@.2@.2.store_message_view)
                &&& slot.key() == self.key().0 && slot.ready(final(vs)@) && slot.reset().live()
                &&& slot.reset() == held.origin.value().reset
                &&& held.origin.value().binding == Some(slot.binding())
            },
            {
                let (prior, after, event) = retired@.2@;
                &&& prior.loc() == self.key().0.refs.0 && after.loc() == self.key().0.refs.0
                &&& prior.hist().is_max_timestamp(event.load_timestamp)
                &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& event.success_order == Ordering::AcqRel
                &&& event.failure_order.is_none() && event.weak.is_none()
                &&& update_success(prior, after, old(vs)@, final(vs)@,
                    before, (before - 1) as u64, Ordering::AcqRel, event)
            },
        opens_invariants [self.namespace(), backing.namespace(), fields.namespace(), bitmap.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self) -> u64 {
        proof_decl! { let tracked retired; }
        let value = verus_exec_expr! {{
            let tracked bitmap_credit = create_open_invariant_credit();
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.state.borrow().inner() => state => {
                    open_atomic_invariant!(fields.inner() => metadata => {
                        let tracked (mut point, (mut ledger, mut anchor)) = state;
                        let ghost before = point;
                        let ghost caller = vs@;
                        let (word, Ghost(event)) = self.atomic.fetch_sub_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                        value = word;
                        proof {
                            let prior = ledger.value();
                            let pin = held.pin.element();
                            self.model.borrow().current(pin, held.origin.value(), &ledger, &held.pin, &held.origin);
                            held.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == word);
                            assert(word != 0);
                            assert(event.load_timestamp == prior.region.last) by {
                                if event.load_timestamp < prior.region.last {
                                    assert(before.hist().contains_timestamp(event.load_timestamp + 1));
                                }
                            }
                            assert(word == prior.charges.len());
                            let next = wrapping_sub(word, 1);
                            assert(next == word - 1) by (bit_vector) requires word > 0, next == (word - 1) as u64,;
                            let region = apply_ref_update(before, point, prior.region, word, next, event);
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked right = BackingPred::release(&mut registered, held.permit.tracked_unwrap());
                            let original = anchor.unwrap().value();
                            assert(prior.charges =~= prior.assignments.dom().insert(original));
                            assert(prior.charges.contains(original));
                            assert(prior.assignments.dom() =~= prior.charges.remove(original));
                            if word == 1 {
                                let current = prior.slot.unwrap();
                                assert(prior.charges =~= Set::empty().insert(pin.0));
                                assert(original == pin.0);
                                let tracked number = anchor.tracked_take();
                                assert(number.value() == pin.0);
                                let tracked (Tracked(zero), Tracked(slot)) = self.model.borrow().release_last_anchor(
                                    pin.0, region, event.store_message_view, &mut ledger, held.pin, right);
                                assert(slot == current);
                                slot.forward(prior.publication, vs@);
                                let tracked writer = slot.writer(vs@);
                                FieldsPred::agree_retiring_writer(fields.constant(), &metadata, writer);
                                self.prove_retirable(&ledger, &registered, fields.constant(), &metadata);
                                self.current_anchor(bitmap, ready, &slot, &number, vs@);
                                retired = (None, Some((EpochZero { zero, retired: Some(held.origin), point }, slot, number)),
                                    Ghost((before, point, event)));
                                let empty = ledger.value();
                                assert(anchor.is_none() && empty.anchor.is_none() && empty.slot.is_none());
                                assert(empty.assignments.dom() =~= empty.charges);
                                assert(empty.region.first == event.load_timestamp + 1 && empty.region.last == empty.region.first);
                                assert(point.hist().value(empty.region.last) == 0);
                                assert(point.hist().thread_view(empty.region.first) == empty.publication);
                                assert(valid_charges(empty.assignments, self.key().1, self.key().2));
                                assert(EpochPred::inv(self.key(), (point, (ledger, anchor))));
                            } else if anchor.unwrap().value() == pin.0 {
                                let ghost next = prior.charges.remove(pin.0).choose();
                                assert(prior.assignments.dom().contains(next));
                                let tracked replacement = self.model.borrow().release_anchor(pin.0, next, region, &mut ledger, held.pin, right);
                                let tracked slot = self.model.borrow().live_slot(prior.slot.unwrap(), &ledger);
                                let tracked number = anchor.tracked_take();
                                slot.forward(prior.publication, vs@);
                                self.current_anchor(bitmap, ready, slot, &number, vs@);
                                let tracked (charge, installed) = bitmap.exchange_epoch_anchor(bitmap_credit, slot.borrow_bit(), number, replacement);
                                anchor = Some(installed);
                                let advanced = ledger.value();
                                assert(advanced.assignments.dom() =~= prior.assignments.dom().remove(next));
                                assert(advanced.charges =~= advanced.assignments.dom().insert(next));
                                assert(EpochPred::inv(self.key(), (point, (ledger, anchor))));
                                retired = (Some(charge), None, Ghost((before, point, event)));
                            } else {
                                let tracked charge = self.model.borrow().release_some(pin.0, region, &mut ledger, held.pin, right);
                                let advanced = ledger.value();
                                assert(advanced.charges =~= advanced.assignments.dom().insert(original));
                                assert(EpochPred::inv(self.key(), (point, (ledger, anchor))));
                                retired = (Some(charge), None, Ghost((before, point, event)));
                            }
                            state = (point, (ledger, anchor));
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(retired) }
        value
    }
}
