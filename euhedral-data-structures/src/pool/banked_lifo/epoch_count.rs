// verus: proven
//! Physical reference counts for detached epochs.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::epoch::{FieldInvariant, FieldsPred};
use super::references::ReferenceCount;
use super::trusted::{EpochRefs, MetadataKey};

#[cfg(verus_keep_ghost)]
use super::trusted::LinkDirectory;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{
    EpochIdentity, EpochLease, EpochLifetime, EpochZero, RetainEvent, RetainedEpoch, room,
    valid_charges,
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
use super::trusted::{UniqueElementToken, wrapping_add, wrapping_sub};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key = (MetadataKey, InstanceId, int);
pub(super) type State = (AtomicPointsTo<u64>, EpochRefs::state);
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
        let (point, ledger) = state;
        let phase = ledger.value();
        &&& point.loc() == key.0.refs.0
        &&& ledger.instance_id() == key.0.refs.1
        &&& 0 <= key.2 <= u64::MAX
        &&& phase.region.covers(point.hist())
        &&& phase.charges == phase.assignments.dom()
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
        let tracked (_, ledger) = state;
        self.model.borrow().current(lease.pin.element(), lease.origin.value(), ledger, &lease.pin, &lease.origin);
        let current = ledger.value().slot.unwrap();
        let tracked slot = self.model.borrow().live_slot(current, ledger);
        slot.forward(lease.written(), view);
        slot.writer(view)
    }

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
        &&& update_success(prior, after, before_view, after_view, count,
            (count + 1) as u64, Ordering::AcqRel, update)
    }

    proof fn finish_retain(
        tracked &self, tracked state: State, before: AtomicPointsTo<u64>,
        tracked held: &EpochLease, tracked incoming: epoch_charges::slots,
        word: u64, caller: ThreadView, current: ThreadView, update: UpdateData,
    ) -> (tracked result: (State, RetainedEpoch))
        requires
            self.wf(), EpochPred::inv(self.key(), (before, state.1)),
            held.acquired(self.key().0, caller), self.accepts(incoming),
            update_success(before, state.0, caller, current, word,
                wrapping_add(word, 1), Ordering::AcqRel, update),
        ensures
            EpochPred::inv(self.key(), result.0),
            result.1.0.acquired(self.key().0, current),
            result.1.0.pin.element() == (incoming.element(), held.pin.element().1),
            result.1.0.written() == held.written(), result.1.0.origin == held.origin,
            self.retained_by(result.1.1@, caller, current),
            result.1.1@ == (word, before, state.0, update),
    {
        let tracked (point, mut ledger) = state;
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
            let tracked duplicate = self.model.borrow().guard_charge(id, prior.assignments[id], &ledger);
            charge.unique(duplicate);
            assert(false);
        }
        room(prior.charges, count, self.key().2, id);
        let next = wrapping_add(word, 1);
        assert(next == word + 1) by (bit_vector) requires next == (word + 1) as u64, word < u64::MAX,;
        let region = apply_ref_update(before, point, prior.region, word, next, update);
        let tracked (Tracked(pin), Tracked(release_right)) = self.model.borrow().retain(id, region, charge, &mut ledger, charge);
        let tracked lease = EpochLease { pin, release_right, origin: held.origin.clone(), registry: held.registry.clone(), point };
        lease.preserve_registration(held);
        ((point, ledger), (lease, Ghost((word, before, point, update))))
    }
}

} // verus!

#[verus_verify]
impl EpochCount {
    #[inline]
    #[verus_spec(count =>
        with Ghost(ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(limit): Ghost<int>,
            Ghost(writer): Ghost<Loc>, Ghost(registry): Ghost<InstanceId>, Ghost(index): Ghost<usize>, Tracked(initial): Tracked<ViewSeen> -> created: Tracked<(EpochZero, ViewSeen)>
        requires 0 <= limit <= u64::MAX,
        ensures
            count.wf(), count.namespace() == ns, count.key().1 == budget, count.key().2 == limit, count.key().0.writer == writer,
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
            let tracked state = Inv::new((key, budget, limit), (point, ledger), ns);
            Self { atomic, model: Tracked(model), state: Tracked(state) }
        }};
        proof_with! { |= Tracked(created) }
        count
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(charge): Tracked<epoch_charges::slots>, Tracked(slot): Tracked<EpochSlot>,
            Tracked(fields): Tracked<&FieldInvariant>, Ghost(reset): Ghost<EpochReset>, Ghost(domain): Ghost<(LinkDirectory, u32)>
            -> acquired: Tracked<(EpochLease, PendingEpoch, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, StoreData)>)>
        requires self.wf(), zero.acquired(self.key().0.refs, old(vs)@), self.accepts(charge),
            slot.key() == self.key().0, slot.ready(old(vs)@),
            slot.reset() == reset, reset.fresh(),
            fields.constant().2 == self.key().0.writer, fields.namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@), acquired@.0.pin.element().0 == charge.element(),
            acquired@.0.written() == final(vs)@,
            acquired@.1.wf(), acquired@.1.domain() == domain,
            acquired@.1.pending() == 0, acquired@.1.cut().is_none(), acquired@.1.suffix().is_none(),
            acquired@.1.binding().is_none(), acquired@.1.sealed().is_none(), acquired@.1.installed().is_none(),
            {
                let (prior, after, event) = acquired@.2@;
                &&& acquired@.1.epoch() == (EpochIdentity { key: self.key().0, birth: Some(event.timestamp) })
                &&& acquired@.0.origin.value().reset == reset.published(acquired@.1.instance(), Some(event.timestamp), domain)
                &&& prior.loc() == self.key().0.refs.0 && after.loc() == self.key().0.refs.0
                &&& after.hist().is_max_timestamp(event.timestamp)
                &&& acquired@.0.pin.element().1 == event.timestamp
                &&& store_release(prior, after, old(vs)@, final(vs)@, 1, event.timestamp, event.message_view)
            },
        opens_invariants [self.namespace(), fields.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the epoch pin to the unit result"
    )]
    pub(super) fn publish(&self) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.state.borrow().inner() => state => {
                open_atomic_invariant!(fields.inner() => metadata => {
                    let tracked mut slot = slot;
                    let tracked (mut point, mut ledger) = state;
                    let ghost old = point;
                    let ghost caller = vs@;
                    let Ghost(event) = self.atomic.store(1, Ordering::Release, Tracked(vs), Tracked(&mut point));
                    proof {
                        let prior = zero.zero.value();
                        let id = charge.element();
                        self.model.borrow().current_zero(prior, &ledger, &zero.zero);
                        zero.point.get_timestamp_loc(old, caller);
                        publish_region(old, point, ledger.value().region, 1, event.timestamp, caller, event.message_view);
                        let tracked pending = PendingEpoch::start(
                            EpochIdentity { key: self.key().0, birth: Some(event.timestamp) }, domain);
                        FieldsPred::publish_reset(fields.constant(), &mut metadata, &mut slot,
                            reset, caller, event.message_view, pending.instance(), event.timestamp, domain);
                        let tracked registry = slot.registered(vs@);
                        let tracked (Tracked(pin), Tracked(release_right), Tracked(origin)) = self.model.borrow().publish(
                            id, event.timestamp, event.message_view, prior, charge, slot,
                            &mut ledger, zero.zero, charge, slot,
                        );
                        let tracked lease = EpochLease { pin, release_right, origin, registry, point };
                        lease.establish_registration();
                        acquired = (lease, pending, Ghost((old, point, event)));
                        state = (point, ledger);
                    }
                });
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<&EpochLease>,
            Tracked(incoming): Tracked<epoch_charges::slots> -> acquired: Tracked<RetainedEpoch>
        requires self.wf(), held.acquired(self.key().0, old(vs)@), self.accepts(incoming),
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@),
            acquired@.0.pin.element() == (incoming.element(), held.pin.element().1),
            acquired@.0.written() == held.written(), acquired@.0.origin == held.origin,
            self.retained_by(acquired@.1@, old(vs)@, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain(&self) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.state.borrow().inner() => state => {
                let tracked (mut point, ledger) = state;
                let ghost before = point;
                let ghost caller = vs@;
                let (_word, Ghost(update)) = self.atomic.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                proof {
                    let tracked (advanced, retained) =
                        self.finish_retain((point, ledger), before, held, incoming, _word, caller, vs@, update);
                    state = advanced;
                    acquired = retained;
                }
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<&ReferenceUnits>,
            Ghost(amount): Ghost<u64>, Tracked(incoming): Tracked<epoch_charges::slots>
            -> acquired: Tracked<(EpochLifetime, Ghost<RetainEvent>)>
        requires
            _refs.wf(), self.wf(), held.acquired(_refs, old(vs)@, amount),
            held.publication.value().epoch.birth.is_some(), self.key().0 == held.publication.value().epoch.key,
            _refs.namespace() != self.namespace(), self.accepts(incoming),
        ensures
            final(vs)@.contains(old(vs)@), acquired@.0.seen(final(vs)@),
            acquired@.0.identity() == held.publication.value().epoch,
            acquired@.0.reset() == held.publication.value().epoch_reset,
            acquired@.0.charge() == Some(incoming.element()),
            self.retained_by(acquired@.1@, old(vs)@, final(vs)@),
        opens_invariants [_refs.namespace(), self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain_from_record(&self, _refs: &ReferenceCount) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            let tracked live = _refs.proof_invariant();
            open_atomic_invariant!(live.inner() => reference => {
                let tracked record = _refs.live_record(&reference, held, vs@, amount);
                let tracked lifetime = record.borrow_epoch(vs@);
                let tracked pin = lifetime.borrow_pin(vs@);
                open_atomic_invariant!(self.state.borrow().inner() => state => {
                    let tracked (mut point, ledger) = state;
                    let ghost before = point;
                    let ghost caller = vs@;
                    let (_word, Ghost(update)) = self.atomic.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                    proof {
                        let tracked result = self.finish_retain((point, ledger), before, pin, incoming, _word, caller, vs@, update);
                        state = result.0;
                        acquired = (EpochLifetime::counted(result.1.0, self.key().0, vs@), result.1.1);
                    }
                });
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<EpochLease>
            -> retired: Tracked<(epoch_charges::slots, Option<(EpochZero, EpochSlot)>,
                Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), held.acquired(self.key().0, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@), before > 0,
            retired@.0.element() == held.pin.element().0, self.accepts(retired@.0),
            retired@.1.is_some() == (before == 1),
            retired@.1.is_some() ==> {
                let (zero, slot) = retired@.1.unwrap();
                &&& zero.acquired(self.key().0.refs, final(vs)@)
                &&& zero.retired == Some(held.origin)
                &&& slot.key() == self.key().0 && slot.ready(final(vs)@) && slot.reset().live()
                &&& slot.reset() == held.origin.value().reset
                &&& held.origin.value().binding == Some(slot.binding())
            },
            {
                let (prior, after, event) = retired@.2@;
                &&& prior.loc() == self.key().0.refs.0 && after.loc() == self.key().0.refs.0
                &&& prior.hist().is_max_timestamp(event.load_timestamp)
                &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& update_success(prior, after, old(vs)@, final(vs)@,
                    before, (before - 1) as u64, Ordering::AcqRel, event)
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self) -> u64 {
        proof_decl! { let tracked retired; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.state.borrow().inner() => state => {
                let tracked (mut point, mut ledger) = state;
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
                    if word == 1 {
                        let current = prior.slot.unwrap();
                        let tracked (Tracked(zero), Tracked(charge), Tracked(slot)) =
                            self.model.borrow().release_last(pin.0, region, event.store_message_view, &mut ledger, held.pin, held.release_right);
                        assert(slot == current);
                        slot.forward(prior.publication, vs@);
                        retired = (charge, Some((EpochZero { zero, retired: Some(held.origin), point }, slot)),
                            Ghost((before, point, event)));
                    } else {
                        let tracked charge = self.model.borrow().release_some(pin.0, region, &mut ledger, held.pin, held.release_right);
                        retired = (charge, None, Ghost((before, point, event)));
                    }
                    state = (point, ledger);
                }
            });
            value
        }};
        proof_with! { |= Tracked(retired) }
        value
    }
}
