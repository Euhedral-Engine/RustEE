// verus: proven
//! Physical reference counts for detached epochs.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

use super::trusted::EpochRefs;

#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{EpochLease, EpochZero, room, valid_charges};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::EpochWriter;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::{apply_ref_update, initial_ref_region, publish_region};
#[cfg(verus_keep_ghost)]
use super::trusted::{UniqueElementToken, wrapping_add, wrapping_sub};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key = ((CellId, InstanceId), InstanceId, int, Loc);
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
        &&& point.loc() == key.0.0
        &&& ledger.instance_id() == key.0.1
        &&& 0 <= key.2 <= u64::MAX
        &&& phase.region.covers(point.hist())
        &&& phase.charges == phase.assignments.dom()
        &&& phase.charges.len() == point.hist().value(phase.region.last)
        &&& point.hist().thread_view(phase.region.first) == phase.publication
        &&& point.hist().thread_view(phase.region.last).contains(phase.publication)
        &&& valid_charges(phase.assignments, key.1, key.2)
        &&& phase.writer.is_some() == !phase.charges.is_empty()
        &&& phase.writer.is_some() ==> {
            let writer = phase.writer.unwrap();
            &&& writer.id() == key.3
            &&& writer@.seen(phase.publication)
        }
    }
}

impl EpochCount {
    pub(super) closed spec fn key(&self) -> Key { self.state@.constant() }

    pub(super) closed spec fn wf(&self) -> bool {
        self.key().0 == (self.atomic.loc(), self.model@.id())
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
        ensures writer.id() == self.key().3, writer@.seen(view),
    {
        let tracked (_, ledger) = state;
        self.model.borrow().current(lease.pin.element(), lease.written(), ledger, &lease.pin, &lease.origin);
        let current = ledger.value().writer.unwrap();
        current@.forward(lease.written(), view);
        self.model.borrow().live_writer(current, ledger)
    }

    pub(super) open spec fn accepts(&self, charge: epoch_charges::slots) -> bool {
        charge.instance_id() == self.key().1 && 0 <= charge.element() < self.key().2
    }
}

} // verus!

#[verus_verify]
impl EpochCount {
    #[inline]
    #[verus_spec(count =>
        with Ghost(ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(limit): Ghost<int>,
            Ghost(writer): Ghost<Loc>, Tracked(initial): Tracked<ViewSeen> -> created: Tracked<(EpochZero, ViewSeen)>
        requires 0 <= limit <= u64::MAX,
        ensures
            count.wf(), count.namespace() == ns, count.key().1 == budget, count.key().2 == limit, count.key().3 == writer,
            created@.0.acquired(count.key().0, created@.1@), created@.1@.contains(initial@),
    )]
    pub(super) fn new() -> Self {
        proof_decl! { let tracked created; }
        let count = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(at)) = PAtomicWeakU64::new_incl(0, Tracked(initial));
            let tracked (Tracked(model), Tracked(ledger), _, Tracked(zero), _) = EpochRefs::Instance::new(at, view@, Map::tracked_empty(), None);
            proof {
                initial_ref_region(point, at, view@);
                created = (EpochZero { zero: zero.tracked_unwrap(), retired: None, point }, view);
            }
            let tracked state = Inv::new(((atomic.loc(), model.id()), budget, limit, writer), (point, ledger), ns);
            Self { atomic, model: Tracked(model), state: Tracked(state) }
        }};
        proof_with! { |= Tracked(created) }
        count
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(charge): Tracked<epoch_charges::slots>, Tracked(writer): Tracked<EpochWriter>
            -> acquired: Tracked<(EpochLease, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, StoreData)>)>
        requires self.wf(), zero.acquired(self.key().0, old(vs)@), self.accepts(charge),
            writer.id() == self.key().3, writer@.seen(old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@), acquired@.0.pin.element().0 == charge.element(),
            acquired@.0.written() == final(vs)@,
            {
                let (prior, after, event) = acquired@.1@;
                &&& prior.loc() == self.key().0.0 && after.loc() == self.key().0.0
                &&& after.hist().is_max_timestamp(event.timestamp)
                &&& acquired@.0.pin.element().1 == event.timestamp
                &&& store_release(prior, after, old(vs)@, final(vs)@, 1, event.timestamp, event.message_view)
            },
        opens_invariants [self.namespace()]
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
                    writer@.forward(caller, event.message_view);
                    let tracked (Tracked(pin), Tracked(origin)) = self.model.borrow().publish(
                        id, event.timestamp, event.message_view, prior, charge, writer,
                        &mut ledger, zero.zero, charge, writer,
                    );
                    acquired = (EpochLease { pin, origin, point }, Ghost((old, point, event)));
                    state = (point, ledger);
                }
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<&EpochLease>,
            Tracked(incoming): Tracked<epoch_charges::slots>
            -> acquired: Tracked<(EpochLease, Ghost<(u64, AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), held.acquired(self.key().0, old(vs)@), self.accepts(incoming),
        ensures
            final(vs)@.contains(old(vs)@),
            acquired@.0.acquired(self.key().0, final(vs)@),
            acquired@.0.pin.element() == (incoming.element(), held.pin.element().1),
            acquired@.0.written() == held.written(),
            {
                let (count, prior, after, event) = acquired@.1@;
                &&& 0 < count < u64::MAX
                &&& prior.loc() == self.key().0.0 && after.loc() == self.key().0.0
                &&& prior.hist().is_max_timestamp(event.load_timestamp)
                &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& update_success(prior, after, old(vs)@, final(vs)@,
                    count, (count + 1) as u64, Ordering::AcqRel, event)
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the additional pin to the unit result"
    )]
    pub(super) fn retain(&self) {
        proof_decl! { let tracked acquired; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.state.borrow().inner() => state => {
                let tracked (mut point, mut ledger) = state;
                let ghost before = point;
                let ghost caller = vs@;
                let (_word, Ghost(event)) = self.atomic.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                proof {
                    let tracked mut charge = incoming;
                    let prior = ledger.value();
                    let current = prior.charges.len();
                    let id = charge.element();
                    self.model.borrow().current(held.pin.element(), held.written(), &ledger, &held.pin, &held.origin);
                    held.point.get_timestamp_loc(before, caller);
                    assert(before.hist().contains_timestamp(event.load_timestamp));
                    assert(before.hist().value(event.load_timestamp) == _word);
                    assert(_word != 0);
                    assert(event.load_timestamp == prior.region.last) by {
                        if event.load_timestamp < prior.region.last {
                            assert(before.hist().contains_timestamp(event.load_timestamp + 1));
                        }
                    }
                    assert(_word == current);
                    if prior.charges.contains(id) {
                        let tracked duplicate = self.model.borrow().guard_charge(id, prior.assignments[id], &ledger);
                        charge.unique(duplicate);
                        assert(false);
                    }
                    room(prior.charges, current, self.key().2, id);
                    let next = wrapping_add(_word, 1);
                    assert(next == _word + 1) by (bit_vector) requires next == (_word + 1) as u64, _word < u64::MAX,;
                    let region = apply_ref_update(before, point, prior.region, _word, next, event);
                    let tracked pin = self.model.borrow().retain(id, region, charge, &mut ledger, charge);
                    acquired = (EpochLease { pin, origin: held.origin.clone(), point }, Ghost((_word, before, point, event)));
                    state = (point, ledger);
                }
            });
        }};
        proof_with! { |= Tracked(acquired) }
        ()
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<EpochLease>
            -> retired: Tracked<(epoch_charges::slots, Option<(EpochZero, EpochWriter)>,
                Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), held.acquired(self.key().0, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@), before > 0,
            retired@.0.element() == held.pin.element().0, self.accepts(retired@.0),
            retired@.1.is_some() == (before == 1),
            retired@.1.is_some() ==> {
                let (zero, writer) = retired@.1.unwrap();
                &&& zero.acquired(self.key().0, final(vs)@)
                &&& zero.retired == Some(held.origin)
                &&& writer.id() == self.key().3 && writer@.seen(final(vs)@)
            },
            {
                let (prior, after, event) = retired@.2@;
                &&& prior.loc() == self.key().0.0 && after.loc() == self.key().0.0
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
                    self.model.borrow().current(pin, held.written(), &ledger, &held.pin, &held.origin);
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
                        let current = prior.writer.unwrap();
                        let tracked (Tracked(zero), Tracked(charge), Tracked(writer)) =
                            self.model.borrow().release_last(pin.0, region, event.store_message_view, &mut ledger, held.pin);
                        assert(writer == current);
                        current@.forward(prior.publication, vs@);
                        retired = (charge, Some((EpochZero { zero, retired: Some(held.origin), point }, writer)),
                            Ghost((before, point, event)));
                    } else {
                        let tracked charge = self.model.borrow().release_some(pin.0, region, &mut ledger, held.pin);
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
