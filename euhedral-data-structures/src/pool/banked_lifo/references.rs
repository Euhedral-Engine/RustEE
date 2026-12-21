// verus: proven
//! Physical reference-count updates for reusable cohort records.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::multiset::group_multiset_axioms;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::trusted::backings::{BackingInvariant, BackingPred, ChargeRole, RootKey};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::{apply_ref_update, initial_ref_region, publish_region};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::DebtDraft;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{
    RecordLease, RefUnit, ReferenceUnits, RootPublication, ZeroReferenceCount, debt_covered,
    preserve_debt_cover, release_debt_cover, units, units_weight,
};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::RootBudget;
#[cfg(verus_keep_ghost)]
use super::trusted::wrapping_sub;
use super::trusted::{MetadataKey, RefModel};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms, group_multiset_axioms};

pub(super) type Key = (MetadataKey, InstanceId);
pub(super) type State = (AtomicPointsTo<u64>, RefModel::state);
pub(super) type Inv = ObjectiveInvariant<Key, State, RefPred>;

pub(super) struct ReferenceCount {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "only proofs use the reference ledger")]
    model: Tracked<RefModel::Instance>,
    #[allow(dead_code, reason = "only proofs open the physical invariant")]
    invariant: Tracked<Inv>,
}

pub(super) struct RefPred;

pub(super) open spec fn reference_state(key: MetadataKey, backing: InstanceId, state: State) -> bool {
    let (point, model) = state;
    let phase = model.value().region;
    &&& point.loc() == key.refs.0
    &&& model.instance_id() == key.refs.1
    &&& phase.covers(point.hist())
    &&& model.value().count == point.hist().value(phase.last)
    &&& point.hist().thread_view(phase.first) == model.value().start_view
    &&& point.hist().thread_view(phase.last).contains(model.value().start_view)
    &&& model.value().lease.is_some() == (model.value().count > 0)
    &&& model.value().units.len() == model.value().count
    &&& model.value().lease.is_some() ==> {
        let lease = model.value().lease.unwrap();
        &&& lease.key() == key
        &&& lease.writer_matches()
        &&& lease.registered()
        &&& model.value().publication.is_some()
        &&& lease.binding() == model.value().publication.unwrap().binding
        &&& model.value().publication.unwrap().view == model.value().start_view
        &&& lease.fields().same_publication(model.value().publication.unwrap().fields)
        &&& model.value().publication.unwrap().fields.seen(model.value().start_view)
        &&& lease.epoch_identity() == model.value().publication.unwrap().epoch
        &&& lease.owns_epoch(model.value().start_view)
        &&& lease.epoch().unwrap().reset() == model.value().publication.unwrap().epoch_reset
        &&& lease.epoch().unwrap().backing() == model.value().publication.unwrap().epoch_backing
        &&& model.value().publication.unwrap().backed_by(backing)
        &&& lease.epoch_identity().birth.is_some() ==> {
            let lifetime = lease.epoch().unwrap().pin().unwrap();
            &&& lifetime.permit.is_some()
            &&& lifetime.permit.unwrap().value() == ChargeRole::Record(key, phase.first)
        }
        &&& debt_covered(lease.fields().debt, model.value().units, point.hist().thread_view(phase.last))
    }
}

impl InvariantPredicate<Key, State> for RefPred {
    closed spec fn inv(key: Key, state: State) -> bool {
        reference_state(key.0, key.1, state)
    }
}

impl ReferenceCount {
    pub(in crate::pool::banked_lifo) open spec fn wf(&self) -> bool {
        self.key().refs == (self.loc(), self.id()) && !self.key().is_epoch
    }

    pub(super) closed spec fn debt_source(&self) -> InstanceId { self.model@.debt_source() }

    pub(super) closed spec fn key(&self) -> MetadataKey { self.invariant@.constant().0 }

    pub(in crate::pool::banked_lifo) closed spec fn backing_id(&self) -> InstanceId { self.invariant@.constant().1 }

    pub(in crate::pool::banked_lifo) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
    pub(in crate::pool::banked_lifo) closed spec fn id(&self) -> InstanceId { self.model@.id() }
    pub(in crate::pool::banked_lifo) closed spec fn namespace(&self) -> int { self.invariant@.namespace() }

    pub(super) proof fn proof_invariant(tracked &self) -> (tracked inv: &Inv)
        ensures inv.namespace() == self.namespace(), self.wf() ==> inv.constant() == (self.key(), self.backing_id()),
    {
        self.invariant.borrow()
    }

    pub(super) proof fn proof_model(tracked &self) -> (tracked model: &RefModel::Instance)
        ensures model.id() == self.id(), model.debt_source() == self.debt_source(),
    {
        self.model.borrow()
    }

    pub(super) proof fn take_state_facts(&self, state: State)
        requires RefPred::inv((self.key(), self.backing_id()), state),
        ensures reference_state(self.key(), self.backing_id(), state),
    {
    }

    pub(super) proof fn put_state_facts(&self, state: State)
        requires reference_state(self.key(), self.backing_id(), state),
        ensures RefPred::inv((self.key(), self.backing_id()), state),
    {
    }

    pub(super) proof fn live_record<'a>(
        tracked &'a self, tracked reference: &'a State, tracked held: &ReferenceUnits, view: ThreadView, count: u64,
    ) -> (tracked lease: &'a RecordLease)
        requires self.wf(), RefPred::inv((self.key(), self.backing_id()), *reference),
            held.acquired(self, view, count),
        ensures
            lease.writer_matches(), lease.registered(), lease.binding() == held.publication.value().binding,
            lease.fields().same_publication(held.publication.value().fields),
            held.publication.value().fields.seen(held.publication.value().view),
            lease.epoch_identity() == held.publication.value().epoch, lease.owns_epoch(view),
            lease.epoch().unwrap().reset() == held.publication.value().epoch_reset,
            reference.1.value().region.first == held.birth,
            reference.1.value().publication == Some(held.publication.value()),
    {
        let tracked (_, ledger) = reference;
        let publication = held.publication.value();
        let tracked model = self.model.borrow();
        assert(held.token.multiset().count(held.token.multiset().choose()) > 0);
        model.live_refs(held.token.multiset(), held.birth, ledger, &held.token);
        model.current_publication(held.birth, publication, ledger, &held.publication);
        let tracked lease = model.guard_record(ledger.value().lease.unwrap(), ledger);
        lease.forward_epoch(publication.view, view);
        lease
    }
}

} // verus!

#[verus_verify]
impl ReferenceCount {
    #[inline]
    #[verus_spec(cell =>
        with Ghost(ns): Ghost<int>, Ghost(writer): Ghost<Loc>, Ghost(debt_source): Ghost<InstanceId>,
            Ghost(registry): Ghost<InstanceId>, Ghost(index): Ghost<usize>, Ghost(budget): Ghost<(InstanceId, int)>, Ghost(backing): Ghost<InstanceId>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(ZeroReferenceCount, ViewSeen)>
        ensures cell.wf(), cell.namespace() == ns, cell.key().writer == writer, cell.debt_source() == debt_source,
            cell.key().registry == registry, cell.key().index == index, !cell.key().is_epoch, cell.key().budget == budget,
            cell.backing_id() == backing,
            created@.0.ready(&cell, created@.1@), created@.1@.contains(initial@),
    )]
    pub(super) fn new() -> Self {
        proof_decl! { let tracked created; }
        let cell = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(at)) = PAtomicWeakU64::new_incl(0, Tracked(initial));
            let tracked (Tracked(model), Tracked(state), Tracked(zero), _, _, _, _, _) =
                RefModel::Instance::start(at, view@, debt_source, None, Map::tracked_empty());
            proof {
                initial_ref_region(point, at, view@);
                let tracked receipt = zero.tracked_unwrap();
                created = (ZeroReferenceCount { receipt, point }, view);
            }
            let tracked invariant = Inv::new((MetadataKey { refs: (atomic.loc(), model.id()), writer, registry, index, is_epoch: false, budget }, backing), (point, state), ns);
            Self { atomic, model: Tracked(model), invariant: Tracked(invariant) }
        }};
        proof_with! { |= Tracked(created) }
        cell
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<ZeroReferenceCount>,
            Tracked(lease): Tracked<RecordLease>, Tracked(backing): Tracked<&BackingInvariant> -> published: Tracked<(RootBudget, RootPublication, DebtDraft)>
        requires
            self.wf(), zero.ready(self, old(vs)@), 0 < count <= u32::MAX as u64 + 1,
            lease.key() == self.key(), lease.writer_matches(), lease.registered(),
            lease.fields().seen(old(vs)@), lease.fields().first_debt == lease.fields().debt.last,
            lease.owns_epoch(old(vs)@), lease.epoch().unwrap().idle(),
            backing.namespace() != self.namespace(), backing.constant() == (self.key().budget.0, self.backing_id()),
            lease.epoch_identity().birth.is_some() == lease.epoch().unwrap().backing().is_some(),
            lease.epoch().unwrap().backing().is_some() ==> {
                &&& lease.epoch().unwrap().backing() == Some(backing.constant().1)
                &&& lease.epoch().unwrap().charge() == Some(self.key().index as int)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            published@.1.instance_id() == self.id(),
            published@.1.value() == lease.publication(final(vs)@),
            published@.2.instance_id() == published@.1.instance_id(),
            published@.2.key() == published@.1.key(),
            published@.2.value() == published@.1.value(),
            published@.0.describes(published@.1.value(), published@.1.key(),
                backing.constant().1, (count - 1) as u32, final(vs)@),
        opens_invariants [self.namespace(), backing.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the reference units to the unit return"
    )]
    pub(super) fn publish(&self, count: u64) {
        proof_decl! { let tracked published; }
        verus_exec_expr! {{
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked (mut point, mut state) = contents;
                    let ghost old = point;
                    let ghost before = vs@;
                    let Ghost(event) = self.atomic.store(count, Ordering::Release, Tracked(vs), Tracked(&mut point));
                    proof {
                        let previous = zero.receipt.value();
                        self.model.borrow().zero_owner(previous, &state, &zero.receipt);
                        zero.point.get_timestamp_loc(old, before);
                        publish_region(old, point, state.value().region, count, event.timestamp, before, event.message_view);
                        lease.fields().forward(before, event.message_view);
                        lease.forward_epoch(before, event.message_view);
                        let tracked mut lease = lease;
                        let ghost is_counted = lease.epoch_identity().birth.is_some();
                        let ghost root_key;
                        if is_counted {
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked lifetime = lease.borrow_epoch(event.message_view);
                            let tracked counted = lifetime.borrow_pin(event.message_view);
                            let ghost expected_charge = counted.charge_key();
                            assert(Some(expected_charge.pending) == lifetime.reset().pending);
                            let tracked idle = lease.replace_epoch_permit(None, event.message_view).tracked_unwrap();
                            assert(idle.key() == expected_charge);
                            assert(Some(idle.key().pending) == lease.epoch().unwrap().reset().pending);
                            let tracked assigned = BackingPred::bind_record(&mut registered, idle, self.key(), event.timestamp);
                            root_key = RootKey {
                                charge: assigned.key(), record: self.key(), birth: event.timestamp,
                                origin: lease.publication(event.message_view),
                            };
                            BackingPred::fresh_root(&registered, self.model.borrow(), &state, root_key);
                            let tracked _none = lease.replace_epoch_permit(Some(assigned), event.message_view);
                        } else {
                            root_key = arbitrary();
                        }
                        let tracked registry = lease.registration().clone();
                        let tracked (Tracked(token), Tracked(publication), Tracked(root), Tracked(draft)) = self.model.borrow().publish(
                            previous, event.timestamp, count as nat, event.message_view, lease, &mut state, zero.receipt, lease,
                        );
                        units_weight(RefUnit { birth: event.timestamp, view: event.message_view }, count as nat);
                        assert(publication.value().binding.key == self.key());
                        assert(publication.value().view == vs@);
                        let tracked mut units = ReferenceUnits { token, publication, registry, birth: event.timestamp, publication_view: event.message_view, point };
                        let tracked budget;
                        if is_counted {
                            let live = state.value().lease.unwrap();
                            let tracked owner = self.model.borrow().guard_record(live, &state);
                            let tracked permit = owner.epoch_permit(event.message_view);
                            let tracked (structural, available) = if count == 1 {
                                (units, None)
                            } else {
                                let tracked structural = units.split_for(self.key(), vs@, count, 1);
                                (structural, Some(units))
                            };
                            root_key.check_unit(&structural);
                            let tracked hold = BackingPred::hold_root(&mut registered, permit, root_key, structural);
                            budget = RootBudget { available, hold: Some(hold) };
                        } else {
                            budget = RootBudget { available: Some(units), hold: None };
                        }
                        assert(budget.describes(root.value(), root.key(), backing.constant().1, (count - 1) as u32, vs@));
                        published = (budget, root, draft);
                        contents = (point, state);
                    }
                });
            });
        }};
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> seen: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires self.wf(), order == Ordering::Relaxed || order == Ordering::Acquire,
        ensures
            final(vs)@.contains(old(vs)@),
            seen@.0.loc() == self.loc(), seen@.1.order == order,
            order == Ordering::Relaxed ==> load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
            order == Ordering::Acquire ==> load_acquire(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self, order: Ordering) -> u64 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (point, _) = &contents;
                let (observed, Ghost(event)) = self.atomic.load(order, Tracked(vs), Tracked(point));
                value = observed;
                proof { seen = (*point, event); }
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> sampled: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            sampled@.0.loc() == self.loc(), sampled@.1.loc() == self.loc(),
            sampled@.2.success_order == Ordering::Relaxed,
            sampled@.2.failure_order.is_none(), sampled@.2.weak.is_none(),
            value > 0 ==> sampled@.0.hist().is_max_timestamp(sampled@.2.load_timestamp)
                && sampled@.1.hist().is_max_timestamp(sampled@.2.load_timestamp + 1),
            update_success(sampled@.0, sampled@.1, old(vs)@, final(vs)@, value, value, Ordering::Relaxed, sampled@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! { let ghost sampled; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut point, mut state) = contents;
                let ghost before = point;
                let (word, Ghost(event)) = self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut point));
                value = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    let old_region = state.value().region;
                    let region = apply_ref_update(before, point, old_region, word, word, event);
                    assert(region.first == old_region.first);
                    if region.last != old_region.last {
                        assert(event.load_timestamp == old_region.last);
                        assert(event.load_message_view.contains(state.value().start_view));
                        if state.value().lease.is_some() {
                            let debt = state.value().lease.unwrap().fields().debt;
                            preserve_debt_cover(debt, state.value().units, state.value().units,
                                event.load_message_view, event.store_message_view);
                        }
                    }
                    self.model.borrow().sample(region, &mut state);
                    sampled = (before, point, event);
                    contents = (point, state);
                }
            });
            value
        }};
        proof_with! { |= Ghost(sampled) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observed: Tracked<(Option<ReferenceUnits>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), 0 < expected < u64::MAX,
        ensures ({
            let (before, after, event) = observed@.1@;
            &&& final(vs)@.contains(old(vs)@)
            &&& before.loc() == self.loc() && after.loc() == self.loc()
            &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Relaxed)
            &&& event.weak == Some(false)
            &&& observed@.0.is_some() == result.is_ok()
            &&& match result {
                Ok(word) => {
                    &&& word == expected
                    &&& observed@.0.unwrap().acquired(self, final(vs)@, 1)
                    &&& observed@.0.unwrap().point == after
                    &&& before.hist().is_max_timestamp(event.load_timestamp)
                    &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                    &&& update_success(before, after, old(vs)@, final(vs)@, expected,
                        (expected + 1) as u64, Ordering::AcqRel, event)
                },
                Err(word) => {
                    &&& word != expected && before == after
                    &&& update_fail(before, after, old(vs)@, final(vs)@, word, Ordering::Relaxed, event)
                },
            }
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_pin(&self, expected: u64) -> Result<u64, u64> {
        let next = expected + 1;
        proof_decl! { let tracked held; let ghost evidence; }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut point, mut state) = contents;
                let ghost before = point;
                let (out, Ghost(event)) = self.atomic.compare_exchange(
                    expected, next, Ordering::AcqRel, Ordering::Relaxed, Tracked(vs), Tracked(&mut point),
                );
                result = out;
                proof {
                    if out.is_ok() {
                        let old_region = state.value().region;
                        let region = apply_ref_update(before, point, old_region, expected, next, event);
                        let old_model = state.value();
                        let tracked (Tracked(unit), Tracked(publication)) = self.model.borrow().take(region, &mut state);
                        preserve_debt_cover(old_model.lease.unwrap().fields().debt, old_model.units, state.value().units,
                            event.load_message_view, event.store_message_view);
                        let tracked mut token = RefModel::refs_multiset::empty(self.id());
                        token.insert(unit);
                        let normal = RefUnit { birth: region.first, view: state.value().start_view };
                        units_weight(normal, 1);
                        assert(token.multiset() =~= units(normal, 1));
                        let publication_view = state.value().start_view;
                        assert(publication.value().binding.key == self.key());
                        assert(publication.value().view == publication_view);
                        assert(event.load_timestamp == old_region.last);
                        assert(event.load_message_view.contains(publication_view));
                        let tracked live = self.model.borrow().guard_record(state.value().lease.unwrap(), &state);
                        let tracked registry = live.registration().clone();
                        held = Some(ReferenceUnits { token, publication, registry, birth: region.first, publication_view, point });
                    } else {
                        held = None;
                    }
                    evidence = (before, point, event);
                    contents = (point, state);
                }
            });
            result
        }};
        proof_with! { |= Tracked((held, Ghost(evidence))) }
        result
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<ReferenceUnits>, Tracked(backing): Tracked<&BackingInvariant>
            -> receipt: Tracked<(Option<(ZeroReferenceCount, RecordLease)>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires self.wf(), held.acquired(self, old(vs)@, amount),
            backing.namespace() != self.namespace(),
            backing.constant() == (self.key().budget.0, self.backing_id()),
        ensures ({
            let (prior, after, event) = receipt@.1@;
            &&& final(vs)@.contains(old(vs)@)
            &&& amount <= before
            &&& prior.loc() == self.loc() && after.loc() == self.loc()
            &&& prior.hist().contains_timestamp(held.birth)
            &&& prior.hist().thread_view(held.birth) == held.publication.value().view
            &&& held.birth <= event.load_timestamp
            &&& prior.hist().is_max_timestamp(event.load_timestamp)
            &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
            &&& event.success_order == Ordering::AcqRel
            &&& event.failure_order.is_none() && event.weak.is_none()
            &&& update_success(prior, after, old(vs)@, final(vs)@, before,
                (before - amount) as u64, Ordering::AcqRel, event)
            &&& receipt@.0.is_some() == (before == amount)
            &&& receipt@.0.is_some() ==> {
                let (zero, lease) = receipt@.0.unwrap();
                &&& zero.ready(self, final(vs)@)
                &&& zero.point == after && zero.receipt.value() == (event.load_timestamp + 1, event.store_message_view)
                &&& lease.binding() == held.publication.value().binding
                &&& lease.writer_matches()
                &&& lease.registered()
                &&& lease.fields().seen(final(vs)@)
                &&& lease.fields().same_publication(held.publication.value().fields)
                &&& lease.epoch_identity() == held.publication.value().epoch
                &&& lease.owns_epoch(final(vs)@)
                &&& lease.epoch().unwrap().reset() == held.publication.value().epoch_reset
                &&& lease.epoch().unwrap().backing() == held.publication.value().epoch_backing
                &&& lease.epoch().unwrap().idle()
            }
        }),
        opens_invariants [self.namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self, amount: u64) -> u64 {
        proof_decl! { let tracked zero; let ghost evidence; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked (mut point, mut state) = contents;
                    let ghost before = point;
                    let ghost caller = vs@;
                    let (word, Ghost(event)) = self.atomic.fetch_sub_wrapping(amount, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                    value = word;
                    proof {
                        let old_region = state.value().region;
                        assert(held.token.multiset().count(held.token.multiset().choose()) > 0);
                        self.model.borrow().live_refs(held.token.multiset(), held.birth, &state, &held.token);
                        assert(old_region.first == held.birth);
                        self.model.borrow().current_publication(held.birth, held.publication.value(), &state, &held.publication);
                        assert(before.hist().contains_timestamp(held.birth));
                        held.point.get_timestamp_loc(before, caller);
                        let read = event.load_timestamp;
                        assert(read >= old_region.first);
                        assert(before.hist().contains_timestamp(read));
                        assert(before.hist().value(read) == word);
                        assert(word != 0);
                        assert(read == old_region.last) by {
                            if read < old_region.last {
                                assert(before.hist().contains_timestamp(read + 1));
                            }
                        }
                        assert(word >= amount);
                        assert(event.load_message_view.contains(state.value().start_view));
                        let next = wrapping_sub(word, amount);
                        assert(next == word - amount) by (bit_vector) requires word >= amount, next == (word - amount) as u64,;
                        let region = apply_ref_update(before, point, old_region, word, next, event);
                        let old_model = state.value();
                        let debt = old_model.lease.unwrap().fields().debt;
                        let held_units = held.token.multiset();
                        let left = old_model.units.sub(held_units);
                        release_debt_cover(debt, old_model.units, held_units, event.load_message_view, caller,
                            event.store_message_view, held.birth);
                        if word == amount {
                            let old_lease = state.value().lease.unwrap();
                            let published_fields = held.publication.value().fields;
                            assert(held_units.add(left) =~= old_model.units);
                            assert(left.len() == 0);
                            super::trusted::lemma_multiset_empty_len(left);
                            assert(debt.seen(event.store_message_view));
                            let published_view = state.value().start_view;
                            let tracked (Tracked(receipt), Tracked(mut lease)) = self.model.borrow().release_last(
                                held.token.multiset(), region, event.store_message_view, &mut state, held.token,
                            );
                            assert(lease == old_lease);
                            debt.forward(event.store_message_view, vs@);
                            published_fields.forward(published_view, vs@);
                            lease.forward_epoch(published_view, vs@);
                            assert(lease.fields().seen(vs@));
                            if lease.epoch_identity().birth.is_some() {
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked active = lease.replace_epoch_permit(None, vs@).tracked_unwrap();
                                let tracked idle = BackingPred::free_record(&mut registered, active,
                                    self.model.borrow(), &state, self.key(), held.birth);
                                let tracked _ = lease.replace_epoch_permit(Some(idle), vs@);
                            }
                            zero = Some((ZeroReferenceCount { receipt, point }, lease));
                        } else {
                            self.model.borrow().release_some(held.token.multiset(), region, &mut state, held.token);
                            zero = None;
                        }
                        evidence = (before, point, event);
                        contents = (point, state);
                    }
                });
            });
            value
        }};
        proof_with! { |= Tracked((zero, Ghost(evidence))) }
        value
    }
}
