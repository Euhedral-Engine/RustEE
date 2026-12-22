// verus: proven
//! Physical reference-count updates for reusable cohort records.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::multiset::group_multiset_axioms;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::free_ids::FreeIds;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, ChargeRole, RecordSupport, RootKey,
};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::IdLease;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::{
    CountObservation, PinUpdate, apply_ref_update, history_bounded, initial_ref_region,
    preserve_history_bound, publish_region,
};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::DebtDraft;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{
    EscrowRight, RawRetainer, RecordDecrement, RecordLease, RefUnit, ReferenceUnits,
    RootPublication, ZeroReferenceCount, carries_raw, debt_covered, preserve_debt_cover, raw_unit,
    release_debt_cover, units, units_weight,
};
#[cfg(verus_keep_ghost)]
use super::trusted::rejected_records::{
    RejectedHandoff, covers_handoff, project_live_raw_lanes, update_rejected_lanes,
};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{RootBudget, RootPinSource, RootZeroProgress};
#[cfg(verus_keep_ghost)]
use super::trusted::wrapping_sub;
use super::trusted::{CountLog, CountWrites, MetadataKey, RefModel, RejectedRow};
#[cfg(verus_keep_ghost)]
use super::trusted::{RawActorRight, SlotActor, SlotActorCatalog, UniqueKeyValueToken};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms, group_multiset_axioms};

pub(super) type Key = (MetadataKey, InstanceId, InstanceId, (InstanceId, u32), InstanceId);
pub(super) type State = (AtomicPointsTo<u64>, (RefModel::state, (CountWrites, Option<RejectedRow>)));
pub(super) type Inv = ObjectiveInvariant<Key, State, RefPred>;

pub(super) struct ReferenceCount {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "only proofs use the reference ledger")]
    model: Tracked<RefModel::Instance>,
    #[allow(dead_code, reason = "only proofs authenticate physical count observations")]
    log: Tracked<CountLog>,
    #[allow(dead_code, reason = "only proofs open the physical invariant")]
    invariant: Tracked<Inv>,
}

pub(super) struct RefPred;

pub(super) open spec fn pin_limit(capacity: u32) -> nat {
    2 * capacity as nat + 2
}

pub(super) open spec fn reference_state(key: Key, state: (AtomicPointsTo<u64>, (RefModel::state, CountWrites))) -> bool {
    let (record, backing, history, catalog, epoch_ids) = key;
    let (point, (model, writes)) = state;
    let phase = model.value().region;
    &&& history_bounded(point.hist(), pin_limit(catalog.1))
    &&& point.loc() == record.refs.0
    &&& model.instance_id() == record.refs.1
    &&& writes.instance_id() == history && writes.value() == point.hist().0
    &&& phase.covers(point.hist())
    &&& model.value().count == point.hist().value(phase.last)
    &&& point.hist().thread_view(phase.first) == model.value().start_view
    &&& point.get_timestamp(model.value().start_view).is_some()
    &&& point.get_timestamp(model.value().start_view).unwrap() >= phase.first
    &&& point.hist().thread_view(phase.last).contains(model.value().start_view)
    &&& model.value().lease.is_some() == (model.value().count > 0)
    &&& model.value().units.len() == model.value().count
    &&& model.value().lease.is_some() ==> {
        let lease = model.value().lease.unwrap();
        &&& lease.key() == record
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
        &&& lease.epoch_identity().birth.is_some() ==> lease.epoch_identity().key.registry == epoch_ids
        &&& lease.epoch_identity().birth.is_some() ==> {
            let lifetime = lease.epoch().unwrap().pin().unwrap();
            &&& lifetime.permit.is_some()
            &&& lifetime.permit.unwrap().value() == ChargeRole::Record(record, phase.first)
        }
        &&& debt_covered(lease.fields().debt, model.value().units, point.hist().thread_view(phase.last))
    }
}

pub(super) open spec fn rejected_state(key: Key, state: State) -> bool {
    let (record, backing, _, catalog, _) = key;
    let (_, (model, (_, rejected))) = state;
    let phase = model.value().region;
    &&& rejected.is_some() == model.value().rejected
    &&& rejected.is_some() ==> {
        let row = rejected.unwrap();
        &&& row.instance_id() == backing
        &&& row.key() == (record.refs.1, phase.first)
        &&& row.value().valid(row.key())
        &&& row.value().binding == model.value().publication.unwrap().binding
        &&& row.value().catalog == catalog.0
        &&& row.value().at <= phase.last
        &&& row.value().raw == Some(model.value().raw.dom())
    }
}

impl InvariantPredicate<Key, State> for RefPred {
    closed spec fn inv(key: Key, state: State) -> bool {
        &&& reference_state(key, (state.0, (state.1.0, state.1.1.0)))
        &&& rejected_state(key, state)
    }
}

impl ReferenceCount {
    pub(in crate::pool::banked_lifo) open spec fn wf(&self) -> bool {
        self.key().refs == (self.loc(), self.id()) && !self.key().is_epoch
            && self.owns_history() && self.owns_catalog()
    }

    pub(super) closed spec fn debt_source(&self) -> InstanceId { self.model@.debt_source() }

    pub(super) closed spec fn key(&self) -> MetadataKey { self.invariant@.constant().0 }

    pub(super) closed spec fn history_id(&self) -> InstanceId { self.log@.id() }

    pub(in crate::pool::banked_lifo) closed spec fn owns_history(&self) -> bool {
        self.invariant@.constant().2 == self.history_id()
    }

    pub(super) closed spec fn owns_catalog(&self) -> bool {
        self.model@.slot_catalog() == self.slot_catalog() && self.model@.record() == self.key().writer
    }

    pub(super) closed spec fn epoch_ids(&self) -> InstanceId {
        self.invariant@.constant().4
    }

    pub(super) closed spec fn slot_catalog(&self) -> (InstanceId, u32) {
        self.invariant@.constant().3
    }

    pub(in crate::pool::banked_lifo) closed spec fn backing_id(&self) -> InstanceId { self.invariant@.constant().1 }

    pub(in crate::pool::banked_lifo) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
    pub(in crate::pool::banked_lifo) closed spec fn id(&self) -> InstanceId { self.model@.id() }
    pub(in crate::pool::banked_lifo) closed spec fn namespace(&self) -> int { self.invariant@.namespace() }

    pub(super) proof fn proof_invariant(tracked &self) -> (tracked inv: &Inv)
        ensures inv.namespace() == self.namespace(), self.wf() ==> inv.constant() == (self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()),
    {
        self.invariant.borrow()
    }

    pub(super) proof fn proof_model(tracked &self) -> (tracked model: &RefModel::Instance)
        ensures model.id() == self.id(), model.debt_source() == self.debt_source(),
    {
        self.model.borrow()
    }

    proof fn observe_count(
        tracked &self, tracked writes: &CountWrites, point: AtomicPointsTo<u64>,
        at: nat, value: u64, message: ThreadView, view: ThreadView,
    ) -> (tracked observation: CountObservation)
        requires
            writes.instance_id() == self.history_id(), point.loc() == self.loc(),
            writes.value().get(at) == Some((value, message)),
            point.hist().get(at) == Some((value, message)),
            point.get_timestamp(view).is_some(), at <= point.get_timestamp(view).unwrap(),
        ensures observation.witnessed(self.history_id(), self.loc()), observation.at() == at,
            observation.count() == value, observation.message() == message,
            observation.point == point, observation.view == view,
    {
        let tracked receipt = self.log.borrow().observe(at, value, message, writes);
        CountObservation { receipt, point, view }
    }

    pub(super) proof fn observe_count_change(
        tracked &self, tracked prior: &CountObservation, tracked next: &CountObservation, entered: ThreadView,
    )
        requires
            prior.witnessed(self.history_id(), self.loc()), next.witnessed(self.history_id(), self.loc()),
            entered.contains(prior.view), next.count() != prior.count(),
            load_timestamp_in_view(next.point, entered, next.view, next.at()),
        ensures prior.at() < next.at(),
    {
        prior.advances_on_change(next, self.log.borrow(), entered);
    }

    pub(super) proof fn take_state_facts(&self, state: State)
        requires RefPred::inv((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), state),
        ensures reference_state((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()),
            (state.0, (state.1.0, state.1.1.0))),
            rejected_state((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), state),
    {
    }

    pub(super) proof fn put_state_facts(&self, state: State)
        requires reference_state((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()),
            (state.0, (state.1.0, state.1.1.0))),
            rejected_state((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), state),
        ensures RefPred::inv((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), state),
    {
    }

    pub(super) proof fn live_record<'a>(
        tracked &'a self, tracked reference: &'a State, tracked held: &ReferenceUnits, view: ThreadView, count: u64,
    ) -> (tracked lease: &'a RecordLease)
        requires self.wf(), RefPred::inv((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), *reference),
            held.acquired(self, view, count),
        ensures
            lease.writer_matches(), lease.registered(), lease.binding() == held.publication.value().binding,
            lease.fields().same_publication(held.publication.value().fields),
            held.publication.value().fields.seen(held.publication.value().view),
            lease.epoch_identity() == held.publication.value().epoch, lease.owns_epoch(view),
            lease.epoch().unwrap().reset() == held.publication.value().epoch_reset,
            reference.1.0.value().region.first == held.birth,
            reference.1.0.value().publication == Some(held.publication.value()),
    {
        let tracked (_, (ledger, (_, _))) = reference;
        let publication = held.publication.value();
        let tracked model = self.model.borrow();
        assert(held.token.multiset().count(held.token.multiset().choose()) > 0);
        model.live_refs(held.token.multiset(), held.birth, ledger, &held.token);
        model.current_publication(held.birth, publication, ledger, &held.publication);
        let tracked lease = model.guard_record(ledger.value().lease.unwrap(), ledger);
        lease.forward_epoch(publication.view, view);
        lease
    }
    pub(super) proof fn distinct_reservation(
        tracked &self, ids: &FreeIds, proposed: usize, tracked claim: &mut IdLease,
        tracked held: &RecordSupport, view: ThreadView, amount: u64,
        tracked backing: &BackingInvariant, tracked backing_credit: OpenInvariantCredit,
        tracked record_credit: OpenInvariantCredit,
    )
        requires
            self.wf(), backing.constant().1 == self.backing_id(), backing.namespace() != self.namespace(),
            held.for_registry(self.backing_id()), held.snapshot().is_some(),
            held.snapshot().unwrap().acquired(self, view, amount),
            held.snapshot().unwrap().publication.value().binding.matches(ids, self.key().index),
            ids.owns(proposed, *old(claim)),
        ensures proposed != self.key().index, *final(claim) == *old(claim),
        opens_invariants [backing.namespace(), self.namespace()]
    {
        let tracked invariant = self.proof_invariant();
        open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
            BackingPred::opened(backing.constant(), &registered);
            let tracked units = held.borrow_record(&registered);
            open_atomic_invariant_in_proof!(record_credit => invariant.inner() => state => {
                let tracked lease = self.live_record(&state, units, view, amount);
                lease.distinct_reservation(ids, self.key().index, proposed, claim);
            });
        });
    }

    /// A count read cannot be zero after seeing the birth of a live reference.
    pub(super) proof fn exclude_visible_live_zero(
        tracked &self, tracked ledger: &RefModel::state, tracked writes: &CountWrites,
        tracked live: &ReferenceUnits, amount: u64, live_view: ThreadView,
        before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, event: UpdateData,
        entered: ThreadView, returned: ThreadView,
    )
        requires
            self.wf(),
            reference_state((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()),
                (before, (*ledger, *writes))),
            live.acquired_for(self.key(), live_view, amount),
            entered.contains(live.publication_view),
            update_success(before, after, entered, returned, 0, 0, Ordering::Relaxed, event),
        ensures false,
    {
        let tracked model = self.model.borrow();
        let phase = ledger.value().region;
        assert(live.token.multiset().count(live.token.multiset().choose()) > 0);
        model.live_refs(live.token.multiset(), live.birth, ledger, &live.token);
        model.current_publication(live.birth, live.publication.value(), ledger, &live.publication);
        before.get_timestamp_monotonic(entered, ledger.value().start_view);
        assert(phase.first <= event.load_timestamp <= phase.last);
        assert(before.hist().value(event.load_timestamp) != 0);
    }

    pub(super) proof fn agree_live(
        tracked &self, tracked first: &ReferenceUnits, tracked second: &ReferenceUnits,
        tracked credit: OpenInvariantCredit, view: ThreadView, sources: (ThreadView, ThreadView),
        first_count: u64, second_count: u64,
    )
        requires
            self.wf(), first.acquired_for(self.key(), sources.0, first_count), second.acquired(self, sources.1, second_count),
            first.publication.value().backed_by(self.backing_id()), view.contains(sources.0), view.contains(sources.1),
        ensures first.birth == second.birth, first.publication.value() == second.publication.value(),
        opens_invariants [self.namespace()]
    {
        first.forward_for(self.key(), sources.0, view, first_count);
        second.forward(self, sources.1, view, second_count);
        let tracked invariant = self.proof_invariant();
        let tracked model = self.proof_model();
        open_atomic_invariant_in_proof!(credit => invariant.inner() => state => {
            let tracked ledger = &state.1.0;
            assert(first.token.multiset().count(first.token.multiset().choose()) > 0);
            assert(second.token.multiset().count(second.token.multiset().choose()) > 0);
            model.live_refs(first.token.multiset(), first.birth, ledger, &first.token);
            model.live_refs(second.token.multiset(), second.birth, ledger, &second.token);
            model.current_publication(first.birth, first.publication.value(), ledger, &first.publication);
            model.current_publication(second.birth, second.publication.value(), ledger, &second.publication);
        });
    }

    pub(in crate::pool::banked_lifo) proof fn escrow_current_unit(
        tracked &self, tracked held: ReferenceUnits, tracked right: EscrowRight,
        tracked catalog: &SlotActorCatalog, tracked credit: OpenInvariantCredit, view: ThreadView,
        tracked backing: &mut BackingState,
    ) -> (tracked result: (ReferenceUnits, RawActorRight))
        requires
            self.wf(), held.acquired(self, view, 1), held.raw_actor().is_some(),
            carries_raw(held.token.multiset(), held.raw_actor()),
            right.instance_id() == self.id() && right.key() == held.birth,
            (catalog.id(), catalog.capacity()) == self.slot_catalog(),
            BackingPred::well_formed(*old(backing), self.backing_id()),
            old(backing).1.1.1.instance_id() == catalog.id(),
        ensures
            result.0.acquired(self, view, 1), result.0.ordinary(),
            result.0.birth == held.birth && result.0.publication == held.publication,
            result.1.instance_id() == catalog.id() && result.1.key() == held.raw_actor().unwrap(),
            result.1.value().is_none(),
            BackingPred::well_formed(*final(backing), self.backing_id()),
            final(backing).0 == old(backing).0 && final(backing).1.0 == old(backing).1.0,
            final(backing).1.1.0 == old(backing).1.1.0,
            final(backing).1.1.1.instance_id() == catalog.id(),
            final(backing).1.1.1.value() == old(backing).1.1.1.value().remove(held.raw_actor().unwrap()),
        opens_invariants [self.namespace()]
    {
        let tracked invariant = self.proof_invariant();
        let tracked result;
        open_atomic_invariant_in_proof!(credit => invariant.inner() => reference => {
            result = self.escrow_unit(&mut reference, held, right, catalog, view, backing);
        });
        result
    }

    pub(super) proof fn escrow_unit(
        tracked &self, tracked reference: &mut State, tracked mut held: ReferenceUnits,
        tracked right: EscrowRight, tracked catalog: &SlotActorCatalog, view: ThreadView,
        tracked backing: &mut BackingState,
    ) -> (tracked result: (ReferenceUnits, RawActorRight))
        requires
            self.wf(), RefPred::inv((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), *old(reference)),
            held.acquired(self, view, 1), held.raw_actor().is_some(),
            carries_raw(held.token.multiset(), held.raw_actor()),
            right.instance_id() == self.id() && right.key() == held.birth,
            (catalog.id(), catalog.capacity()) == self.slot_catalog(),
            BackingPred::well_formed(*old(backing), self.backing_id()),
            old(backing).1.1.1.instance_id() == catalog.id(),
        ensures
            RefPred::inv((self.key(), self.backing_id(), self.history_id(), self.slot_catalog(), self.epoch_ids()), *final(reference)),
            final(reference).0 == old(reference).0,
            result.0.acquired(self, view, 1), result.0.ordinary(),
            result.0.birth == held.birth && result.0.publication == held.publication,
            result.1.instance_id() == catalog.id() && result.1.key() == held.raw_actor().unwrap(),
            result.1.value().is_none(),
            BackingPred::well_formed(*final(backing), self.backing_id()),
            final(backing).0 == old(backing).0 && final(backing).1.0 == old(backing).1.0,
            final(backing).1.1.0 == old(backing).1.1.0,
            final(backing).1.1.1.instance_id() == catalog.id(),
            final(backing).1.1.1.value() == old(backing).1.1.1.value().remove(held.raw_actor().unwrap()),
    {
        let tracked (point, (ledger, (_, rejected))) = reference;
        let old = ledger.value();
        let tracked model = self.model.borrow();
        let unit = held.token.multiset().choose();
        let actor = unit.raw.unwrap();
        assert(held.token.multiset().count(unit) > 0);
        model.live_refs(held.token.multiset(), held.birth, ledger, &held.token);
        model.observe_raw_pins(ledger);
        assert(old.raw.dom().contains(actor));
        assert(old.count > 0);
        let original = held.token.multiset();
        let tracked pinned = held.token.remove(unit);
        let remaining = held.token.multiset();
        assert(remaining.insert(unit) =~= original);
        assert(remaining.len() == 0);
        super::trusted::lemma_multiset_empty_len(remaining);
        model.observe_unspent_escrow(held.birth, ledger, &right);
        assert(rejected.is_none());
        backing.0.no_live_rejected_row(&backing.1.0, model, ledger);
        BackingPred::project_rejected_census(*backing);
        let census = BackingPred::rejected_census(*backing);
        let key = (self.id(), held.birth);
        let tracked (Tracked(ordinary), Tracked(charged)) = model.escrow(unit, actor, ledger, pinned, right);
        held.token.insert(ordinary);
        let ordinary_unit = RefUnit { raw: None, ..unit };
        assert(held.token.multiset() =~= Multiset::singleton(ordinary_unit));
        let debt = old.lease.unwrap().fields().debt;
        let before = point.hist().thread_view(old.region.last);
        assert(debt_covered(debt, old.units, before));
        if !debt.seen(before) {
            let witness = choose|u: RefUnit| #[trigger] old.units.count(u) > 0 && debt.seen(u.view);
            let kept = if witness == unit { ordinary_unit } else { witness };
            assert(ledger.value().units.count(kept) > 0);
            assert(debt.seen(kept.view));
        }
        catalog.observed_raw_lane(actor, Some(key), &charged, &backing.1.1.1);
        let tracked ready = catalog.finish_raw_pin(actor, self.id(), held.birth, charged, &mut backing.1.1.1);
        let next = BackingPred::rejected_census(*backing);
        assert(next.1.remove(actor) =~= census.1.remove(actor));
        update_rejected_lanes(census, next, key, Some(actor));
        BackingPred::seal_rejected_census(*backing);
        (held, ready)
    }

}

} // verus!

#[verus_verify]
impl ReferenceCount {
    #[inline]
    #[verus_spec(cell =>
        with Ghost(ns): Ghost<int>, Ghost(writer): Ghost<Loc>, Ghost(debt_source): Ghost<InstanceId>,
            Ghost(registry): Ghost<InstanceId>, Ghost(index): Ghost<usize>, Ghost(budget): Ghost<(InstanceId, int)>, Ghost(backing): Ghost<InstanceId>, Ghost(catalog): Ghost<(InstanceId, u32)>, Ghost(epoch_ids): Ghost<InstanceId>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(ZeroReferenceCount, ViewSeen)>
        ensures cell.wf(), cell.namespace() == ns, cell.key().writer == writer, cell.debt_source() == debt_source,
            cell.key().registry == registry, cell.key().index == index, !cell.key().is_epoch, cell.key().budget == budget,
            cell.backing_id() == backing, cell.slot_catalog() == catalog, cell.epoch_ids() == epoch_ids,
            created@.0.ready(&cell, created@.1@), created@.0.bitmap_ready(), created@.1@.contains(initial@),
    )]
    pub(super) fn new() -> Self {
        proof_decl! { let tracked created; }
        let cell = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(at)) = PAtomicWeakU64::new_incl(0, Tracked(initial));
            let tracked (Tracked(model), Tracked(state), Tracked(zero), _, _, _, _, _, _, _, _) =
                RefModel::Instance::start(at, view@, debt_source, catalog, writer, None, Map::tracked_empty(), Map::tracked_empty());
            let tracked (Tracked(log), Tracked(writes), _) = CountLog::initialize(at, view@);
            proof {
                initial_ref_region(point, at, view@);
                assert(point.hist().0 =~= writes.value());
                let tracked receipt = zero.tracked_unwrap();
                created = (ZeroReferenceCount::from_count(receipt, point, None), view);
            }
            let tracked invariant = Inv::new((MetadataKey { refs: (atomic.loc(), model.id()), writer, registry, index, is_epoch: false, budget }, backing, log.id(), catalog, epoch_ids), (point, (state, (writes, None))), ns);
            Self { atomic, model: Tracked(model), log: Tracked(log), invariant: Tracked(invariant) }
        }};
        proof_with! { |= Tracked(created) }
        cell
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<ZeroReferenceCount>,
            Tracked(lease): Tracked<RecordLease>, Tracked(backing): Tracked<&BackingInvariant> -> published: Tracked<(RootBudget, RootPublication, DebtDraft)>
        requires
            self.wf(), zero.ready(self, old(vs)@), zero.bitmap_ready(), 0 < count <= self.slot_catalog().1 as u64 + 1,
            lease.key() == self.key(), lease.writer_matches(), lease.registered(),
            lease.publication(old(vs)@).initial_references() == count,
            lease.fields().seen(old(vs)@), lease.fields().first_debt == lease.fields().debt.last,
            lease.owns_epoch(old(vs)@), lease.epoch().unwrap().idle(),
            lease.epoch_identity().birth.is_some() ==> lease.epoch_identity().key.registry == self.epoch_ids(),
            backing.namespace() != self.namespace(), (backing.constant().0, backing.constant().1) == (self.key().budget.0, self.backing_id()),
            lease.epoch_identity().birth.is_some() == lease.epoch().unwrap().backing().is_some(),
            lease.epoch().unwrap().backing().is_some() ==> {
                &&& lease.epoch().unwrap().backing() == Some(backing.constant().1)
                &&& lease.epoch().unwrap().charge() == Some(self.key().index as int)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            published@.1.instance_id() == self.id(),
            published@.1.value() == lease.publication(final(vs)@),
            published@.1.value().initial_references() == count,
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
                    let tracked (mut point, (mut state, (mut writes, rejected))) = contents;
                    let ghost old = point;
                    let ghost before = vs@;
                    let Ghost(event) = self.atomic.store(count, Ordering::Release, Tracked(vs), Tracked(&mut point));
                    proof {
                        let previous = zero.receipt.value();
                        self.model.borrow().zero_owner(previous, &state, &zero.receipt);
                        assert(rejected.is_none());
                        self.model.borrow().observe_raw_pins(&state);
                        assert forall|id: nat| #[trigger] state.value().raw.dom().contains(id) implies false by {
                            let unit = state.value().raw_units[id];
                            assert(state.value().units.count(unit) == 0);
                        }
                        zero.point.get_timestamp_loc(old, before);
                        publish_region(old, point, state.value().region, count, event.timestamp, before, event.message_view);
                        preserve_history_bound(old, point, event.timestamp, count, event.message_view, pin_limit(self.slot_catalog().1));
                        self.log.borrow().append(event.timestamp, count, event.message_view, &mut writes);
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
                        let tracked epoch_directory = if lease.epoch_identity().birth.is_some() {
                            let tracked lifetime = lease.borrow_epoch(event.message_view);
                            Some(lifetime.project_allocator(event.message_view))
                        } else { None };
                        let tracked registry = lease.registration().clone();
                        let tracked (Tracked(token), Tracked(publication), Tracked(root), Tracked(draft), Tracked(escrow)) = self.model.borrow().publish(
                            previous, event.timestamp, count as nat, event.message_view, lease, &mut state, zero.receipt, lease,
                        );
                        units_weight(RefUnit { raw: None, birth: event.timestamp, view: event.message_view }, count as nat);
                        assert(publication.value().binding.key == self.key());
                        assert(publication.value().view == vs@);
                        let tracked mut units = ReferenceUnits { token, publication, registry, epoch_directory, birth: event.timestamp, publication_view: event.message_view, point };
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
                            budget = RootBudget { available, hold: Some(hold), escrow };
                        } else {
                            budget = RootBudget { available: Some(units), hold: None, escrow };
                        }
                        assert(budget.describes(root.value(), root.key(), backing.constant().1, (count - 1) as u32, vs@));
                        published = (budget, root, draft);
                        contents = (point, (state, (writes, rejected)));
                    }
                });
            });
        }};
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> seen: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, CountObservation)>
        requires self.wf(), order == Ordering::Relaxed || order == Ordering::Acquire,
        ensures
            final(vs)@.contains(old(vs)@),
            seen@.0@.0.loc() == self.loc(), seen@.0@.1.order == order,
            order == Ordering::Relaxed ==> load_relaxed(seen@.0@.0, old(vs)@, final(vs)@, value, seen@.0@.1.timestamp, seen@.0@.1.message_view),
            order == Ordering::Acquire ==> load_acquire(seen@.0@.0, old(vs)@, final(vs)@, value, seen@.0@.1.timestamp, seen@.0@.1.message_view),
            seen@.1.witnessed(self.history_id(), self.loc()),
            value <= pin_limit(self.slot_catalog().1),
            seen@.1.count() == value && seen@.1.point == seen@.0@.0,
            seen@.1.at() == seen@.0@.1.timestamp && seen@.1.message() == seen@.0@.1.message_view,
            seen@.1.view == final(vs)@,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self, order: Ordering) -> u64 {
        proof_decl! { let tracked seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (point, (_, (writes, _))) = &contents;
                let (observed, Ghost(event)) = self.atomic.load(order, Tracked(vs), Tracked(point));
                value = observed;
                proof {
                    let tracked observation = self.observe_count(writes, *point, event.timestamp, observed, event.message_view, vs@);
                    assert(history_bounded(point.hist(), pin_limit(self.slot_catalog().1)));
                    assert(point.hist().value(event.timestamp) == observed);
                    assert(observed <= pin_limit(self.slot_catalog().1));
                    seen = (Ghost((*point, event)), observation);
                }
            });
            value
        }};
        proof_with! { |= Tracked(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(source): Tracked<&RootPinSource>
            -> sampled: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                CountObservation, Option<RootZeroProgress>)>
        requires source.ready(self, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            sampled@.0@.0.loc() == self.loc(), sampled@.0@.1.loc() == self.loc(),
            sampled@.0@.2.success_order == Ordering::Relaxed,
            sampled@.0@.2.failure_order.is_none(), sampled@.0@.2.weak.is_none(),
            value > 0 ==> sampled@.0@.0.hist().is_max_timestamp(sampled@.0@.2.load_timestamp)
                && sampled@.0@.1.hist().is_max_timestamp(sampled@.0@.2.load_timestamp + 1),
            update_success(sampled@.0@.0, sampled@.0@.1, old(vs)@, final(vs)@, value, value, Ordering::Relaxed, sampled@.0@.2),
            sampled@.1.witnessed(self.history_id(), self.loc()),
            sampled@.1.point == sampled@.0@.1 && sampled@.1.view == final(vs)@,
            sampled@.1.at() == sampled@.0@.2.load_timestamp + 1,
            value <= pin_limit(self.slot_catalog().1),
            sampled@.1.count() == value && sampled@.1.message() == sampled@.0@.2.store_message_view,
            sampled@.2.is_some() == (value == 0),
            sampled@.2.is_some() ==> {
                let evidence = sampled@.2.unwrap();
                &&& evidence.conflicts(*source.initial, self, source.head.cohort_loc())
                &&& evidence.zero == (PinUpdate {
                    before: sampled@.0@.0, after: sampled@.0@.1, event: sampled@.0@.2,
                    entered: old(vs)@, returned: final(vs)@,
                })
            },
        opens_invariants [self.namespace(), source.head.namespace(), source.backing.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! { let tracked sampled; }
        let value = verus_exec_expr! {{
            let value;
            let tracked root_credit = create_open_invariant_credit();
            let tracked backing_credit = create_open_invariant_credit();
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut point, (mut state, (mut writes, rejected))) = contents;
                let ghost before = point;
                let ghost entered = vs@;
                let (word, Ghost(event)) = self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut point));
                value = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    let tracked progress = if word == 0 {
                        let step = PinUpdate { before, after: point, event, entered, returned: vs@ };
                        Some(source.head.zero_requires_root_change(
                            source, step, self, &state, &writes, root_credit, backing_credit,
                        ))
                    } else { None };
                    let old_region = state.value().region;
                    let region = apply_ref_update(before, point, old_region, word, word, event);
                    preserve_history_bound(before, point, event.load_timestamp + 1, word, event.store_message_view,
                        pin_limit(self.slot_catalog().1));
                    self.log.borrow().append(event.load_timestamp + 1, word, event.store_message_view, &mut writes);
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
                    let tracked observation = self.observe_count(
                        &writes, point, event.load_timestamp + 1, word, event.store_message_view, vs@);
                    sampled = (Ghost((before, point, event)), observation, progress);
                    contents = (point, (state, (writes, rejected)));
                }
            });
            value
        }};
        proof_with! { |= Tracked(sampled) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(catalog): Tracked<&SlotActorCatalog>,
             Tracked(actor): Tracked<&SlotActor>, Tracked(raw): Tracked<RawActorRight>,
             Tracked(backing): Tracked<&BackingInvariant>
            -> observed: Tracked<(Option<ReferenceUnits>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                CountObservation, Option<RawActorRight>)>
        requires
            self.wf(), 0 < expected <= pin_limit(self.slot_catalog().1),
            backing.namespace() != self.namespace(),
            backing.constant() == (self.key().budget.0, self.backing_id(), self.slot_catalog().0),
            (catalog.id(), catalog.capacity()) == self.slot_catalog(),
            actor.instance_id() == catalog.id(), actor.value().can_pin(),
            raw.instance_id() == catalog.id(), raw.key() == actor.key(), raw.value().is_none(),
        ensures
            observed@.0.is_some() == result.is_ok(),
            observed@.3 == if result.is_ok() { None } else { Some(raw) },
            observed@.2.count() <= pin_limit(self.slot_catalog().1),
            result.is_ok() ==> carries_raw(observed@.0.unwrap().token.multiset(), Some(actor.key())),
            result.is_ok() ==> observed@.0.unwrap().epoch_registered(self.epoch_ids()),
            ({
            let (before, after, event) = observed@.1@;
            &&& final(vs)@.contains(old(vs)@)
            &&& before.loc() == self.loc() && after.loc() == self.loc()
            &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Relaxed)
            &&& event.weak == Some(false)
            &&& observed@.2.witnessed(self.history_id(), self.loc())
            &&& observed@.2.point == before && observed@.2.view == final(vs)@
            &&& observed@.2.at() == event.load_timestamp && observed@.2.message() == event.load_message_view
            &&& observed@.2.count() == (if result.is_ok() { result.unwrap() } else { result.unwrap_err() })
            &&& match result {
                Ok(word) => {
                    &&& word == expected
                    &&& word as nat + 1 <= pin_limit(self.slot_catalog().1)
                    &&& observed@.0.unwrap().acquired(self, final(vs)@, 1)
                    &&& observed@.0.unwrap().point == after
                    &&& (super::trusted::refs_history::RefRegion {
                        first: observed@.0.unwrap().birth, last: event.load_timestamp
                    }).covers(before.hist())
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
        opens_invariants [self.namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn try_pin(&self, expected: u64) -> Result<u64, u64> {
        proof! { assert(pin_limit(self.slot_catalog().1) < u64::MAX); }
        let next = expected + 1;
        proof_decl! { let tracked held; let ghost evidence; let tracked observation; let tracked returned; }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(backing.inner() => registered => {
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut point, (mut state, (mut writes, mut rejected))) = contents;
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
                        let tracked model = self.model.borrow();
                        model.coverage_not_future(&state);
                        let ghost id = actor.key();
                        model.observe_raw_pins(&state);
                        catalog.expose(actor);
                        let tracked mut raw = raw;
                        if old_model.raw.dom().contains(id) {
                            let tracked duplicate = model.guard_raw(id, &state);
                            raw.unique(duplicate);
                            assert(false);
                        }
                        BackingPred::project_rejected_census(registered);
                        let census = BackingPred::rejected_census(registered);
                        let key = (self.id(), region.first);
                        assert(state.value().count > 0);
                        if rejected.is_none() {
                            registered.0.no_live_rejected_row(&registered.1.0, model, &state);
                        }
                        catalog.observed_raw_lane(id, None, &raw, &registered.1.1.1);
                        let tracked charged = catalog.start_raw_pin(id, actor.value(), self.id(), region.first,
                            actor, raw, &mut registered.1.1.1);
                        let tracked (Tracked(unit), Tracked(publication)) = model.take(region, charged, &mut state, charged);
                        if rejected.is_some() {
                            let tracked row = rejected.tracked_unwrap();
                            model.observe_rejected_raw(&state);
                            let tracked update = model.register_coverage_update(&mut state);
                            rejected = Some(registered.0.apply_coverage(&mut registered.1.0, row, update, None));
                            let actors = state.value().raw_units.dom();
                            project_live_raw_lanes(catalog, &registered.1.1.1, model, &state, actors);
                        }
                        let next_census = BackingPred::rejected_census(registered);
                        assert(next_census.0.remove(key) =~= census.0.remove(key));
                        assert(next_census.1.remove(id) =~= census.1.remove(id));
                        update_rejected_lanes(census, next_census, key, Some(id));
                        BackingPred::seal_rejected_census(registered);
                        model.bounded_count(&state);
                        preserve_history_bound(before, point, event.load_timestamp + 1, next, event.store_message_view,
                            pin_limit(self.slot_catalog().1));
                        self.log.borrow().append(event.load_timestamp + 1, next, event.store_message_view, &mut writes);
                        returned = None;
                        preserve_debt_cover(old_model.lease.unwrap().fields().debt, old_model.units, state.value().units,
                            event.load_message_view, event.store_message_view);
                        let tracked mut token = RefModel::refs_multiset::empty(self.id());
                        token.insert(unit);
                        let normal = RefUnit { raw: Some(id), birth: region.first, view: state.value().start_view };
                        units_weight(normal, 1);
                        assert(token.multiset() =~= Multiset::singleton(normal));
                        assert(token.multiset().count(token.multiset().choose()) > 0);
                        assert(token.multiset().choose() == normal);
                        assert(token.multiset().count(normal) == 1);
                        assert(raw_unit(token.multiset(), id) == normal);
                        assert(carries_raw(token.multiset(), Some(id)));
                        let publication_view = state.value().start_view;
                        assert(publication.value().binding.key == self.key());
                        assert(publication.value().view == publication_view);
                        assert(event.load_timestamp == old_region.last);
                        assert(event.load_message_view.contains(publication_view));
                        let tracked live = self.model.borrow().guard_record(state.value().lease.unwrap(), &state);
                        let tracked registry = live.registration().clone();
                        let tracked epoch_directory = if live.epoch_identity().birth.is_some() {
                            live.forward_epoch(publication_view, vs@);
                            let tracked lifetime = live.borrow_epoch(vs@);
                            Some(lifetime.project_allocator(vs@))
                        } else { None };
                        held = Some(ReferenceUnits { token, publication, registry, epoch_directory, birth: region.first, publication_view, point });
                    } else {
                        held = None;
                        returned = Some(raw);
                    }
                    let word = if out.is_ok() { out.unwrap() } else { out.unwrap_err() };
                    before.get_timestamp_loc(point, vs@);
                    observation = self.observe_count(
                        &writes, before, event.load_timestamp, word, event.load_message_view, vs@);
                    assert(before.hist().value(event.load_timestamp) == word);
                    assert(word <= pin_limit(self.slot_catalog().1));
                    evidence = (before, point, event);
                    contents = (point, (state, (writes, rejected)));
                }
            });
            });
            result
        }};
        proof_with! { |= Tracked((held, Ghost(evidence), observation, returned)) }
        result
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<ReferenceUnits>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(raw): Tracked<Option<&SlotActorCatalog>>, Ghost(actor): Ghost<Option<nat>>,
            Tracked(unspent): Tracked<Option<EscrowRight>>
            -> receipt: Tracked<(Option<(ZeroReferenceCount, RecordLease)>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                Option<RawActorRight>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>)>
        requires self.wf(), held.acquired(self, old(vs)@, amount), carries_raw(held.token.multiset(), actor),
            raw.is_some() == actor.is_some(),
            unspent.is_some() ==> {
                &&& actor.is_none()
                &&& unspent.unwrap().instance_id() == self.id() && unspent.unwrap().key() == held.birth
                &&& held.publication.value().initial_references() == amount
            },
            raw.is_some() ==> (raw.unwrap().id(), raw.unwrap().capacity()) == self.slot_catalog(),
            backing.namespace() != self.namespace(),
            backing.constant() == (self.key().budget.0, self.backing_id(), self.slot_catalog().0),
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
            &&& receipt@.2.is_some() == (actor.is_some()
                && !(receipt@.0.is_some() && receipt@.0.unwrap().0.rejected_birth().is_some()))
            &&& receipt@.2.is_some() ==> {
                let permit = receipt@.2.unwrap();
                permit.instance_id() == self.slot_catalog().0 && permit.key() == actor.unwrap() && permit.value().is_none()
            }
            &&& receipt@.3@.is_some() == (unspent.is_some() && before > amount)
            &&& receipt@.4.is_some() == receipt@.3@.is_some()
            &&& receipt@.3@.is_some() ==> {
                let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                let dec = RecordDecrement { subject, zero: None, before, prior, after, event, view: final(vs)@ };
                &&& receipt@.3@.unwrap().witnessed(dec, self.slot_catalog(), amount)
                &&& covers_handoff(receipt@.4.unwrap(), self.backing_id(), dec, receipt@.3@.unwrap())
            }
            &&& receipt@.0.is_some() == (before == amount)
            &&& receipt@.0.is_some() ==> {
                let (zero, lease) = receipt@.0.unwrap();
                &&& zero.ready(self, final(vs)@)
                &&& zero.point == after
                &&& zero.receipt.value().0 == event.load_timestamp + 1
                &&& zero.receipt.value().1 == event.store_message_view
                &&& zero.receipt.value().2.is_some() == zero.retiring.is_some()
                &&& zero.retiring.is_some() ==> {
                    let row = zero.retiring.unwrap();
                    &&& row.instance_id() == self.backing_id()
                    &&& row.value().catalog == self.slot_catalog().0
                    &&& row.key() == (self.id(), held.birth)
                    &&& row.value().birth == held.birth
                    &&& row.value().raw.is_none() && row.value().binding == lease.binding()
                    &&& actor.is_some() && row.value().retiring_actor == actor
                    &&& zero.receipt.value().2 == Some((held.birth, lease.binding(), actor.unwrap()))
                }
                &&& lease.binding() == held.publication.value().binding
                &&& zero.can_return(lease.binding().occupation, Some(self.backing_id()))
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
        proof_decl! { let tracked zero; let ghost evidence; let tracked returned; let ghost retained; let tracked handoff; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked (mut point, (mut state, (mut writes, mut rejected))) = contents;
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
                        preserve_history_bound(before, point, event.load_timestamp + 1, next, event.store_message_view,
                            pin_limit(self.slot_catalog().1));
                        self.log.borrow().append(event.load_timestamp + 1, next, event.store_message_view, &mut writes);
                        let old_model = state.value();
                        BackingPred::project_rejected_census(registered);
                        let census = BackingPred::rejected_census(registered);
                        let key = (self.id(), held.birth);
                        self.model.borrow().coverage_not_future(&state);
                        if rejected.is_none() {
                            registered.0.no_live_rejected_row(&registered.1.0, self.model.borrow(), &state);
                        }
                        if unspent.is_some() {
                            let tracked right = unspent.tracked_borrow();
                            self.model.borrow().observe_unspent_escrow(held.birth, &state, right);
                            assert(old_model.birth_count == amount);
                            assert(!old_model.escrowed);
                            assert(word > amount ==> !old_model.raw.dom().is_empty());
                        }

                        let debt = old_model.lease.unwrap().fields().debt;
                        let held_units = held.token.multiset();
                        self.model.borrow().observe_raw_pins(&state);
                        if actor.is_some() {
                            let raw = raw_unit(held_units, actor.unwrap());
                            assert(held_units.count(raw) == 1);
                            assert(old_model.units.count(raw) > 0);
                            assert(old_model.raw.dom().contains(actor.unwrap()));
                        }
                        let left = old_model.units.sub(held_units);
                        release_debt_cover(debt, old_model.units, held_units, event.load_message_view, caller,
                            event.store_message_view, held.birth);
                        let tracked mut charged;
                        if word == amount {
                            let old_lease = state.value().lease.unwrap();
                            let published_fields = held.publication.value().fields;
                            assert(held_units.add(left) =~= old_model.units);
                            assert(left.len() == 0);
                            super::trusted::lemma_multiset_empty_len(left);
                            if old_model.rejected {
                                self.model.borrow().observe_rejected_raw(&state);
                                let actor_key = old_model.raw.dom().choose();
                                let pin = old_model.raw_units[actor_key];
                                assert(held_units =~= old_model.units);
                                assert(held_units.count(pin) == 1);
                                assert(actor == Some(actor_key));
                            }
                            assert(debt.seen(event.store_message_view));
                            let published_view = state.value().start_view;
                            let tracked (Tracked(receipt), Tracked(mut lease), Tracked(right)) = self.model.borrow().release_last(
                                held.token.multiset(), region, event.store_message_view, actor, &mut state, held.token,
                            );
                            charged = if actor.is_some() {
                                let tracked mut right = right;
                                Some(right.tracked_remove(actor.unwrap()))
                            } else { None };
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
                            let tracked retiring = if rejected.is_some() {
                                let tracked row = rejected.tracked_unwrap();
                                let tracked update = self.model.borrow().register_coverage_update(&mut state);
                                let tracked final_right = charged.tracked_take();
                                registered.1.1.0.observed_raw_lane(final_right.key(), Some(key), &final_right, &registered.1.1.1);
                                Some(registered.0.apply_coverage(&mut registered.1.0, row, update, Some(final_right)))
                            } else { None };
                            rejected = None;
                            zero = Some((ZeroReferenceCount::from_count(receipt, point, retiring), lease));
                        } else {
                            let tracked right = self.model.borrow().release_some(
                                held.token.multiset(), region, actor, &mut state, held.token);
                            charged = if actor.is_some() {
                                let tracked mut right = right;
                                Some(right.tracked_remove(actor.unwrap()))
                            } else { None };
                            zero = None;
                        }
                        returned = if charged.is_some() {
                            let tracked right = charged.tracked_unwrap();
                            assert(right == old_model.raw[actor.unwrap()]);
                            let tracked catalog = raw.tracked_unwrap();
                            catalog.observed_raw_lane(actor.unwrap(), Some(key), &right, &registered.1.1.1);
                            Some(catalog.finish_raw_pin(actor.unwrap(), self.id(), held.birth, right, &mut registered.1.1.1))
                        } else {
                            None
                        };
                        if unspent.is_some() && word > amount {
                            assert(state.value().raw == old_model.raw);
                            let tracked birth = self.model.borrow().reject(held.birth, &mut state, unspent.tracked_unwrap());
                            let tracked (row, receipt) = registered.0.hand_off(&mut registered.1.0, birth, self.model.borrow(), &state);
                            rejected = Some(row);
                            handoff = Some(receipt);
                            assert(state.value().raw == old_model.raw);
                            let raw_actor = state.value().raw.dom().choose();
                            let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                            let decrement = RecordDecrement { subject, zero: None, before: word, prior: before, after: point,
                                event, view: vs@ };
                            retained = Some(RawRetainer::capture(self.model.borrow(), &state, raw_actor, decrement, amount));
                        } else {
                            retained = None;
                            handoff = None;
                            if rejected.is_some() {
                                let tracked row = rejected.tracked_unwrap();
                                self.model.borrow().observe_rejected_raw(&state);
                                let tracked update = self.model.borrow().register_coverage_update(&mut state);
                                rejected = Some(registered.0.apply_coverage(&mut registered.1.0, row, update, None));
                            }
                        }
                        if rejected.is_some() {
                            let actors = state.value().raw_units.dom();
                            self.model.borrow().observe_rejected_raw(&state);
                            project_live_raw_lanes(&registered.1.1.0, &registered.1.1.1, self.model.borrow(), &state, actors);
                        }
                        let cleared = if returned.is_some() { actor } else { None };
                        let next_census = BackingPred::rejected_census(registered);
                        assert(next_census.0.remove(key) =~= census.0.remove(key));
                        if cleared.is_some() {
                            let id = cleared.unwrap();
                            assert(next_census.1.remove(id) =~= census.1.remove(id));
                        }
                        update_rejected_lanes(census, next_census, key, cleared);
                        BackingPred::seal_rejected_census(registered);
                        evidence = (before, point, event);
                        contents = (point, (state, (writes, rejected)));
                    }
                });
            });
            value
        }};
        proof_with! { |= Tracked((zero, Ghost(evidence), returned, Ghost(retained), handoff)) }
        value
    }
}
