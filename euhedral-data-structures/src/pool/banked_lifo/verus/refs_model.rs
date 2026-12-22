// verus: proven
//! Exclusive zero ownership and live reference units for a recycled record.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use super::super::epoch::EpochRetirement;
use super::super::free_ids::FreeIds;
use super::super::record::NO_DEBT;
use super::super::references::ReferenceCount;
use super::IdStart;
use super::UniqueElementToken;
use super::backings::{BackingPred, BackingState, ChargeTicket};
use super::debt_calls::{DebtCheckout, DebtResult, debt_calls};
use super::epoch_charges::epoch_charges;
use super::epoch_refs::{EpochIdentity, EpochLifetime};
use super::epoch_word::EpochReset;
use super::id_model::IdLease;
use super::id_model::OccupationId;
use super::inventory::bitmap_inventory;
use super::lemma_len_subset;
use super::lemma_multiset_empty_len;
use super::metadata::{MetadataBinding, MetadataKey};
use super::record_fields::{FieldStamp, FieldState, FieldWriter, VacantRecord};
use super::refs_history::RefRegion;
use super::rejected_records::{RejectedRetirement, RejectedRow};
use super::slot_actors::RawActorRight;

euhedral_weak_memory::objective_tokens!(ref_model {
    Instance,
    state,
    refs,
    zero,
    root_candidates,
    debt_drafts,
    escrow_rights,
    rejections,
    coverage_updates
});

verus! {

broadcast use {group_multiset_axioms, group_view_history, group_thread_view_axioms};

pub ghost struct RefState {
    pub region: RefRegion,
    pub count: nat,
    pub start_view: ThreadView,
    pub lease: Option<RecordLease>,
    pub publication: Option<RecordPublication>,
    pub units: Multiset<RefUnit>,
    pub taking_debt: Option<DebtCheckout>,
    pub attempts: Map<nat, debt_calls::issued>,
    pub birth_count: nat,
    pub raw: Map<nat, RawActorRight>,
    pub raw_units: Map<nat, RefUnit>,
    pub escrowed: bool,
    pub rejected: bool,
    pub zero_rejection: Option<(nat, MetadataBinding, nat)>,
    pub coverage_updated: Option<nat>,
}

impl RefState {
    pub open spec fn raw_pins(self, catalog: InstanceId) -> bool {
        &&& self.raw_units.dom() == self.raw.dom()
        &&& forall|actor: nat| #[trigger] self.raw.dom().contains(actor) ==> {
            let right = self.raw[actor];
            let unit = self.raw_units[actor];
            &&& right.instance_id() == catalog && right.key() == actor
            &&& self.publication.is_some()
            &&& right.value() == Some((self.publication.unwrap().binding.key.refs.1, self.region.first))
            &&& unit.raw == Some(actor) && self.units.count(unit) == 1
        }
        &&& forall|unit: RefUnit| #[trigger] self.units.count(unit) > 0 && unit.raw.is_some() ==>
            self.raw.dom().contains(unit.raw.unwrap()) && self.raw_units[unit.raw.unwrap()] == unit
    }
}

pub open spec fn raw_unit(held: Multiset<RefUnit>, actor: nat) -> RefUnit {
    choose|unit: RefUnit| #[trigger] held.count(unit) > 0 && unit.raw == Some(actor)
}

pub open spec fn carries_raw(held: Multiset<RefUnit>, actor: Option<nat>) -> bool {
    match actor {
        None => forall|unit: RefUnit| #[trigger] held.count(unit) > 0 ==> unit.raw.is_none(),
        Some(id) => {
            let raw = raw_unit(held, id);
            &&& held.count(raw) == 1 && raw.raw == Some(id)
            &&& forall|unit: RefUnit| #[trigger] held.count(unit) > 0 && unit.raw.is_some() ==> unit == raw
        },
    }
}

pub(in crate::pool::banked_lifo) proof fn carries_raw_single(held: Multiset<RefUnit>, actor: Option<nat>)
    requires held.len() == 1,
    ensures carries_raw(held, actor) <==> held.choose().raw == actor,
{
    let unit = held.choose();
    let rest = held.remove(unit);
    assert(held.count(unit) > 0);
    assert(rest.len() == 0);
    lemma_multiset_empty_len(rest);
    assert(rest.insert(unit) =~= held);
    assert(held =~= Multiset::singleton(unit));
    if unit.raw.is_some() {
        assert(raw_unit(held, unit.raw.unwrap()) == unit);
    }
    if actor.is_some() && carries_raw(held, actor) {
        assert(raw_unit(held, actor.unwrap()) == unit);
    }
}

pub(in crate::pool::banked_lifo) proof fn carries_raw_join(
    ordinary: Multiset<RefUnit>, pinned: Multiset<RefUnit>, actor: nat,
)
    requires carries_raw(ordinary, None), carries_raw(pinned, Some(actor)),
    ensures carries_raw(ordinary.add(pinned), Some(actor)),
        carries_raw(pinned.add(ordinary), Some(actor)),
{
    let raw = raw_unit(pinned, actor);
    let joined = ordinary.add(pinned);
    assert(ordinary.count(raw) == 0);
    assert(joined.count(raw) == 1);
    assert forall|unit: RefUnit| #[trigger] joined.count(unit) > 0 && unit.raw.is_some() implies unit == raw by {
        assert(ordinary.count(unit) == 0);
        assert(pinned.count(unit) > 0);
    }
    assert(raw_unit(joined, actor) == raw);
    assert(joined =~= pinned.add(ordinary));
}

pub ghost struct RecordDecrement {
    pub subject: ((InstanceId, nat), RecordPublication),
    pub zero: Option<ref_model::zero>,
    pub before: u64,
    pub prior: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub view: ThreadView,
}

impl RecordDecrement {
    pub(in crate::pool::banked_lifo) open spec fn retiring_actor(self) -> Option<nat> {
        if self.zero.is_some() && self.zero.unwrap().value().2.is_some() {
            Some(self.zero.unwrap().value().2.unwrap().2)
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, count: &ReferenceCount, amount: u64, entered: ThreadView,
    ) -> bool {
        let ((id, birth), origin) = self.subject;
        &&& amount <= self.before
        &&& id == count.id() && origin.binding.key == count.key()
        &&& self.prior.hist().contains_timestamp(birth)
        &&& self.prior.hist().thread_view(birth) == origin.view
        &&& birth <= self.event.load_timestamp
        &&& self.prior.loc() == count.loc() && self.after.loc() == count.loc()
        &&& self.prior.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& self.event.success_order == Ordering::AcqRel
        &&& self.event.failure_order.is_none() && self.event.weak.is_none()
        &&& self.zero.is_some() == (self.before == amount)
        &&& self.zero.is_some() ==> {
            let zero = self.zero.unwrap();
            &&& zero.instance_id() == id
            &&& zero.value().0 == self.event.load_timestamp + 1
            &&& zero.value().1 == self.event.store_message_view
            &&& zero.value().2.is_some() ==> {
                let (rejected_birth, binding, _) = zero.value().2.unwrap();
                rejected_birth == birth && binding == origin.binding
            }
        }
        &&& update_success(self.prior, self.after, entered, self.view,
            self.before, (self.before - amount) as u64, Ordering::AcqRel, self.event)
    }
}

pub ghost struct RecordPublication {
    pub binding: MetadataBinding,
    pub fields: FieldState,
    pub epoch: EpochIdentity,
    pub epoch_reset: EpochReset,
    pub epoch_backing: Option<InstanceId>,
    pub view: ThreadView,
}

impl RecordPublication {
    pub open spec fn initial_references(self) -> nat {
        (self.fields.birth.point.hist().value(self.fields.birth.last) as nat + 1) as nat
    }

    pub(in crate::pool::banked_lifo) open spec fn backed_by(self, backing: InstanceId) -> bool {
        self.epoch_backing == if self.epoch.birth.is_some() { Some(backing) } else { None }
    }
}

pub(in crate::pool::banked_lifo) open spec fn record_epoch_charge(
    key: MetadataKey, epoch: EpochLifetime, inline_charge: Option<epoch_charges::slots>,
) -> bool {
    if epoch.identity().birth.is_some() {
        &&& epoch.identity().key.budget == key.budget
        &&& epoch.charge() == Some(key.index as int)
        &&& inline_charge.is_none()
    } else {
        &&& epoch.charge().is_none()
        &&& inline_charge.is_some()
        &&& key.record_charge(inline_charge.unwrap())
    }
}

pub tracked struct RecordLease {
    ghost key: MetadataKey,
    tracked token: IdLease,
    tracked writer: FieldWriter,
    tracked registry: IdStart::ready,
    tracked epoch: Option<EpochLifetime>,
    tracked inline_charge: Option<epoch_charges::slots>,
    ghost epoch_identity: EpochIdentity,
    ghost epoch_charge: Option<int>,
}

impl RecordLease {
    pub(in crate::pool::banked_lifo) open spec fn key(self) -> MetadataKey { self.binding().key }

    pub closed spec fn fields(self) -> FieldState { self.writer@ }

    pub(in crate::pool::banked_lifo) closed spec fn writer_matches(self) -> bool { self.writer.id() == self.key.writer }

    pub closed spec fn binding(self) -> MetadataBinding {
        MetadataBinding {
            key: self.key, instance: self.token.instance_id(), bit: self.token.bit(),
            occupation: self.token.occupation_id(), anchor: self.token.anchor_id(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(self, ids: &FreeIds, id: usize) -> bool {
        self.binding().matches(ids, id)
    }

    pub(in crate::pool::banked_lifo) proof fn distinct_reservation(
        tracked &self, ids: &FreeIds, live: usize, proposed: usize, tracked claim: &mut IdLease,
    )
        requires self.matches(ids, live), ids.owns(proposed, *old(claim)),
        ensures live != proposed, *final(claim) == *old(claim),
    {
        if live == proposed {
            claim.token.unique(&self.token.token);
            assert(false);
        }
    }

    pub closed spec fn epoch(self) -> Option<EpochLifetime> { self.epoch }

    pub closed spec fn epoch_identity(self) -> EpochIdentity { self.epoch_identity }

    pub closed spec fn epoch_charge(self) -> Option<int> { self.epoch_charge }

    pub closed spec fn inline_charge(self) -> Option<epoch_charges::slots> { self.inline_charge }

    pub(in crate::pool::banked_lifo) open spec fn owns_epoch(self, view: ThreadView) -> bool {
        &&& self.epoch().is_some()
        &&& self.epoch().unwrap().identity() == self.epoch_identity()
        &&& self.epoch().unwrap().charge() == self.epoch_charge()
        &&& self.epoch().unwrap().seen(view)
        &&& record_epoch_charge(self.key(), self.epoch().unwrap(), self.inline_charge())
        &&& self.epoch_id_matches()
    }

    pub(in crate::pool::banked_lifo) open spec fn epoch_id_matches(self) -> bool {
        self.fields().epoch.point.hist().value(self.fields().epoch.last) == self.epoch_identity().index() as u64
            && (self.epoch_charge().is_some() ==> self.epoch_charge().unwrap() == self.key().index)
    }

    pub(in crate::pool::banked_lifo) open spec fn can_return_epoch(self, retired: Option<EpochRetirement>) -> bool {
        &&& self.epoch().is_none()
        &&& retired.is_some() == self.epoch_charge().is_some()
        &&& if retired.is_some() {
            &&& self.inline_charge().is_none()
            &&& retired.unwrap().matches(self.epoch_identity(), self.epoch_charge().unwrap())
            &&& self.key().record_charge(retired.unwrap().charge())
        } else {
            &&& self.epoch_identity().birth.is_none()
            &&& self.inline_charge().is_some()
            &&& self.key().record_charge(self.inline_charge().unwrap())
        }
    }

    pub open spec fn publication(self, view: ThreadView) -> RecordPublication {
        RecordPublication {
            binding: self.binding(), fields: self.fields(), epoch: self.epoch_identity(),
            epoch_reset: self.epoch().unwrap().reset(),
            epoch_backing: self.epoch().unwrap().backing(), view,
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward_epoch(tracked &self, prior: ThreadView, later: ThreadView)
        requires self.owns_epoch(prior), later.contains(prior),
        ensures self.owns_epoch(later),
    {
        let tracked epoch = self.epoch.tracked_borrow();
        epoch.forward(prior, later);
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_epoch(
        tracked &self, view: ThreadView,
    ) -> (tracked lifetime: &EpochLifetime)
        requires self.owns_epoch(view),
        ensures lifetime.seen(view), lifetime == self.epoch().unwrap(), lifetime.identity() == self.epoch_identity(),
    {
        self.epoch.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_permit(
        tracked &self, view: ThreadView,
    ) -> (tracked permit: &ChargeTicket)
        requires
            self.owns_epoch(view), self.epoch_identity().birth.is_some(),
            self.epoch().unwrap().pin().unwrap().permit.is_some(),
        ensures *permit == self.epoch().unwrap().pin().unwrap().permit.unwrap(),
    {
        let tracked epoch = self.epoch.tracked_borrow();
        let tracked pin = epoch.borrow_pin(view);
        pin.permit.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn replace_epoch_permit(
        tracked &mut self, tracked new: Option<ChargeTicket>, view: ThreadView,
    ) -> (tracked previous: Option<ChargeTicket>)
        requires
            old(self).owns_epoch(view), old(self).epoch_identity().birth.is_some(),
            new.is_some() ==> old(self).epoch().unwrap().pin().unwrap().matching_permit(new.unwrap()),
        ensures
            final(self).owns_epoch(view),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).epoch().unwrap().reset() == old(self).epoch().unwrap().reset(),
            final(self).epoch().unwrap().backing() == old(self).epoch().unwrap().backing(),
            final(self).epoch().unwrap().pin().unwrap().charge_key()
                == old(self).epoch().unwrap().pin().unwrap().charge_key(),
            final(self).epoch().unwrap().pin().unwrap().permit == new,
            previous == old(self).epoch().unwrap().pin().unwrap().permit,
            previous.is_some() ==> final(self).epoch().unwrap().pin().unwrap().matching_permit(previous.unwrap()),
            final(self).binding() == old(self).binding(),
            final(self).writer_matches() == old(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == old(self).fields(), final(self).inline_charge() == old(self).inline_charge(),
    {
        let tracked mut epoch = self.epoch.tracked_take();
        let tracked previous = epoch.replace_permit(new, view);
        self.epoch = Some(epoch);
        previous
    }

    pub(in crate::pool::banked_lifo) proof fn take_epoch(
        tracked &mut self, tracked zero: &ZeroReferenceCount, view: ThreadView,
    ) -> (tracked lifetime: EpochLifetime)
        requires
            old(self).owns_epoch(view), zero.ready_at(old(self).key().refs, view),
        ensures
            lifetime == old(self).epoch().unwrap(),
            lifetime.seen(view), lifetime.identity() == old(self).epoch_identity(),
            lifetime.charge() == old(self).epoch_charge(),
            final(self).epoch().is_none(),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).inline_charge() == old(self).inline_charge(),
            final(self).binding() == old(self).binding(),
            final(self).writer_matches() == old(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == old(self).fields(),
    {
        self.epoch.tracked_take()
    }

    pub(in crate::pool::banked_lifo) closed spec fn registered(self) -> bool {
        self.binding().registered_by(self.registry) && self.token.census_matches()
    }

    pub(in crate::pool::banked_lifo) proof fn registration(tracked &self) -> (tracked ready: &IdStart::ready)
        requires self.registered(),
        ensures self.binding().registered_by(*ready),
    {
        &self.registry
    }

    pub(in crate::pool::banked_lifo) proof fn matches_directory(
        tracked &self, ids: &FreeIds, id: usize, tracked ready: &IdStart::ready,
    )
        requires
            self.registered(), ids.wf(), ids.started(*ready),
            self.key().registry == ids.start_id(),
            self.key().index == id,
            ids.keys().dom().contains(id as nat), ids.keys()[id as nat] == self.key(),
        ensures self.matches(ids, id),
    {
        self.binding().matches_directory(ids, id, &self.registry, ready);
    }

    pub(in crate::pool::banked_lifo) proof fn from_claim(
        ids: &FreeIds, id: usize, tracked lease: IdLease, tracked writer: FieldWriter,
        tracked ready: IdStart::ready, tracked epoch: EpochLifetime, view: ThreadView,
        tracked inline_charge: Option<epoch_charges::slots>,
    ) -> (tracked result: Self)
        requires
            ids.wf(), ids.started(ready), ids.owns(id, lease), ids.keys().dom().contains(id as nat),
            !ids.keys()[id as nat].is_epoch,
            writer.id() == ids.keys()[id as nat].writer,
            epoch.seen(view), record_epoch_charge(ids.keys()[id as nat], epoch, inline_charge),
            writer@.epoch.point.hist().value(writer@.epoch.last) == epoch.identity().index() as u64,
        ensures
            result.matches(ids, id), result.key() == ids.keys()[id as nat],
            result.binding().occupation == lease.occupation_id(),
            result.fields() == writer@, result.writer_matches(), result.registered(), result.owns_epoch(view),
            result.epoch() == Some(epoch), result.epoch_identity() == epoch.identity(), result.epoch_charge() == epoch.charge(),
    {
        ids.registered_key(id);
        ids.registered_word(id, ready);
        ids.anchor_agrees(lease);
        Self { key: ids.keys()[id as nat], token: lease, writer, registry: ready,
            epoch: Some(epoch), epoch_identity: epoch.identity(), epoch_charge: epoch.charge(), inline_charge }
    }

    pub(in crate::pool::banked_lifo) proof fn writer(tracked &self) -> (tracked have: &FieldWriter)
        requires self.writer_matches(),
        ensures have.id() == self.key().writer, have@ == self.fields(),
    {
        &self.writer
    }

    pub(in crate::pool::banked_lifo) proof fn update_writer(
        tracked &mut self, tracked authority: &mut GhostVarAuth<FieldState>, state: FieldState,
    )
        requires
            old(self).writer_matches(), old(authority).id() == old(self).key().writer,
            state.epoch == old(self).fields().epoch,
        ensures
            final(self).binding() == old(self).binding(),
            final(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == state,
            final(self).epoch() == old(self).epoch(),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).inline_charge() == old(self).inline_charge(),
            final(authority).id() == old(authority).id(),
            final(authority)@ == state,
    {
        authority.update(&mut self.writer, state);
    }

    pub(in crate::pool::banked_lifo) proof fn for_return(
        tracked self, ids: &FreeIds, id: usize, view: ThreadView, tracked zero: ZeroReferenceCount,
        tracked retired: Option<EpochRetirement>,
    ) -> (tracked result: (IdLease, VacantRecord))
        requires self.matches(ids, id), self.registered(), self.writer_matches(), self.fields().seen(view),
            !self.key().is_epoch, zero.ready_at(self.key().refs, view), self.can_return_epoch(retired),
        ensures
            ids.owns(id, result.0), result.1.returning_at(ids.keys()[id as nat], view),
            result.1.zero == zero,
            result.0.occupation_id() == self.binding().occupation,
    {
        let tracked charge;
        if retired.is_some() {
            let tracked value = retired.tracked_unwrap();
            charge = value.into_charge();
        } else {
            charge = self.inline_charge.tracked_unwrap();
        }
        ids.anchor_agrees(self.token);
        (self.token, VacantRecord { zero, writer: self.writer, charge: Some(charge) })
    }
}

pub ghost struct RefUnit {
    pub raw: Option<nat>,
    pub birth: nat,
    pub view: ThreadView,
}

pub open spec fn units(unit: RefUnit, n: nat) -> Multiset<RefUnit>
    decreases n,
{
    if n == 0 { Multiset::empty() } else { units(unit, (n - 1) as nat).insert(unit) }
}

pub(in crate::pool::banked_lifo) proof fn units_weight(unit: RefUnit, n: nat)
    ensures
        units(unit, n).len() == n,
        forall|key: RefUnit| #[trigger] units(unit, n).count(key)
            == if key == unit { n } else { 0 },
    decreases n,
{
    if n != 0 {
        units_weight(unit, (n - 1) as nat);
        assert(units(unit, n) == units(unit, (n - 1) as nat).insert(unit));
    }
}

pub(in crate::pool::banked_lifo) proof fn refresh_debt_reference(
    original: Multiset<RefUnit>, refreshed: Multiset<RefUnit>, unit: RefUnit, new_unit: RefUnit,
    birth: nat, before: ThreadView, after: ThreadView,
)
    requires
        unit == original.choose(), original.count(unit) > 0,
        new_unit == (RefUnit { raw: unit.raw, birth, view: after }),
        refreshed == original.remove(unit).insert(new_unit),
        view_covers(original, birth, before), after.contains(before),
    ensures
        view_covers(refreshed, birth, after),
        carries_raw(original, None) ==> carries_raw(refreshed, None),
        original.len() == 1 ==> refreshed.choose().raw == original.choose().raw,
{
    assert forall|item: RefUnit| #[trigger] refreshed.count(item) > 0 implies
        item.birth == birth && after.contains(item.view) by {
        if item != new_unit { assert(original.count(item) > 0); }
    }
    if carries_raw(original, None) {
        assert forall|item: RefUnit| #[trigger] refreshed.count(item) > 0 implies item.raw.is_none() by {
            if item != new_unit { assert(original.count(item) > 0); }
        }
    }
    if original.len() == 1 {
        assert(original.remove(unit).len() == 0);
        lemma_multiset_empty_len(original.remove(unit));
        assert(refreshed =~= Multiset::singleton(new_unit));
        assert(refreshed.choose() == new_unit);
    }
}

pub(in crate::pool::banked_lifo) open spec fn view_covers(units: Multiset<RefUnit>, birth: nat, view: ThreadView) -> bool {
    forall|unit: RefUnit| #[trigger] units.count(unit) > 0 ==> unit.birth == birth && view.contains(unit.view)
}

pub(in crate::pool::banked_lifo) open spec fn debt_covered(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, view: ThreadView,
) -> bool {
    debt.seen(view) || exists|unit: RefUnit| #[trigger] available.count(unit) > 0 && debt.seen(unit.view)
}

pub(in crate::pool::banked_lifo) proof fn preserve_debt_cover(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, next: Multiset<RefUnit>,
    before: ThreadView, after: ThreadView,
)
    requires debt_covered(debt, available, before), available.subset_of(next), after.contains(before),
    ensures debt_covered(debt, next, after),
{
    if debt.seen(before) {
        debt.forward(before, after);
    } else {
        let unit = choose|unit: RefUnit| available.count(unit) > 0 && #[trigger] debt.seen(unit.view);
        assert(next.count(unit) > 0);
    }
}

pub(in crate::pool::banked_lifo) proof fn release_debt_cover(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, removed: Multiset<RefUnit>,
    before: ThreadView, held: ThreadView, after: ThreadView, birth: nat,
)
    requires
        debt_covered(debt, available, before),
        view_covers(removed, birth, held),
        removed.subset_of(available),
        after.contains(held), after.contains(before),
    ensures debt_covered(debt, available.sub(removed), after),
{
    if debt.seen(before) {
        debt.forward(before, after);
    } else {
        let unit = choose|unit: RefUnit| available.count(unit) > 0 && #[trigger] debt.seen(unit.view);
        if removed.count(unit) > 0 {
            debt.forward(unit.view, held);
            debt.forward(held, after);
        } else {
            assert(available.sub(removed).count(unit) > 0);
        }
    }
}

proof fn independent_bundle(old: Multiset<RefUnit>, taken: Multiset<RefUnit>, birth: nat)
    requires
        taken.subset_of(old),
        forall|unit: RefUnit| #[trigger] old.count(unit) > 0 ==> unit.birth == birth,
    ensures
        taken.len() <= old.len(),
        forall|unit: RefUnit| #[trigger] taken.count(unit) > 0 ==> unit.birth == birth,
{
    assert(taken.add(old.sub(taken)) =~= old);
}

} // verus!

tokenized_state_machine! {
    ref_model {
        fields {
            #[sharding(constant)]
            pub debt_source: InstanceId,
            #[sharding(constant)]
            pub slot_catalog: (InstanceId, u32),
            #[sharding(constant)]
            pub record: InstanceId,
            #[sharding(variable)]
            pub state: RefState,
            #[sharding(option)]
            pub zero: Option<(nat, ThreadView, Option<(nat, MetadataBinding, nat)>)>,
            #[sharding(multiset)]
            pub refs: Multiset<RefUnit>,
            #[sharding(storage_option)]
            pub stored_lease: Option<RecordLease>,
            #[sharding(persistent_map)]
            pub publications: Map<nat, RecordPublication>,
            #[sharding(map)]
            pub root_candidates: Map<nat, RecordPublication>,
            #[sharding(map)]
            pub debt_drafts: Map<nat, RecordPublication>,
            #[sharding(map)]
            pub escrow_rights: Map<nat, ()>,
            #[sharding(map)]
            pub rejections: Map<nat, RejectedCoverage>,
            #[sharding(map)]
            pub coverage_updates: Map<nat, RejectedCoverage>,
            #[sharding(storage_map)]
            pub raw_rights: Map<nat, RawActorRight>,
            #[sharding(storage_map)]
            pub consumed: Map<nat, debt_calls::issued>,
            #[sharding(persistent_map)]
            pub exchanges: Map<nat, DebtResult>,
        }

        #[invariant]
        pub fn live_lease(&self) -> bool {
            &&& self.stored_lease == self.state.lease
            &&& !(self.state.lease.is_some() && self.state.taking_debt.is_some())
            &&& (self.state.lease.is_some() || self.state.taking_debt.is_some()) == (self.state.count > 0)
        }

        #[invariant]
        pub fn publication_history(&self) -> bool {
            let birth = self.state.region.first;
            &&& forall|at: nat| #[trigger] self.publications.dom().contains(at) ==> at <= birth
            &&& self.state.publication.is_some() == (self.state.count > 0)
            &&& self.state.publication.is_some() ==> {
                let current = self.state.publication.unwrap();
                &&& self.publications.dom().contains(birth)
                &&& self.publications[birth] == current
                &&& self.state.lease.is_some() ==> {
                    let lease = self.state.lease.unwrap();
                    &&& lease.binding() == current.binding && lease.epoch_identity() == current.epoch
                }
                &&& self.state.taking_debt.is_some() ==> {
                    let checkout = self.state.taking_debt.unwrap();
                    &&& checkout.binding == current.binding && checkout.epoch_identity == current.epoch
                }
                &&& current.view == self.state.start_view
                &&& current.initial_references() == self.state.birth_count
            }
        }

        #[invariant]
        pub fn root_candidates_are_publications(&self) -> bool {
            &&& forall|at: nat| #[trigger] self.root_candidates.dom().contains(at) ==>
                self.publications.dom().contains(at) && self.root_candidates[at] == self.publications[at]
            &&& forall|at: nat| #[trigger] self.debt_drafts.dom().contains(at) ==>
                self.publications.dom().contains(at) && self.debt_drafts[at] == self.publications[at]
        }

        #[invariant]
        pub fn consumed_calls(&self) -> bool {
            &&& self.consumed == self.state.attempts
            &&& forall|id: nat| #[trigger] self.consumed.dom().contains(id) ==> {
                &&& self.consumed[id].instance_id() == self.debt_source
                &&& self.consumed[id].key() == id
            }
            &&& self.exchanges.dom().subset_of(self.state.attempts.dom())
            &&& self.state.taking_debt.is_some() ==> {
                let call = self.state.taking_debt.unwrap().call;
                &&& self.state.attempts.dom().contains(call)
                &&& !self.exchanges.dom().contains(call)
            }
        }

        #[invariant]
        pub fn debt_paid(&self) -> bool {
            forall|call: nat| #[trigger] self.exchanges.dom().contains(call) ==> {
                let result = self.exchanges[call];
                &&& result.birth <= self.state.region.first
                &&& result.birth == self.state.region.first && result.value != NO_DEBT as u64 ==> {
                    &&& self.state.publication.is_some()
                    &&& result.record == self.state.publication.unwrap().binding.key
                    &&& self.state.lease.is_some() ==> {
                        let fields = self.state.lease.unwrap().fields();
                        fields.debt.last > fields.first_debt
                    }
                    &&& self.state.taking_debt.is_some() ==> {
                        let fields = self.state.taking_debt.unwrap().fields;
                        fields.debt.last > fields.first_debt
                    }
                }
            }
        }

        #[invariant]
        pub fn count_refs(&self) -> bool {
            &&& self.state.count == self.refs.len()
            &&& self.state.units == self.refs
        }

        #[invariant]
        pub fn only_current_refs(&self) -> bool {
            forall|unit: RefUnit| #[trigger] self.refs.count(unit) > 0
                ==> unit.birth == self.state.region.first
        }

        #[invariant]
        pub fn slot_pin_bound(&self) -> bool {
            &&& self.state.birth_count <= self.slot_catalog.1 + 1
            &&& self.state.raw.dom().subset_of(Set::<nat>::range(0, self.slot_catalog.1 as nat))
            &&& self.state.count <= self.state.birth_count + self.state.raw.dom().len()
                + if self.state.escrowed { 1nat } else { 0nat }
        }

        #[invariant]
        pub fn raw_pin_rights(&self) -> bool {
            self.raw_rights == self.state.raw && self.state.raw_pins(self.slot_catalog.0)
        }

        #[invariant]
        pub fn unused_escrow(&self) -> bool {
            &&& forall|at: nat| #[trigger] self.escrow_rights.dom().contains(at) ==> at <= self.state.region.first
            &&& self.escrow_rights.dom().contains(self.state.region.first) ==> !self.state.escrowed
            &&& forall|birth: nat| #[trigger] self.rejections.dom().contains(birth) ==>
                birth <= self.state.region.first && !self.escrow_rights.dom().contains(birth)
        }

        #[invariant]
        pub fn rejected_is_raw_only(&self) -> bool {
            self.state.rejected ==> {
                &&& 0 < self.state.count <= self.state.raw.dom().len()
                &&& !self.escrow_rights.dom().contains(self.state.region.first)
            }
        }

        #[invariant]
        pub fn current_rejection_known(&self) -> bool {
            self.state.rejected ==
                (self.state.count > 0 && self.rejections.dom().contains(self.state.region.first))
        }

        property! {
            observe_current_rejection(birth: nat, coverage: RejectedCoverage) {
                have rejections >= [birth => coverage];
                require(pre.state.count > 0 && pre.state.region.first == birth);
                assert(pre.state.rejected);
            }
        }

        #[invariant]
        pub fn coverage_update_order(&self) -> bool {
            &&& self.state.zero_rejection.is_some() ==> self.state.count == 0
            &&& forall|at: nat| #[trigger] self.coverage_updates.dom().contains(at) ==>
                at < self.state.region.first || self.state.coverage_updated.is_some()
                    && at <= self.state.coverage_updated.unwrap()
            &&& self.state.coverage_updated.is_some() ==> self.state.coverage_updated.unwrap() <= self.state.region.last
        }

        #[invariant]
        pub fn zero_ownership(&self) -> bool {
            &&& self.zero.is_some() == (self.state.count == 0)
            &&& self.zero.is_some() ==> self.zero.unwrap() == (self.state.region.first, self.state.start_view, self.state.zero_rejection)
        }

        init! {
            start(first: nat, view: ThreadView, debt_source: InstanceId, slot_catalog: (InstanceId, u32), record: InstanceId) {
                init debt_source = debt_source;
                init slot_catalog = slot_catalog;
                init record = record;
                init state = RefState { region: RefRegion { first, last: first }, count: 0, start_view: view, lease: None, publication: None, units: Multiset::empty(), taking_debt: None, attempts: Map::empty(),
                    birth_count: 0, raw: Map::empty(), raw_units: Map::empty(), escrowed: false, rejected: false,
                    zero_rejection: None, coverage_updated: None };
                init escrow_rights = Map::empty();
                init rejections = Map::empty();
                init coverage_updates = Map::empty();
                init raw_rights = Map::empty();
                init zero = Some((first, view, None));
                init refs = Multiset::empty();
                init stored_lease = None;
                init publications = Map::empty();
                init root_candidates = Map::empty();
                init debt_drafts = Map::empty();
                init consumed = Map::empty();
                init exchanges = Map::empty();
            }
        }

        transition! {
            publish(previous: (nat, ThreadView, Option<(nat, MetadataBinding, nat)>), at: nat, count: nat, message: ThreadView, lease: RecordLease) {
                require(0 < count <= pre.slot_catalog.1 + 1);
                require(at > pre.state.region.first && at > pre.state.region.last);
                require(pre.state.raw.dom().is_empty());
                remove zero -= Some(previous);
                let introduced = units(RefUnit { raw: None, birth: at, view: message }, count);
                add refs += (introduced);
                deposit stored_lease += Some(lease);
                let made = lease.publication(message);
                require(made.initial_references() == count);
                add publications (union)= [at => made];
                add root_candidates += [at => made];
                add debt_drafts += [at => made];
                add escrow_rights += [at => ()];
                update state = RefState {
                    region: RefRegion { first: at, last: at }, count, start_view: message,
                    lease: Some(lease), publication: Some(made), units: introduced, taking_debt: None, attempts: pre.state.attempts,
                    birth_count: count, raw: Map::empty(), raw_units: Map::empty(), escrowed: false, rejected: false,
                    zero_rejection: None, coverage_updated: None,
                };
            }
        }

        transition! {
            sample(region: RefRegion) {
                require(region.first == pre.state.region.first && region.last >= pre.state.region.last);
                update state = RefState { region, ..pre.state };
            }
        }

        property! {
            bounded_count() {
                assert(pre.state.count <= 2 * pre.slot_catalog.1 as nat + 2) by {
                    let range = Set::<nat>::range(0, pre.slot_catalog.1 as nat);
                    range_set_properties(0nat, pre.slot_catalog.1 as nat);
                    lemma_len_subset(pre.state.raw.dom(), range);
                };
            }
        }

        property! {
            observe_unspent_escrow(birth: nat) {
                have escrow_rights >= [birth => ()];
                require(pre.state.region.first == birth);
                assert(!pre.state.escrowed && !pre.state.rejected);
                assert(pre.state.count <= pre.state.birth_count + pre.state.raw.dom().len());
            }
        }

        transition! {
            reject(birth: nat) {
                require(pre.state.region.first == birth);
                require(0 < pre.state.count <= pre.state.raw.dom().len());
                remove escrow_rights -= [birth => ()];
                let row = RejectedCoverage { birth, binding: pre.state.publication.unwrap().binding,
                    at: pre.state.region.last, raw: Some(pre.state.raw_units.dom()), retiring_actor: None, catalog: pre.slot_catalog.0 };
                add rejections += [birth => row];
                update state = RefState { rejected: true, coverage_updated: Some(row.at), ..pre.state };
            }
        }

        #[inductive(reject)]
        fn reject_inductive(pre: Self, post: Self, birth: nat) {}

        transition! {
            register_coverage_update() {
                require(pre.state.rejected || pre.state.zero_rejection.is_some());
                let at = pre.state.region.last;
                require(pre.state.region.first <= at);
                require(pre.state.coverage_updated.is_none() || pre.state.coverage_updated.unwrap() < at);
                let row = if pre.state.rejected {
                    RejectedCoverage { birth: pre.state.region.first, binding: pre.state.publication.unwrap().binding,
                        at, raw: Some(pre.state.raw_units.dom()), retiring_actor: None, catalog: pre.slot_catalog.0 }
                } else {
                    let (birth, binding, actor) = pre.state.zero_rejection.unwrap();
                    RejectedCoverage { birth, binding, at, raw: None, retiring_actor: Some(actor), catalog: pre.slot_catalog.0 }
                };
                add coverage_updates += [at => row];
                update state = RefState { coverage_updated: Some(at), ..pre.state };
            }
        }

        #[inductive(register_coverage_update)]
        fn register_coverage_update_inductive(pre: Self, post: Self) {}

        property! {
            observe_raw_pins() {
                assert(pre.state.raw_pins(pre.slot_catalog.0));
                assert(pre.state.raw.dom().subset_of(Set::<nat>::range(0, pre.slot_catalog.1 as nat)));
            }
        }

        property! {
            observe_raw_member(actor: nat) {
                require(pre.state.raw.dom().contains(actor));
                let unit = pre.state.raw_units[actor];
                assert(pre.state.raw_units.dom().contains(actor));
                assert(unit.raw == Some(actor));
                assert(unit.birth == pre.state.region.first) by {
                    assert(pre.refs.count(unit) == 1);
                };
            }
        }

        property! {
            coverage_not_future() {
                assert(pre.state.coverage_updated.is_some() ==> pre.state.coverage_updated.unwrap() <= pre.state.region.last);
            }
        }

        property! {
            observe_rejected_raw() {
                require(pre.state.rejected);
                assert(pre.state.raw_units.dom() == pre.state.raw.dom());
                assert(!pre.state.raw_units.dom().is_empty());
            }
        }

        property! {
            guard_raw(actor: nat) {
                require(pre.state.raw.dom().contains(actor));
                guard raw_rights >= [actor => pre.state.raw[actor]];
            }
        }

        transition! {
            take(region: RefRegion, right: RawActorRight) {
                let actor = right.key();
                require(pre.state.count != 0 && region.first == pre.state.region.first && region.last >= pre.state.region.last);
                require(right.instance_id() == pre.slot_catalog.0 && actor < pre.slot_catalog.1);
                require(pre.state.publication.is_some());
                require(right.value() == Some((pre.state.publication.unwrap().binding.key.refs.1, region.first)));
                require(!pre.state.raw.dom().contains(actor));
                let unit = RefUnit { raw: Some(actor), birth: region.first, view: pre.state.start_view };
                add refs += { unit };
                add publications (union)= [region.first => pre.state.publication.unwrap()];
                deposit raw_rights += [actor => right];
                update state = RefState { region, count: pre.state.count + 1, units: pre.state.units.insert(unit),
                    raw: pre.state.raw.insert(actor, right), raw_units: pre.state.raw_units.insert(actor, unit), ..pre.state };
            }
        }

        transition! {
            escrow(unit: RefUnit, actor: nat) {
                require(pre.state.raw.dom().contains(actor) && unit.raw == Some(actor));
                require(unit.birth == pre.state.region.first);
                remove escrow_rights -= [unit.birth => ()];
                withdraw raw_rights -= [actor => pre.state.raw[actor]];
                remove refs -= { unit };
                let released = RefUnit { raw: None, ..unit };
                add refs += { released };
                update state = RefState { raw: pre.state.raw.remove(actor), raw_units: pre.state.raw_units.remove(actor), escrowed: true,
                    units: pre.state.units.remove(unit).insert(released), ..pre.state };
            }
        }

        transition! {
            release_some(held: Multiset<RefUnit>, region: RefRegion, actor: Option<nat>) {
                require(0 < held.len() < pre.state.count && region.first == pre.state.region.first && region.last >= pre.state.region.last);
                require(carries_raw(held, actor));
                remove refs -= (held);
                require(actor.is_some() ==> pre.state.raw.dom().contains(actor.unwrap()));
                let removed = if actor.is_some() {
                    Map::empty().insert(actor.unwrap(), pre.state.raw[actor.unwrap()])
                } else {
                    Map::empty()
                };
                withdraw raw_rights -= (removed);
                update state = RefState {
                    region, count: (pre.state.count - held.len()) as nat, units: pre.state.units.sub(held),
                    raw: if actor.is_some() { pre.state.raw.remove(actor.unwrap()) } else { pre.state.raw },
                    raw_units: if actor.is_some() { pre.state.raw_units.remove(actor.unwrap()) } else { pre.state.raw_units },
                    ..pre.state
                };
            }
        }

        transition! {
            release_last(held: Multiset<RefUnit>, region: RefRegion, message: ThreadView, actor: Option<nat>) {
                require(0 < held.len() == pre.state.count && pre.state.lease.is_some());
                require(region.first > pre.state.region.first && region.first > pre.state.region.last);
                require(carries_raw(held, actor));
                remove refs -= (held);
                require(actor.is_some() ==> pre.state.raw.dom().contains(actor.unwrap()));
                let removed = if actor.is_some() {
                    Map::empty().insert(actor.unwrap(), pre.state.raw[actor.unwrap()])
                } else {
                    Map::empty()
                };
                withdraw raw_rights -= (removed);
                require(pre.state.rejected ==> actor.is_some() && actor.unwrap() < pre.slot_catalog.1);
                let zero_rejection = if pre.state.rejected {
                    Some((pre.state.region.first, pre.state.publication.unwrap().binding, actor.unwrap()))
                } else { None };
                add zero += Some((region.first, message, zero_rejection));
                withdraw stored_lease -= Some(pre.state.lease.unwrap());
                update state = RefState {
                    region, count: 0, start_view: message, lease: None, publication: None,
                    units: Multiset::empty(), taking_debt: None, attempts: pre.state.attempts,
                    birth_count: 0, raw: Map::empty(), raw_units: Map::empty(), escrowed: false, rejected: false,
                    zero_rejection, coverage_updated: None,
                };
            }
        }

        property! {
            zero_owner(receipt: (nat, ThreadView, Option<(nat, MetadataBinding, nat)>)) {
                have zero >= Some(receipt);
                assert(pre.state.count == 0);
                assert(!pre.state.rejected);
                assert(receipt == (pre.state.region.first, pre.state.start_view, pre.state.zero_rejection));
            }
        }

        transition! {
            begin_debt(attempt: debt_calls::issued) {
                require(pre.state.lease.is_some());
                require(attempt.instance_id() == pre.debt_source);
                let lease = pre.state.lease.unwrap();
                let key = attempt.key();
                require(!pre.state.attempts.dom().contains(key));
                require(attempt.value().record == lease.binding().key);
                require(attempt.value().birth == pre.state.region.first);
                withdraw stored_lease -= Some(lease);
                // Keep consumed rights for the lifetime of the record.
                deposit consumed += [key => attempt];
                let checkout = DebtCheckout { binding: lease.binding(), fields: lease.fields(), epoch: lease.epoch(), epoch_identity: lease.epoch_identity(), inline_charge: lease.inline_charge(), call: key };
                update state = RefState {
                    lease: None, taking_debt: Some(checkout),
                    attempts: pre.state.attempts.insert(key, attempt), ..pre.state
                };
            }
        }

        transition! {
            finish_debt(lease: RecordLease, taken: RefUnit, seen: ThreadView, result: DebtResult) {
                require(pre.state.taking_debt.is_some());
                let checkout = pre.state.taking_debt.unwrap();
                require(checkout.binding == lease.binding() && checkout.epoch == lease.epoch());
                require(checkout.epoch_identity == lease.epoch_identity());
                require(checkout.inline_charge == lease.inline_charge());
                require(result.record == checkout.binding.key && result.birth == pre.state.region.first);
                require(result.event.success_order == Ordering::AcqRel && result.event.failure_order.is_none() && result.event.weak.is_none());
                require(lease.fields().first_debt == checkout.fields.first_debt);
                require(result.value != NO_DEBT as u64 ==> result.event.load_timestamp == checkout.fields.first_debt);
                let debt = checkout.fields.debt;
                let replacement_debt = lease.fields().debt;
                require(debt.last == result.event.load_timestamp);
                require(debt.point.hist().contains_timestamp(debt.last));
                require(debt.point.hist().value(debt.last) == result.value);
                require(replacement_debt.point.loc() == debt.point.loc());
                require(replacement_debt.last == debt.last + 1);
                require(store_insert_history(debt.point, replacement_debt.point, NO_DEBT as u64,
                    replacement_debt.last, result.event.store_message_view));
                require(replacement_debt.point.hist().contains_timestamp(replacement_debt.last));
                require(replacement_debt.point.hist().value(replacement_debt.last) == NO_DEBT as u64);
                require(replacement_debt.point.hist().thread_view(replacement_debt.last) == result.event.store_message_view);
                remove refs -= { taken };
                let replacement = RefUnit { raw: taken.raw, birth: pre.state.region.first, view: seen };
                add refs += { replacement };
                deposit stored_lease += Some(lease);
                add exchanges (union)= [checkout.call => result];
                update state = RefState {
                    lease: Some(lease), taking_debt: None, units: pre.state.units.remove(taken).insert(replacement),
                    raw_units: if taken.raw.is_some() {
                        pre.state.raw_units.insert(taken.raw.unwrap(), replacement)
                    } else { pre.state.raw_units },
                    ..pre.state
                };
            }
        }

        property! {
            predecessor_paid(call: nat, result: DebtResult) {
                have exchanges >= [call => result];
                require(pre.state.taking_debt.is_some());
                require(result.birth == pre.state.region.first && result.value != NO_DEBT as u64);
                let fields = pre.state.taking_debt.unwrap().fields;
                assert(fields.debt.last > fields.first_debt);
            }
        }

        property! {
            used_debt(call: nat, saved: debt_calls::issued) {
                require(pre.state.attempts.dom().contains(call));
                require(pre.state.attempts[call] == saved);
                assert(saved.instance_id() == pre.debt_source && saved.key() == call);
                guard consumed >= [call => saved];
            }
        }

        #[inductive(begin_debt)]
        fn begin_debt_inductive(pre: Self, post: Self, attempt: debt_calls::issued) {}

        #[inductive(finish_debt)]
        fn finish_debt_inductive(pre: Self, post: Self, lease: RecordLease, taken: RefUnit, seen: ThreadView, result: DebtResult) {
            let replacement = RefUnit { raw: taken.raw, birth: pre.state.region.first, view: seen };
            assert(post.state.raw_units.dom() =~= pre.state.raw_units.dom());
            if taken.raw.is_some() {
                let actor = taken.raw.unwrap();
                assert(pre.state.raw_units[actor] == taken);
                assert(post.state.units.count(replacement) == 1);
            }
            assert forall|actor: nat| #[trigger] post.state.raw.dom().contains(actor) implies {
                let unit = post.state.raw_units[actor];
                unit.raw == Some(actor) && post.state.units.count(unit) == 1
            } by {
                if taken.raw != Some(actor) {
                    let unit = pre.state.raw_units[actor];
                    assert(unit.raw == Some(actor));
                    assert(unit != taken && unit != replacement);
                }
            }
        }

        property! {
            current_publication(at: nat, publication: RecordPublication) {
                have publications >= [at => publication];
                require(pre.state.count > 0 && at == pre.state.region.first);
                assert(pre.state.publication == Some(publication));
                assert(pre.state.lease.is_some() ==> pre.state.lease.unwrap().binding() == publication.binding);
                assert(pre.state.start_view == publication.view);
                assert(pre.state.birth_count == publication.initial_references());
            }
        }

        property! {
            guard_record(lease: RecordLease) {
                require(pre.state.lease == Some(lease));
                guard stored_lease >= Some(lease);
            }
        }

        property! {
            live_refs(held: Multiset<RefUnit>, generation: nat) {
                have refs >= (held);
                require(held.len() > 0 && held.choose().birth == generation);
                assert(held.subset_of(pre.state.units));
                assert(pre.state.region.first == generation && held.len() <= pre.state.count) by {
                    independent_bundle(pre.refs, held, pre.state.region.first);
                    assert(held.count(held.choose()) > 0);
                };
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, first: nat, view: ThreadView, debt_source: InstanceId, slot_catalog: (InstanceId, u32), record: InstanceId) {}

        #[inductive(publish)]
        fn publish_inductive(
            pre: Self, post: Self, previous: (nat, ThreadView, Option<(nat, MetadataBinding, nat)>), at: nat, count: nat, message: ThreadView, lease: RecordLease,
        ) {
            units_weight(RefUnit { raw: None, birth: at, view: message }, count);
            assert(pre.refs.len() == 0);
            assert(!pre.publications.dom().contains(at));
            assert(!pre.root_candidates.dom().contains(at));
            lemma_multiset_empty_len(pre.refs);
            assert(post.refs =~= units(RefUnit { raw: None, birth: at, view: message }, count));
            assert(post.raw_rights =~= post.state.raw);
            assert forall|unit: RefUnit| #[trigger] post.state.units.count(unit) > 0 implies unit.raw.is_none() by {}
        }

        #[inductive(sample)]
        fn sample_inductive(pre: Self, post: Self, region: RefRegion) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, region: RefRegion, right: RawActorRight) {}

        #[inductive(escrow)]
        fn escrow_inductive(pre: Self, post: Self, unit: RefUnit, actor: nat) {}

        #[inductive(release_some)]
        fn release_some_inductive(pre: Self, post: Self, held: Multiset<RefUnit>, region: RefRegion, actor: Option<nat>) {
            if pre.state.rejected && actor.is_some() {
                let id = actor.unwrap();
                assert(post.state.raw.dom() == pre.state.raw.dom().remove(id));
                assert(post.state.raw.dom().insert(id) =~= pre.state.raw.dom());
            }
            assert(post.state.raw_units.dom() =~= post.state.raw.dom());
            assert(post.raw_rights =~= post.state.raw);
            assert forall|other: nat| #[trigger] post.state.raw.dom().contains(other) implies {
                let unit = post.state.raw_units[other];
                unit.raw == Some(other) && post.state.units.count(unit) == 1
            } by {
                let unit = pre.state.raw_units[other];
                assert(actor != Some(other));
                assert(unit.raw == Some(other));
                assert(held.count(unit) == 0);
            }
            if actor.is_some() {
                let id = actor.unwrap();
                let raw = raw_unit(held, id);
                assert(pre.state.raw_units[id] == raw);
                assert(post.state.units.count(raw) == 0);
            }
        }

        #[inductive(release_last)]
        fn release_last_inductive(pre: Self, post: Self, held: Multiset<RefUnit>, region: RefRegion, message: ThreadView, actor: Option<nat>) {
            assert(post.refs.len() == 0);
            lemma_multiset_empty_len(post.refs);
            assert(held.add(post.refs) =~= pre.refs);
            assert(held =~= pre.refs);
            assert forall|id: nat| #[trigger] pre.state.raw.dom().contains(id) implies actor == Some(id) by {
                let unit = pre.state.raw_units[id];
                assert(held.count(unit) > 0);
                assert(unit == raw_unit(held, actor.unwrap()));
            }
            assert(post.raw_rights =~= Map::empty());
        }
    }
}

verus! {

pub tracked struct ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) tracked receipt: ref_model::zero,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) tracked retirement_returned: Option<RejectedRetirement>,
    pub(in crate::pool::banked_lifo) tracked retiring: Option<RejectedRow>,
}

impl ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) open spec fn rejected_birth(self) -> Option<(InstanceId, nat)> {
        if self.receipt.value().2.is_some() {
            Some((self.receipt.instance_id(), self.receipt.value().2.unwrap().0))
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn idle_final_right(self, right: RawActorRight) -> bool {
        &&& self.retiring.is_some() && self.retiring.unwrap().value().owns_actor_right(right)
        &&& right.value().is_none()
    }

    pub(in crate::pool::banked_lifo) closed spec fn bitmap_ready(self) -> bool {
        &&& self.retiring.is_none()
        &&& match self.receipt.value().2 {
            None => self.retirement_returned.is_none(),
            Some((birth, binding, actor)) => {
                &&& self.retirement_returned.is_some()
                &&& self.retirement_returned.unwrap().key() == (self.receipt.instance_id(), birth)
                &&& self.retirement_returned.unwrap().value() == (binding.occupation, actor)
            },
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn can_return(
        self, occupation: OccupationId, registry: Option<InstanceId>,
    ) -> bool {
        &&& self.retirement_returned.is_none()
        &&& if self.receipt.value().2.is_none() {
            self.retiring.is_none()
        } else {
            let (birth, binding, actor) = self.receipt.value().2.unwrap();
            &&& binding.occupation == occupation
            &&& self.retiring.is_some()
            &&& registry == Some(self.retiring.unwrap().instance_id())
            &&& self.retiring.unwrap().key() == (self.receipt.instance_id(), birth)
            &&& self.retiring.unwrap().value().binding == binding
            &&& self.retiring.unwrap().value().raw.is_none()
            &&& self.retiring.unwrap().value().retiring_actor == Some(actor)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn from_count(
        tracked receipt: ref_model::zero, point: AtomicPointsTo<u64>, tracked retiring: Option<RejectedRow>,
    ) -> (tracked zero: Self)
        ensures
            zero.receipt == receipt && zero.point == point && zero.retiring == retiring,
            zero.retirement_returned.is_none(),
            zero.bitmap_ready() == (receipt.value().2.is_none() && retiring.is_none()),
    {
        Self { receipt, point, retiring, retirement_returned: None }
    }

    pub(in crate::pool::banked_lifo) proof fn empty_retirement_ready(&self)
        requires self.retiring.is_none(), self.retirement_returned.is_none(), self.receipt.value().2.is_none(),
        ensures self.bitmap_ready(),
    {}

    pub(in crate::pool::banked_lifo) proof fn complete_bitmap_return(
        tracked &mut self, occupation: OccupationId, tracked sample: &bitmap_inventory::samples,
        tracked backing: &mut BackingState,
    ) -> (tracked pin: Option<RawActorRight>)
        requires
            old(self).can_return(occupation, Some(old(backing).0.id())),
            BackingPred::well_formed(*old(backing), old(backing).0.id()),
            sample.instance_id() == occupation.inventory, sample.value().valid(),
            sample.value().changed_birth == Some(occupation.birth),
            sample.value().change.is_some() && sample.value().change.unwrap().available,
            sample.value().change.unwrap().index() == occupation.index,
        ensures
            final(self).bitmap_ready(), final(self).point == old(self).point,
            final(self).receipt == old(self).receipt,
            final(self).retirement_returned.is_some() == old(self).retiring.is_some(),
            final(self).retirement_returned.is_some() == old(self).receipt.value().2.is_some(),
            pin.is_some() == old(self).rejected_birth().is_some(),
            pin.is_some() ==> old(self).idle_final_right(pin.unwrap()),
            final(backing).1.1.1.value() == if pin.is_some() {
                old(backing).1.1.1.value().remove(pin.unwrap().key())
            } else { old(backing).1.1.1.value() },
            final(self).retirement_returned.is_some() ==> {
                let returned = final(self).retirement_returned.unwrap();
                &&& returned.instance_id() == old(backing).0.id()
                &&& returned.key() == old(self).rejected_birth().unwrap()
                &&& returned.value() == (occupation, old(self).retiring.unwrap().value().retiring_actor.unwrap())
            },
            BackingPred::well_formed(*final(backing), old(backing).0.id()),
            final(backing).0 == old(backing).0,
    {
        if self.retiring.is_some() {
            BackingPred::project_rejected_census(*backing);
            let census = BackingPred::rejected_census(*backing);
            let tracked row = self.retiring.tracked_take();
            backing.0.current_rejected(row.key(), row.value(), &backing.1.0, &row);
            let tracked live = backing.0.borrow_retiring_raw(row.key(), &backing.1.0);
            assert(row.value().holds_final_right(*live));
            let tracked inventory_return = sample.clone();
            let tracked (Tracked(pin), Tracked(returned)) = backing.0.release_rejected(row.key(), row.value(), inventory_return,
                &mut backing.1.0, row, inventory_return);
            let origin = row.key();
            let actor = pin.key();
            backing.1.1.0.observed_raw_lane(actor, Some(origin), &pin, &backing.1.1.1);
            assert(census.1.get(actor) == Some(origin));
            let tracked idle = backing.1.1.0.finish_raw_pin(actor, origin.0, origin.1, pin, &mut backing.1.1.1);
            let next = BackingPred::rejected_census(*backing);
            assert(next.0.remove(row.key()) =~= census.0.remove(row.key()));
            assert(next.1.remove(idle.key()) =~= census.1.remove(idle.key()));
            super::rejected_records::update_rejected_lanes(census, next, row.key(), Some(idle.key()));
            BackingPred::seal_rejected_census(*backing);
            self.retirement_returned = Some(returned);
            Some(idle)
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn ready(self, cell: &ReferenceCount, view: ThreadView) -> bool {
        self.ready_at((cell.loc(), cell.id()), view)
    }

    pub(in crate::pool::banked_lifo) open spec fn ready_at(self, identity: (CellId, InstanceId), view: ThreadView) -> bool {
        &&& self.receipt.instance_id() == identity.1
        &&& self.point.loc() == identity.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.receipt.value().0
        &&& view.contains(self.receipt.value().1)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, identity: (CellId, InstanceId), before: ThreadView, after: ThreadView)
        requires self.ready_at(identity, before), after.contains(before),
        ensures self.ready_at(identity, after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }
}

pub(in crate::pool::banked_lifo) type RootPublication = ref_model::root_candidates;
pub(in crate::pool::banked_lifo) type DebtDraft = ref_model::debt_drafts;
pub(in crate::pool::banked_lifo) type EscrowRight = ref_model::escrow_rights;
pub type RejectedBirth = ref_model::rejections;
pub type CoverageUpdate = ref_model::coverage_updates;

pub ghost struct RejectedCoverage {
    pub catalog: InstanceId,
    pub birth: nat,
    pub binding: MetadataBinding,
    pub at: nat,
    pub raw: Option<Set<nat>>,
    pub retiring_actor: Option<nat>,
}

/// A raw actor's reference remaining at the rejected candidate's decrement.
pub(in crate::pool::banked_lifo) ghost struct RawRetainer {
    actor: nat,
    permit: RawActorRight,
    decrement: RecordDecrement,
    region: RefRegion,
    count: nat,
    raw_units: Map<nat, RefUnit>,
}

impl RawRetainer {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> nat { self.actor }

    pub(in crate::pool::banked_lifo) closed spec fn region(self) -> RefRegion { self.region }

    pub(in crate::pool::banked_lifo) closed spec fn count(self) -> nat { self.count }

    pub(in crate::pool::banked_lifo) closed spec fn raw_units(self) -> Map<nat, RefUnit> { self.raw_units }

    /// Membership at the observed decrement, which later decrements can change.
    pub(in crate::pool::banked_lifo) open spec fn present_after(
        self, decrement: RecordDecrement, catalog: (InstanceId, u32), amount: u64,
    ) -> bool {
        let region = self.region();
        let units = self.raw_units();
        let actor = self.actor();
        &&& actor < catalog.1
        &&& region.first == decrement.subject.0.1
        &&& region.last == decrement.event.load_timestamp + 1
        &&& 0 < self.count() == decrement.before - amount
        &&& decrement.after.hist().is_max_timestamp(region.last)
        &&& decrement.after.hist().value(region.last) == self.count()
        &&& units.dom().contains(actor)
        &&& units[actor].raw == Some(actor) && units[actor].birth == region.first
    }

    pub(in crate::pool::banked_lifo) closed spec fn witnessed(
        self, decrement: RecordDecrement, catalog: (InstanceId, u32), amount: u64,
    ) -> bool {
        let origin = decrement.subject.1;
        &&& self.decrement == decrement
        &&& amount == origin.initial_references() < decrement.before
        &&& self.present_after(decrement, catalog, amount)
        &&& self.permit.instance_id() == catalog.0
        &&& self.permit.key() == self.actor
        &&& self.permit.value() == Some(decrement.subject.0)
    }

    pub(in crate::pool::banked_lifo) proof fn project(
        &self, decrement: RecordDecrement, catalog: (InstanceId, u32), amount: u64,
    )
        requires self.witnessed(decrement, catalog, amount),
        ensures self.present_after(decrement, catalog, amount),
    {}

    pub(in crate::pool::banked_lifo) proof fn capture(
        tracked model: &ref_model::Instance, tracked state: &ref_model::state, actor: nat,
        decrement: RecordDecrement, amount: u64,
    ) -> (receipt: Self)
        requires
            state.instance_id() == model.id(),
            decrement.subject.0.0 == model.id(),
            decrement.subject.1.binding.key.writer == model.record(),
            decrement.subject.1.binding.key.refs.1 == model.id(),
            state.value().region.first == decrement.subject.0.1,
            state.value().region.last == decrement.event.load_timestamp + 1,
            state.value().publication == Some(decrement.subject.1),
            decrement.subject.1.initial_references() == amount < decrement.before,
            state.value().count == decrement.before - amount,
            state.value().rejected,
            decrement.after.hist().is_max_timestamp(state.value().region.last),
            decrement.after.hist().value(state.value().region.last) == state.value().count,
            state.value().raw.dom().contains(actor),
        ensures
            receipt.witnessed(decrement, model.slot_catalog(), amount),
            receipt.region() == state.value().region && receipt.count() == state.value().count,
            receipt.raw_units() == state.value().raw_units && receipt.actor() == actor,
    {
        model.observe_raw_pins(state);
        model.observe_raw_member(actor, state);
        let observed = state.value();
        Self {
            actor, permit: observed.raw[actor], decrement,
            region: observed.region, count: observed.count, raw_units: observed.raw_units,
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn root_publication(
    candidate: RootPublication, units: ReferenceUnits,
) -> bool {
    &&& candidate.instance_id() == units.publication.instance_id()
    &&& candidate.key() == units.birth
    &&& candidate.value() == units.publication.value()
}

pub tracked struct ReferenceUnits {
    pub(in crate::pool::banked_lifo) tracked token: ref_model::refs_multiset,
    pub(in crate::pool::banked_lifo) tracked publication: ref_model::publications,
    pub(in crate::pool::banked_lifo) tracked registry: IdStart::ready,
    pub(in crate::pool::banked_lifo) tracked epoch_directory: Option<IdStart::ready>,
    pub(in crate::pool::banked_lifo) ghost birth: nat,
    pub(in crate::pool::banked_lifo) ghost publication_view: ThreadView,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) open spec fn ordinary(self) -> bool {
        carries_raw(self.token.multiset(), None)
    }

    pub(in crate::pool::banked_lifo) open spec fn epoch_registered(self, allocator: InstanceId) -> bool {
        let epoch = self.publication.value().epoch;
        &&& self.epoch_directory.is_some() == epoch.birth.is_some()
        &&& self.epoch_directory.is_some() ==> {
            let ready = self.epoch_directory.unwrap();
            &&& ready.instance_id() == allocator && epoch.key.registry == allocator
            &&& epoch.index() < ready.value().0
            &&& ready.value().2.get(epoch.index() as nat) == Some(epoch.key)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn raw_actor(self) -> Option<nat> {
        self.token.multiset().choose().raw
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired(self, cell: &ReferenceCount, view: ThreadView, count: u64) -> bool {
        &&& self.acquired_for(cell.key(), view, count)
        &&& cell.key().refs == (cell.loc(), cell.id())
        &&& self.publication.value().backed_by(cell.backing_id())
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired_for(self, key: MetadataKey, view: ThreadView, count: u64) -> bool {
        &&& self.token.instance_id() == key.refs.1
        &&& self.publication.instance_id() == key.refs.1
        &&& self.publication.key() == self.birth
        &&& self.publication.value().view == self.publication_view
        &&& self.publication.value().binding.key == key
        &&& self.publication.value().binding.registered_by(self.registry)
        &&& self.epoch_registered(self.publication.value().epoch.key.registry)
        &&& {
            let published = self.publication.value();
            published.fields.epoch.point.hist().value(published.fields.epoch.last) == published.epoch.index() as u64
        }
        &&& view_covers(self.token.multiset(), self.birth, view)
        &&& self.token.multiset().len() == count
        &&& count > 0
        &&& self.point.loc() == key.refs.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.birth
        &&& self.point.hist().contains_timestamp(self.birth)
        &&& self.point.hist().thread_view(self.birth) == self.publication_view
        &&& view.contains(self.publication_view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, cell: &ReferenceCount, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired(cell, before, count), after.contains(before),
        ensures self.acquired(cell, after, count),
    {
        self.forward_for(cell.key(), before, after, count);
    }

    pub(in crate::pool::banked_lifo) proof fn forward_for(
        &self, key: MetadataKey, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired_for(key, before, count), after.contains(before),
        ensures self.acquired_for(key, after, count),
    {
        self.point.get_timestamp_monotonic(after, before);
        assert forall|unit: RefUnit| #[trigger] self.token.multiset().count(unit) > 0 implies
            unit.birth == self.birth && after.contains(unit.view) by {}
    }
}

proof fn move_units(
    tracked source: &mut ref_model::refs_multiset,
    tracked target: &mut ref_model::refs_multiset,
    count: nat,
)
    requires
        old(source).instance_id() == old(target).instance_id(),
        old(source).multiset().len() >= count,
    ensures
        final(source).instance_id() == old(source).instance_id(),
        final(target).instance_id() == old(target).instance_id(),
        final(source).multiset().len() + count == old(source).multiset().len(),
        final(target).multiset().len() == old(target).multiset().len() + count,
        final(source).multiset().add(final(target).multiset()) == old(source).multiset().add(old(target).multiset()),
    decreases count,
{
    if count > 0 {
        let unit = source.multiset().choose();
        let tracked one = source.remove(unit);
        target.insert(one);
        move_units(source, target, (count - 1) as nat);
        assert(final(source).multiset().add(final(target).multiset()) =~= old(source).multiset().add(old(target).multiset()));
    }
}

proof fn keep_coverage(
    left: Multiset<RefUnit>, right: Multiset<RefUnit>, have: Multiset<RefUnit>, birth: nat, view: ThreadView,
)
    requires
        have.subset_of(left.add(right)),
        view_covers(left, birth, view), view_covers(right, birth, view),
    ensures view_covers(have, birth, view),
{
    assert forall|unit: RefUnit| #[trigger] have.count(unit) > 0 implies
        unit.birth == birth && view.contains(unit.view) by {
        assert(left.add(right).count(unit) > 0);
        assert(left.count(unit) > 0 || right.count(unit) > 0);
    }
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) proof fn split(
        tracked &mut self, cell: &ReferenceCount, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired(cell, view, total), 0 < moved < total,
        ensures final(self).acquired(cell, view, (total - moved) as u64),
            part.acquired(cell, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
            old(self).ordinary() ==> final(self).ordinary() && part.ordinary(),
    {
        self.split_for(cell.key(), view, total, moved)
    }

    pub(in crate::pool::banked_lifo) proof fn split_for(
        tracked &mut self, key: MetadataKey, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired_for(key, view, total), 0 < moved < total,
        ensures final(self).acquired_for(key, view, (total - moved) as u64),
            part.acquired_for(key, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
            old(self).ordinary() ==> final(self).ordinary() && part.ordinary(),
    {
        let birth = self.birth;
        let old_units = self.token.multiset();
        let tracked mut token = ref_model::refs_multiset::empty(key.refs.1);
        move_units(&mut self.token, &mut token, moved as nat);
        assert(self.token.multiset().add(token.multiset()) =~= old_units);
        keep_coverage(old_units, Multiset::empty(), token.multiset(), birth, view);
        keep_coverage(old_units, Multiset::empty(), self.token.multiset(), birth, view);
        let tracked epoch_directory = if self.epoch_directory.is_some() {
            Some(self.epoch_directory.tracked_borrow().clone())
        } else { None };
        Self { token, publication: self.publication.clone(), registry: self.registry.clone(), epoch_directory, birth, publication_view: self.publication_view, point: self.point }
    }

    pub(in crate::pool::banked_lifo) proof fn join(
        tracked &mut self, tracked other: Self, cell: &ReferenceCount, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired(cell, view, left), other.acquired(cell, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired(cell, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
            final(self).token.multiset() == old(self).token.multiset().add(other.token.multiset()),
            old(self).ordinary() && other.ordinary() ==> final(self).ordinary(),
    {
        self.join_for(other, cell.key(), view, left, right);
    }

    pub(in crate::pool::banked_lifo) proof fn join_for(
        tracked &mut self, tracked other: Self, key: MetadataKey, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired_for(key, view, left), other.acquired_for(key, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired_for(key, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
            final(self).token.multiset() == old(self).token.multiset().add(other.token.multiset()),
            old(self).ordinary() && other.ordinary() ==> final(self).ordinary(),
    {
        let birth = self.birth;
        let earlier = self.token.multiset();
        let incoming = other.token.multiset();
        let tracked mut source = other.token;
        move_units(&mut source, &mut self.token, right as nat);
        assert(source.multiset().len() == 0);
        lemma_multiset_empty_len(source.multiset());
        assert(source.multiset() == Multiset::empty());
        assert(self.token.multiset() =~= incoming.add(earlier));
        assert(incoming.add(earlier) =~= earlier.add(incoming));
        keep_coverage(earlier, incoming, self.token.multiset(), birth, view);
    }
}

} // verus!
