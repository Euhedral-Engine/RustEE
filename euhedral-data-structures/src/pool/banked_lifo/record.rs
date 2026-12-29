// verus: proven
//! Atomic fields and reference publication of one reusable head snapshot.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

use super::END;
#[cfg(verus_keep_ghost)]
use super::epoch::EpochRetirement;
#[cfg(verus_keep_ghost)]
use super::free_ids::registered_keys;
use super::free_ids::{FreeIds, StorageError};
#[cfg(verus_keep_ghost)]
use super::references::PredecessorPayment;
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::trusted::MetadataKey;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{BackingInvariant, BackingPred, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::{
    DebtCheck, DebtCommitted, DebtCustody, DebtInvariant, DebtResult,
};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::{MetadataVacancy, record_inventory_namespace};
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::{
    EpochRead, FieldStamp, FieldWriter, FieldWrites, VacantRecord, newest_store,
};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{DebtAcknowledgment, DebtDraft, RootPublication};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{
    RecordLease, RefUnit, ReferenceUnits, ZeroReferenceCount, debt_covered, record_epoch_charge,
    refresh_debt_reference, view_covers,
};
#[cfg(verus_keep_ghost)]
use super::trusted::rejected_records::RejectedRetirement;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::RootBudget;
use super::trusted::{DebtCalls, FieldState};
#[cfg(verus_keep_ghost)]
use super::trusted::{IdStart, RawActorRight, SlotActor};
#[cfg(verus_keep_ghost)]
use super::trusted::{RefModel, UniqueKeyValueToken};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub const NO_DEBT: usize = usize::MAX;

type Key = (CellId, CellId, CellId, CellId, Loc);
type Fields = (AtomicPointsTo<u64>, (AtomicPointsTo<u32>, (AtomicPointsTo<u32>, AtomicPointsTo<u64>)));
type Contents = (Fields, GhostVarAuth<FieldState>);
type Inv = ObjectiveInvariant<Key, Contents, MetadataPred>;

type Issuer = ObjectiveInvariant<InstanceId, DebtCalls::next, IssuePred>;

struct IssuePred;

impl InvariantPredicate<InstanceId, DebtCalls::next> for IssuePred {
    closed spec fn inv(key: InstanceId, next: DebtCalls::next) -> bool {
        next.instance_id() == key
    }
}

pub(super) struct Record {
    pub(super) refs: ReferenceCount,
    debt: PAtomicWeakU64,
    slot: PAtomicWeakU32,
    birth: PAtomicWeakU32,
    epoch: PAtomicWeakU64,
    #[allow(dead_code, reason = "only proofs use the field permissions")]
    metadata: Tracked<Inv>,
    #[allow(dead_code, reason = "only proofs issue debt exchange rights")]
    debt_calls: Tracked<DebtCalls::Instance>,
    #[allow(dead_code, reason = "only proofs open the debt issuer")]
    debt_issuer: Tracked<Issuer>,
}

struct MetadataPred;

impl InvariantPredicate<Key, Contents> for MetadataPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let (fields, state) = contents;
        let writes = state@;
        &&& fields.0.loc() == key.0
        &&& fields.1.0.loc() == key.1
        &&& fields.1.1.0.loc() == key.2
        &&& fields.1.1.1.loc() == key.3
        &&& state.id() == key.4
        &&& writes.debt.point == fields.0
        &&& writes.slot.point == fields.1.0
        &&& writes.birth.point == fields.1.1.0
        &&& writes.epoch.point == fields.1.1.1
        &&& writes.debt_suffix()
        &&& writes.slot.point.hist().is_max_timestamp(writes.slot.last)
        &&& writes.birth.point.hist().is_max_timestamp(writes.birth.last)
        &&& writes.epoch.point.hist().is_max_timestamp(writes.epoch.last)
    }
}

impl Record {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.metadata@.constant();
        &&& self.refs.wf()
        &&& self.namespace() != self.refs.namespace()
        &&& self.debt_namespace() != self.namespace() && self.debt_namespace() != self.refs.namespace()
        &&& self.debt_issuer@.constant() == self.debt_calls@.id()
        &&& self.debt_calls@.id() == self.refs.debt_source()
        &&& key.0 == self.debt.loc() && key.1 == self.slot.loc()
        &&& key.2 == self.birth.loc() && key.3 == self.epoch.loc()
        &&& key.4 == self.refs.key().writer
    }

    pub(super) closed spec fn writer_id(&self) -> Loc { self.metadata@.constant().4 }

    pub(super) closed spec fn namespace(&self) -> int { self.metadata@.namespace() }

    pub(super) closed spec fn debt_namespace(&self) -> int { self.debt_issuer@.namespace() }

    pub(super) closed spec fn debt_source(&self) -> InstanceId { self.debt_calls@.id() }

    pub(super) closed spec fn ref_count(&self) -> &ReferenceCount { &self.refs }

    pub(super) proof fn borrow_count(tracked &self) -> (tracked count: &ReferenceCount)
        ensures count == self.ref_count(),
    {
        &self.refs
    }

    pub(super) proof fn expose_count(&self)
        requires self.wf(),
        ensures self.ref_count().wf(),
    {
    }


    pub(super) open spec fn key(&self) -> MetadataKey {
        self.ref_count().key()
    }

    pub(super) closed spec fn debt_loc(&self) -> CellId { self.debt.loc() }
    pub(super) closed spec fn slot_loc(&self) -> CellId { self.slot.loc() }
    pub(super) closed spec fn birth_loc(&self) -> CellId { self.birth.loc() }
    pub(super) closed spec fn epoch_loc(&self) -> CellId { self.epoch.loc() }
}

pub(super) closed spec fn directory(
    records: Seq<Record>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int, debt_ns: int,
    budget: (InstanceId, int), backing: InstanceId, catalog: (InstanceId, u32), epoch_ids: InstanceId,
) -> bool {
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < records.len()
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) ==> {
        let record = records[id as int];
        &&& record.wf()
        &&& record.namespace() == ns
        &&& record.refs.namespace() == refs_ns
        &&& record.debt_namespace() == debt_ns
        &&& keys[id] == record.key()
        &&& record.key().budget == budget
        &&& record.ref_count().backing_id() == backing
        &&& record.ref_count().slot_catalog() == catalog
        &&& record.ref_count().epoch_ids() == epoch_ids
    }
}

pub(super) proof fn directory_entry(
    records: Seq<Record>, keys: Map<nat, MetadataKey>, ns: (int, int, int),
    budget: (InstanceId, int), backing: InstanceId, catalog: (InstanceId, u32), epoch_ids: InstanceId, id: usize,
)
    requires directory(records, keys, ns.0, ns.1, ns.2, budget, backing, catalog, epoch_ids), id < records.len(),
    ensures
        keys.dom().contains(id as nat), keys[id as nat] == records[id as int].key(),
        records[id as int].wf(), records[id as int].key().budget == budget,
        records[id as int].namespace() == ns.0, records[id as int].ref_count().namespace() == ns.1,
        records[id as int].debt_namespace() == ns.2,
        records[id as int].ref_count().backing_id() == backing,
        records[id as int].ref_count().slot_catalog() == catalog, records[id as int].ref_count().epoch_ids() == epoch_ids,
{
    assert(keys.dom().contains(id as nat));
    let record = records[id as int];
    assert(keys[id as nat] == record.key());
}

} // verus!

#[verus_verify]
impl Record {
    #[inline]
    #[verus_spec(count =>
        ensures count == self.ref_count(), self.wf() ==> count.wf(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn count(&self) -> &ReferenceCount {
        &self.refs
    }

    #[inline]
    #[verus_spec(record =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>,
            Ghost(registry): Ghost<InstanceId>, Ghost(index): Ghost<usize>, Ghost(limit): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Ghost(catalog): Ghost<(InstanceId, u32)>, Ghost(epoch_ids): Ghost<InstanceId>,
            Tracked(charge): Tracked<epoch_charges::slots>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(VacantRecord, ViewSeen)>
        requires
            ns != refs_ns && debt_ns != ns && debt_ns != refs_ns, charge.element() == index && index < limit,
        ensures
            record.wf(), record.namespace() == ns, record.refs.namespace() == refs_ns, record.debt_namespace() == debt_ns,
            record.key().registry == registry, record.key().index == index,
            record.key().budget == (charge.instance_id(), limit), record.ref_count().backing_id() == backing,
            record.ref_count().slot_catalog() == catalog, record.ref_count().epoch_ids() == epoch_ids,
            created@.0.ready_at(record.key(), created@.1@),
            created@.1@.contains(initial@),

    )]
    fn new() -> Self {
        proof_decl! {
            let tracked ready;
            let tracked created;
            let tracked (mut authority, mut writer) = GhostVarAuth::<FieldState>::new(arbitrary());
            let tracked (Tracked(calls), Tracked(next), _) = DebtCalls::Instance::new();
            let tracked issuer = Issuer::new(calls.id(), next, debt_ns);
        }
        let refs = {
            proof_with! { Ghost(refs_ns), Ghost(writer.id()), Ghost(calls.id()), Ghost(registry), Ghost(index), Ghost((charge.instance_id(), limit)), Ghost(backing), Ghost(catalog), Ghost(epoch_ids), Tracked(initial) => Tracked(ready) }
            ReferenceCount::new()
        };
        let record = verus_exec_expr! {{
            let tracked (zero, view) = ready;
            let ghost opened = view@;
            let (debt, Tracked(debt_points), Tracked(view), Ghost(debt_at)) = PAtomicWeakU64::new_incl(NO_DEBT as u64, Tracked(view));
            let (slot, Tracked(slot_points), Tracked(view), Ghost(slot_at)) = PAtomicWeakU32::new_incl(END, Tracked(view));
            let (birth, Tracked(birth_points), Tracked(view), Ghost(birth_at)) = PAtomicWeakU32::new_incl(0, Tracked(view));
            let (epoch, Tracked(epoch_points), Tracked(view), Ghost(epoch_at)) = PAtomicWeakU64::new_incl(0, Tracked(view));
            let ghost writes = FieldState {
                debt: FieldStamp { point: debt_points, last: debt_at },
                first_debt: debt_at,
                slot: FieldStamp { point: slot_points, last: slot_at },
                birth: FieldStamp { point: birth_points, last: birth_at },
                epoch: FieldStamp { point: epoch_points, last: epoch_at },
            };
            proof { authority.update(&mut writer, writes); }
            let tracked metadata = Inv::new(
                (debt.loc(), slot.loc(), birth.loc(), epoch.loc(), authority.id()),
                ((debt_points, (slot_points, (birth_points, epoch_points))), authority),
                ns,
            );
            proof {
                zero.forward((refs.loc(), refs.id()), opened, view@);
                created = (VacantRecord { zero, writer, charge: Some(charge) }, view);
            }
            Self {
                refs, debt, slot, birth, epoch, metadata: Tracked(metadata),
                debt_calls: Tracked(calls), debt_issuer: Tracked(issuer),
            }
        }};
        proof_with! { |= Tracked(created) }
        record
    }

    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>,
            Ghost(limit): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Ghost(catalog): Ghost<(InstanceId, u32)>, Ghost(epoch_ids): Ghost<InstanceId>, Tracked(charges): Tracked<&mut epoch_charges::slots_set>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires
            ns != refs_ns && debt_ns != ns && debt_ns != refs_ns,
            count <= limit, old(charges).set() == Set::<int>::range(0, limit),
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (records, ids) = result.unwrap();
                &&& records@.len() == count
                &&& ids.wf() && ids.capacity() == count && ids.namespace() == bitmap_ns
                &&& ids.anchor_budget().is_none()
                &&& ids.proposal_registry().is_some()
                &&& (ids.proposal_registry().unwrap().0, ids.proposal_registry().unwrap().1) == (catalog.0, backing)
                &&& ids.inventory_namespace() == record_inventory_namespace((ns, refs_ns, debt_ns, bitmap_ns))
                &&& directory(records@, ids.keys(), ns, refs_ns, debt_ns, (old(charges).instance_id(), limit), backing, catalog, epoch_ids)
                &&& final(charges).instance_id() == old(charges).instance_id()
                &&& final(charges).set() == Set::<int>::range(count as int, limit)
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
            },
    )]
    pub(super) fn allocate(count: usize) -> Result<(Vec<Self>, FreeIds), StorageError> {
        let mut records = Vec::new();
        if records.try_reserve_exact(count).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked (Tracked(startup), Tracked(start), _) = IdStart::Instance::new();
            let tracked permit = start.tracked_unwrap();
            let tracked mut view = initial;
            let tracked mut zeroes = Map::tracked_empty();
            let ghost mut keys = Map::empty();
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= count <= limit, records@.len() == index,
                directory(records@, keys, ns, refs_ns, debt_ns, (old(charges).instance_id(), limit), backing, catalog, epoch_ids),
                charges.instance_id() == old(charges).instance_id(),
                charges.set() == Set::<int>::range(index as int, limit),
                ns != refs_ns && debt_ns != ns && debt_ns != refs_ns,
                super::free_ids::pending_zeroes(keys, zeroes, 0, count, view@),
                view@.contains(initial@),
                registered_keys(keys, startup.id(), count), permit.instance_id() == startup.id(),
            decreases count - index,
        ))]
        while index < count {
            proof_decl! {
                let ghost old_records = records@;
                let tracked created;
                range_set_properties(index as int, limit);
                let tracked charge = charges.remove(index as int);
                range_set_properties(index as int + 1, limit);
                assert(charges.set() =~= Set::<int>::range(index as int + 1, limit));
            }
            let record = {
                proof_with! { Ghost(ns), Ghost(refs_ns), Ghost(debt_ns), Ghost(startup.id()), Ghost(index),
                Ghost(limit), Ghost(backing), Ghost(catalog), Ghost(epoch_ids), Tracked(charge), Tracked(view) => Tracked(created) }
                Self::new()
            };
            proof_decl! { let ghost key = record.key(); }
            records.push(record);
            proof! {
            let ghost previous_keys = keys;
            let ghost previous_zeroes = zeroes;
            let ghost previous_view = view@;
            let tracked (zero, updated) = created;
            keys = keys.insert(index as nat, key);
            zeroes.tracked_insert(index as nat, MetadataVacancy::for_record(zero));
            view = updated;
            assert forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < records@.len() by {
                if id != index { assert(previous_keys.dom().contains(id) == (id < old_records.len())); }
            }
            assert forall|id: nat| #[trigger] keys.dom().contains(id) implies {
                let record = records@[id as int];
                &&& record.wf()
                &&& record.namespace() == ns
                &&& record.refs.namespace() == refs_ns
                &&& record.debt_namespace() == debt_ns
                &&& keys[id] == record.key()
                &&& record.key().budget == (old(charges).instance_id(), limit)
                &&& record.ref_count().backing_id() == backing
                &&& record.ref_count().slot_catalog() == catalog
                &&& record.ref_count().epoch_ids() == epoch_ids
            } by {
                if id != index {
                    assert(previous_keys.dom().contains(id));
                    assert(records@[id as int] == old_records[id as int]);
                }
            }
            assert forall|id: nat| #[trigger] keys.dom().contains(id) implies
                id < count && keys[id].registry == startup.id() && keys[id].index == id by {}
            assert forall|id: nat| #[trigger] zeroes.dom().contains(id) <==> keys.dom().contains(id) by {
                if id != index { assert(previous_zeroes.dom().contains(id) == previous_keys.dom().contains(id)); }
            }
            assert forall|id: nat| #[trigger] zeroes.dom().contains(id) implies
                id < count && zeroes[id].ready_at(keys[id], view@) by {
                if id != index {
                    assert(previous_zeroes.dom().contains(id));
                    assert(previous_zeroes[id] == zeroes[id]);
                    zeroes[id].forward(keys[id], previous_view, view@);
                }
            }
            }
            index += 1;
        }
        proof_decl! {
            let ghost inventory_ns = record_inventory_namespace((ns, refs_ns, debt_ns, bitmap_ns));
            let tracked installed;
        }
        let ids = {
            proof_with! { Ghost(bitmap_ns), Tracked(view), Ghost(keys), Tracked(zeroes),
            Tracked(startup), Tracked(permit), Ghost(inventory_ns), Ghost(None), Ghost(Some((catalog.0, backing))) => Tracked(installed) }
            FreeIds::new(count)
        };
        if ids.is_err() {
            return {
                proof_with! { |= Tracked(installed) }
                Err(StorageError)
            };
        }
        let ids = ids.unwrap();
        proof_with! { |= Tracked(installed) }
        Ok((records, ids))
    }

    #[inline]
    #[verus_spec(
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacant): Tracked<VacantRecord>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(bit): Tracked<IdLease>, Ghost(ids): Ghost<&FreeIds>, Ghost(id): Ghost<usize>,
            Tracked(lifetime): Tracked<EpochLifetime>, Tracked(inline_charge): Tracked<Option<epoch_charges::slots>>, Tracked(backing): Tracked<&BackingInvariant>
            -> published: Tracked<(RootBudget, Ghost<(FieldWrites, FieldState)>, RootPublication, DebtDraft)>
        requires
            rise.instance_id() == self.ref_count().slot_catalog().0, rise.count() == 1,
            self.wf(), available <= self.ref_count().slot_catalog().1,
            ids.wf(), ids.started(*ready), vacant.fields_ready(self.key(), old(vs)@), vacant.charge.is_none(),
            vacant.zero.bitmap_ready(),
            ids.owns(id, bit), ids.keys().dom().contains(id as nat), ids.keys()[id as nat] == self.key(),
            lifetime.seen(old(vs)@), lifetime.identity().index() == epoch,
            lifetime.identity().birth.is_some() ==> lifetime.identity().key.registry == self.ref_count().epoch_ids(),
            record_epoch_charge(self.key(), lifetime, inline_charge), lifetime.idle(),
            (backing.constant().0, backing.constant().1) == (self.key().budget.0, self.ref_count().backing_id()),
            backing.namespace() != self.ref_count().namespace(),
            lifetime.identity().birth.is_some() == lifetime.backing().is_some(),
            lifetime.backing().is_some() ==> lifetime.backing() == Some(backing.constant().1),
        ensures
            final(vs)@.contains(old(vs)@),
            published@.2.instance_id() == self.ref_count().id(),
            published@.0.describes(published@.2.value(), published@.2.key(), backing.constant().1, available, final(vs)@),
            published@.2.value().view == final(vs)@,
            published@.3.instance_id() == published@.2.instance_id(),
            published@.3.key() == published@.2.key(),
            published@.3.value() == published@.2.value(), published@.3.paired(),
            published@.2.value().binding.matches(ids, id),
            published@.2.value().initial_references() == available as nat + 1,
            published@.2.value().binding.key == self.key(),
            published@.2.value().binding.occupation == bit.occupation_id(),
            published@.2.value().fields == published@.1@.1,
            published@.2.value().epoch == lifetime.identity(),
            published@.2.value().epoch_reset == lifetime.reset(),
            published@.2.value().epoch_backing == lifetime.backing(),
            published@.1@.1.seen(final(vs)@),
            published@.1@.0.current(published@.1@.1),
            published@.1@.0.published(self, old(vs)@, published@.2.value().view, slot, available, epoch, debt),
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches publication to the unit return"
    )]
    pub(super) fn write(&self, slot: u32, epoch: usize, available: u32, debt: usize) {
        proof_decl! {
            let tracked VacantRecord { zero, mut writer, charge: _ } = vacant;
            let ghost initial = vs@;
            let ghost debt_write;
            let ghost slot_write;
            let ghost birth_write;
            let ghost epoch_write;
            let tracked units;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.debt.store(debt as u64, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.0));
                proof {
                    authority.agree(&writer);
                    let stamp = newest_store(previous.debt, permissions.0, caller, vs@, debt as u64, event);
                    previous.debt.point.get_timestamp_monotonic(caller, initial);
                    previous.debt.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { debt: stamp, first_debt: stamp.last, ..previous };
                    authority.update(&mut writer, next);
                    previous.forward(caller, vs@);
                    debt_write = (permissions.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.slot.store(slot, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.0));
                proof {
                    authority.agree(&writer);
                    let stamp = newest_store(previous.slot, permissions.1.0, caller, vs@, slot, event);
                    previous.slot.point.get_timestamp_monotonic(caller, initial);
                    previous.slot.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { slot: stamp, ..previous };
                    authority.update(&mut writer, next);
                    previous.forward(caller, vs@);
                    slot_write = (permissions.1.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.birth.store(available, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.1.0));
                proof {
                    authority.agree(&writer);
                    let stamp = newest_store(previous.birth, permissions.1.1.0, caller, vs@, available, event);
                    previous.birth.point.get_timestamp_monotonic(caller, initial);
                    previous.birth.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { birth: stamp, ..previous };
                    authority.update(&mut writer, next);
                    previous.forward(caller, vs@);
                    birth_write = (permissions.1.1.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.epoch.store(epoch as u64, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.1.1));
                proof {
                    authority.agree(&writer);
                    let stamp = newest_store(previous.epoch, permissions.1.1.1, caller, vs@, epoch as u64, event);
                    previous.epoch.point.get_timestamp_monotonic(caller, initial);
                    previous.epoch.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { epoch: stamp, ..previous };
                    authority.update(&mut writer, next);
                    previous.forward(caller, vs@);
                    epoch_write = (permissions.1.1.1, event, vs@);
                    fields = (permissions, authority);
                }
            });
        }};
        proof! { zero.forward(self.key().refs, initial, vs@); }
        proof_decl! {
            let ghost written_view = vs@;
            let ghost final_fields = writer@;
            assert(final_fields.birth.point.hist().value(final_fields.birth.last) == available);
            lifetime.forward(initial, vs@);
            let tracked lease = RecordLease::from_claim(ids, id, bit, writer, ready.clone(), lifetime, vs@, inline_charge);
        }
        proof_with! { Tracked(rise), Tracked(&mut *vs), Tracked(zero), Tracked(lease), Tracked(backing) => Tracked(units) }
        self.refs.publish(available as u64 + 1);
        proof_decl! {
            let ghost writes = FieldWrites { debt: (debt_write.0, debt_write.1), slot: (slot_write.0, slot_write.1), birth: (birth_write.0, birth_write.1), epoch: (epoch_write.0, epoch_write.1) };
        }
        proof! {
            final_fields.forward(written_view, vs@);
            debt_write.0.get_timestamp_monotonic(vs@, debt_write.2);
            slot_write.0.get_timestamp_monotonic(vs@, slot_write.2);
            birth_write.0.get_timestamp_monotonic(vs@, birth_write.2);
            epoch_write.0.get_timestamp_monotonic(vs@, epoch_write.2);
        }
        proof_decl! { let tracked (units, right, draft) = units; }
        proof_with! { |= Tracked((units, Ghost((writes, final_fields)), right, draft)) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<ZeroReferenceCount>,
            Tracked(lease): Tracked<RecordLease>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(retired): Tracked<Option<EpochRetirement>>, Tracked(backing): Tracked<&BackingInvariant>
            -> returned: Tracked<(Ghost<IdRelease>, bitmap_inventory::samples, Ghost<Option<RejectedRetirement>>, Option<RawActorRight>)>
        requires
            self.wf(), ids.wf(), ids.started(*ready), ids.anchor_budget().is_none(),
            self.key().registry == ids.start_id(), self.key().index == id,
            ids.keys().dom().contains(id as nat), ids.keys()[id as nat] == self.key(),
            lease.registered(), lease.key() == self.key(), lease.writer_matches(),
            zero.ready(self.ref_count(), old(vs)@), lease.fields().seen(old(vs)@),
            lease.can_return_epoch(retired), backing.namespace() != ids.namespace(),
            zero.can_return(lease.binding().occupation, Some(backing.constant().1)),
        ensures
            final(vs)@.contains(old(vs)@),
            ids.released_at_revision(id, returned@.0@, returned@.1, old(vs)@, final(vs)@),
            returned@.0@.occupation == lease.binding().occupation,
            returned@.2@.is_some() == zero.rejected_birth().is_some(),
            returned@.3.is_some() == zero.rejected_birth().is_some(),
            returned@.3.is_some() ==> zero.idle_final_right(returned@.3.unwrap()),
            returned@.2@.is_some() ==> {
                let attribution = returned@.2@.unwrap();
                &&& attribution.instance_id() == backing.constant().1
                &&& attribution.key() == zero.rejected_birth().unwrap()
                &&& attribution.value() == (lease.binding().occupation, zero.receipt.value().2.unwrap().2)
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the bitmap return to the unit result"
    )]
    pub(super) fn return_slot(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            ids.ordinary_inventory();
            lease.matches_directory(ids, id, ready);
            let tracked (bit, vacant) = lease.for_return(ids, id, vs@, zero, retired);
            let tracked released;
        }
        proof_decl! {
            let tracked vacancy = MetadataVacancy::for_record(vacant);
        }
        proof_with! { Tracked(vs), Tracked(bit), Tracked(Some(vacancy)), Tracked(None), Tracked(Some(backing)) => Tracked(released) }
        ids.release(id);
        proof_decl! { let tracked returned = (released.0, released.1, Ghost(released.3@.unwrap().returned_rejection()), released.4); }
        proof_with! { |= Tracked(returned) }
        ()
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&RecordSupport>, Tracked(backing): Tracked<&BackingInvariant>,
            Ghost(amount): Ghost<u64> -> outcome: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, Option<DebtCalls::issued>, Option<DebtAcknowledgment>)>
        requires
            self.wf(), access.snapshot().is_some(), access.for_registry(backing.constant().1),
            self.ref_count().backing_id() == backing.constant().1,
            access.snapshot().unwrap().acquired(self.ref_count(), old(vs)@, amount),
            backing.namespace() != self.namespace() && backing.namespace() != self.ref_count().namespace(),
            backing.namespace() != self.debt_namespace(),
        ensures
            final(vs)@.contains(old(vs)@), outcome@.0@.0.loc() == self.debt_loc(),
            outcome@.0@.1.order == Ordering::Relaxed,
            load_relaxed(outcome@.0@.0, old(vs)@, final(vs)@, value, outcome@.0@.1.timestamp, outcome@.0@.1.message_view),
            {
                let initial = access.snapshot().unwrap().publication.value().fields.debt;
                &&& initial.point.hist().contains_timestamp(initial.last)
                &&& initial.last <= outcome@.0@.1.timestamp
                &&& if initial.last == outcome@.0@.1.timestamp {
                    value == initial.point.hist().value(initial.last)
                } else {
                    value == NO_DEBT as u64
                }
            },
            outcome@.1.is_some() == (value != NO_DEBT as u64),
            outcome@.2.is_some() == (outcome@.0@.1.timestamp > access.snapshot().unwrap().publication.value().fields.debt.last),
            outcome@.2.is_some() ==> outcome@.2.unwrap().matches((self.ref_count().id(), access.snapshot().unwrap().birth)),
            outcome@.1.is_some() ==> {
                let issued = outcome@.1.unwrap();
                &&& issued.instance_id() == self.debt_source()
                &&& issued.value() == (DebtCheck { record: self.key(), birth: access.snapshot().unwrap().birth, value, event: outcome@.0@.1 })
                &&& issued.value().event.timestamp == access.snapshot().unwrap().publication.value().fields.debt.last
                &&& issued.value().event.order == Ordering::Relaxed
            },
        opens_invariants [backing.namespace(), self.namespace(), self.ref_count().namespace(), self.debt_namespace()]
        no_unwind
    )]
    pub(super) fn debt(&self) -> u64 {
        proof_decl! { let tracked outcome; }
        let value = verus_exec_expr! {{
            let value;
            let tracked invariant = self.refs.proof_invariant();
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked held = access.borrow_record(&registered);
                open_atomic_invariant!(invariant.inner() => reference => {
                let ghost publication = held.publication.value();
                let tracked lease = self.refs.live_record(&reference, held, vs@, amount);
                open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                    let ghost caller = vs@;
                    let tracked point = &fields.0.0;
                    open_atomic_invariant!(self.debt_issuer.borrow().inner() => next => {
                        let (word, Ghost(event)) = self.debt.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                        value = word;
                        proof {
                            let initial = publication.fields.debt;
                            let latest = lease.fields();
                            fields.1.agree(lease.writer());
                            assert(latest.same_publication(publication.fields));
                            assert(latest.debt.point.hist().contains_timestamp(latest.first_debt));
                            assert(initial.point.hist().contains_timestamp(initial.last));
                            assert(point.hist().contains_timestamp(event.timestamp));
                            assert(point.hist().value(event.timestamp) == word);
                            initial.forward(publication.view, caller);
                            initial.point.get_timestamp_loc(*point, caller);
                            assert(latest.first_debt <= event.timestamp <= latest.debt.last);
                            if event.timestamp == latest.first_debt {
                                assert(point.hist().get(event.timestamp) == initial.point.hist().get(initial.last));
                            } else {
                                assert(point.hist().value(event.timestamp) == NO_DEBT as u64);
                            }
                            let tracked issued = if word != NO_DEBT as u64 {
                                Some(self.debt_calls.borrow().issue(
                                    DebtCheck { record: self.key(), birth: held.birth, value: word, event },
                                    &mut next,
                                ))
                            } else {
                                None
                            };
                            let tracked acknowledgment = if event.timestamp > latest.first_debt {
                                let tracked model = self.refs.proof_model();
                                let tracked paid = model.observe_acknowledgment(held.birth, &reference.1.0);
                                Some(DebtAcknowledgment { model: model.clone(), paid })
                            } else { None };
                            outcome = (Ghost((*point, event)), issued, acknowledgment);
                        }
                    });
                });
            });
            });
            value
        }};
        proof_with! { |= Tracked(outcome) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&RecordSupport>,
            Tracked(backing): Tracked<&BackingInvariant>, Ghost(amount): Ghost<u64>
            -> seen: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires
            self.wf(),
            access.snapshot().is_some(), access.for_registry(backing.constant().1),
            access.snapshot().unwrap().acquired(self.ref_count(), old(vs)@, amount),
            backing.constant().1 == self.ref_count().backing_id(),
            backing.namespace() != self.namespace() && backing.namespace() != self.ref_count().namespace(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.slot_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
            seen@.0 == access.snapshot().unwrap().publication.value().fields.slot.point,
            seen@.1.order == Ordering::Relaxed,
            seen@.1.timestamp == access.snapshot().unwrap().publication.value().fields.slot.last,
            value == access.snapshot().unwrap().publication.value().fields.slot.point.hist().value(seen@.1.timestamp),
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn slot(&self) -> u32 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            let tracked credit = create_open_invariant_credit();
            let tracked invariant = self.refs.proof_invariant();
            open_atomic_invariant!(invariant.inner() => reference => {
                let ghost publication = access.snapshot().unwrap().publication.value();
                let tracked writer;
                proof {
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        let tracked held = access.borrow_record(&registered);
                        let tracked lease = self.refs.live_record(&reference, held, vs@, amount);
                        writer = lease.writer();
                    });
                }
                open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                    let tracked point = &fields.0.1.0;
                    let ghost caller = vs@;
                    let (word, Ghost(event)) = self.slot.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                    value = word;
                    proof {
                        fields.1.agree(writer);
                        let stamp = publication.fields.slot;
                        assert(stamp.point == *point);
                        stamp.forward(publication.view, caller);
                        assert(event.timestamp >= stamp.last);
                        assert(point.hist().contains_timestamp(event.timestamp));
                        assert(event.timestamp == stamp.last);
                        seen = (*point, event);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&RecordSupport>, Tracked(backing): Tracked<&BackingInvariant>, Ghost(amount): Ghost<u64>
            -> seen: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires
            self.wf(), access.snapshot().is_some(), access.for_registry(backing.constant().1),
            self.ref_count().backing_id() == backing.constant().1,
            access.snapshot().unwrap().acquired(self.ref_count(), old(vs)@, amount),
            backing.namespace() != self.namespace() && backing.namespace() != self.ref_count().namespace(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.birth_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
            seen@.0 == access.snapshot().unwrap().publication.value().fields.birth.point,
            seen@.1.timestamp == access.snapshot().unwrap().publication.value().fields.birth.last && seen@.1.order == Ordering::Relaxed,
            value == access.snapshot().unwrap().publication.value().fields.birth.point.hist().value(seen@.1.timestamp),
        opens_invariants [backing.namespace(), self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn birth(&self) -> u32 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            let tracked invariant = self.refs.proof_invariant();
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked held = access.borrow_record(&registered);
                open_atomic_invariant!(invariant.inner() => reference => {
                let ghost publication = held.publication.value();
                let tracked lease = self.refs.live_record(&reference, held, vs@, amount);
                open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                    let tracked point = &fields.0.1.1.0;
                    let ghost caller = vs@;
                    let (word, Ghost(event)) = self.birth.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                    value = word;
                    proof {
                        let tracked writer = lease.writer();
                        fields.1.agree(writer);
                        let stamp = publication.fields.birth;
                        assert(stamp.point == *point);
                        stamp.forward(publication.view, caller);
                        assert(event.timestamp >= stamp.last);
                        assert(point.hist().contains_timestamp(event.timestamp));
                        assert(event.timestamp == stamp.last);
                        seen = (*point, event);
                    }
                });
            });
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(right): Tracked<EpochRead>, Ghost(amount): Ghost<u64>
            -> seen: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires self.wf(), right.allows(self, old(vs)@, amount),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.epoch_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
            seen@.0 == right.stamp().point,
            seen@.1.timestamp == right.stamp().last && seen@.1.order == Ordering::Relaxed,
            value == right.stamp().point.hist().value(seen@.1.timestamp),
            value == right.identity().index() as u64,
        opens_invariants [self.namespace(), self.ref_count().namespace(), right.backing_namespace(self.namespace())]
        no_unwind
    )]
    pub(super) fn epoch(&self) -> u64 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let value;
            let tracked invariant = self.refs.proof_invariant();
            open_atomic_invariant!(invariant.inner() => reference => {
                let ghost caller = vs@;
                let tracked writer;
                proof {
                    match &right {
                        EpochRead::Live(access, backing) => {
                            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked held = access.borrow_record(&registered);
                                let publication = held.publication.value();
                                let tracked lease = self.refs.live_record(&reference, held, caller, amount);
                                assert(lease.fields().epoch == right.stamp());
                                right.stamp().forward(publication.view, caller);
                                writer = lease.writer();
                            });
                        },
                        EpochRead::Retired(lease, _) => { writer = (*lease).writer(); },
                    }
                }
                open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                    let tracked point = &fields.0.1.1.1;
                    let (word, Ghost(event)) = self.epoch.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                    value = word;
                    proof {
                        fields.1.agree(writer);
                        let stamp = right.stamp();
                        assert(stamp.point == *point);
                        assert(event.timestamp >= stamp.last);
                        assert(point.hist().contains_timestamp(event.timestamp));
                        assert(event.timestamp == stamp.last);
                        seen = (*point, event);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(previous =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<RecordSupport>, Tracked(backing): Tracked<&BackingInvariant>,
            Ghost(amount): Ghost<u64>, Tracked(attempt): Tracked<DebtCalls::issued>,
            Tracked(custody): Tracked<&DebtInvariant>, Tracked(commit): Tracked<&DebtCommitted>,
            Tracked(actor): Tracked<Option<SlotActor>>
            -> exchanged: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                RefModel::exchanges, Option<PredecessorPayment>, RecordSupport, Option<SlotActor>, DebtAcknowledgment)>
        requires
            self.wf(), access.snapshot().is_some(), access.for_registry(backing.constant().1),
            self.ref_count().backing_id() == backing.constant().1,
            access.snapshot().unwrap().acquired(self.ref_count(), old(vs)@, amount),
            backing.namespace() != self.namespace() && backing.namespace() != self.ref_count().namespace(),
            backing.namespace() != custody.namespace(), backing.constant().1 == custody.constant().2,
            commit.value().units.is_some() ==> actor.is_some(),
            actor.is_some() ==> actor.unwrap().instance_id() == backing.constant().2
                && actor.unwrap().value().may_pay(commit.key()),
            attempt.instance_id() == self.debt_source(),
            attempt.value().birth == access.snapshot().unwrap().birth, attempt.value().record == self.key(),
            attempt.value().value != NO_DEBT as u64,
            attempt.value().event.timestamp == access.snapshot().unwrap().publication.value().fields.debt.last,
            attempt.value().event.order == Ordering::Relaxed,
            custody.constant().0 == self.key().registry, custody.namespace() != self.namespace(),
            custody.namespace() != self.ref_count().namespace(),
            commit.instance_id() == custody.constant().1,
            commit.key() == (self.ref_count().id(), access.snapshot().unwrap().birth),
            commit.value().candidate == access.snapshot().unwrap().publication.value(),
            old(vs)@.contains(commit.value().view),
        ensures
            final(vs)@.contains(old(vs)@), exchanged@.0@.0.loc() == self.debt_loc(), exchanged@.0@.1.loc() == self.debt_loc(),
            exchanged@.0@.0.hist().is_max_timestamp(exchanged@.0@.2.load_timestamp),
            exchanged@.0@.1.hist().is_max_timestamp(exchanged@.0@.2.load_timestamp + 1),
            exchanged@.0@.2.success_order == Ordering::AcqRel,
            exchanged@.0@.2.failure_order.is_none(), exchanged@.0@.2.weak.is_none(),
            update_success(exchanged@.0@.0, exchanged@.0@.1, old(vs)@, final(vs)@, previous, NO_DEBT as u64, Ordering::AcqRel, exchanged@.0@.2),
            exchanged@.3.snapshot().is_some() && exchanged@.3.for_registry(backing.constant().1),
            exchanged@.3.snapshot().unwrap().acquired(self.ref_count(), final(vs)@, amount),
            exchanged@.3.snapshot().unwrap().publication == access.snapshot().unwrap().publication,
            exchanged@.3.snapshot().unwrap().birth == access.snapshot().unwrap().birth,
            access.snapshot().unwrap().ordinary() ==> exchanged@.3.snapshot().unwrap().ordinary(),
            amount == 1 ==> exchanged@.3.snapshot().unwrap().raw_actor() == access.snapshot().unwrap().raw_actor(),
            exchanged@.3.member.is_some() == access.member.is_some(),
            exchanged@.3.member.is_some() ==> exchanged@.3.member.unwrap().key() == access.member.unwrap().key(),
            exchanged@.5.matches(commit.key()),
            exchanged@.1.instance_id() == self.ref_count().id(),
            exchanged@.1.key() == attempt.key(),
            exchanged@.1.value() == (DebtResult { record: self.key(), birth: access.snapshot().unwrap().birth, value: previous, event: exchanged@.0@.2 }),
            commit.value().installed(),
            previous == NO_DEBT as u64 ==>
                exchanged@.0@.2.load_timestamp > access.snapshot().unwrap().publication.value().fields.debt.last,
            exchanged@.2.is_some() == (previous != NO_DEBT as u64 && commit.value().units.is_some()),
            exchanged@.4 == if exchanged@.2.is_some() { None } else { actor },
            exchanged@.2.is_some() ==> {
                let payment = exchanged@.2.unwrap();
                let units = payment.snapshot();
                let key = units.publication.value().binding.key;
                &&& payment.instance_id() == custody.constant().1 && payment.key() == commit.key()
                &&& payment.owns_original() && units == commit.value().units.unwrap()
                &&& payment.actor() == actor && payment.actor().is_some()
                &&& payment.actor().unwrap().instance_id() == backing.constant().2
                &&& key.index as u64 == previous && key.registry == self.key().registry
                &&& commit.value().install.previous_origin ==
                    Some(((units.publication.instance_id(), units.birth), units.publication.value()))
                &&& units.acquired_for(key, final(vs)@, commit.value().amount)
            },
            previous != NO_DEBT as u64 ==> {
                let debt = access.snapshot().unwrap().publication.value().fields.debt;
                &&& exchanged@.0@.2.load_timestamp == debt.last
                &&& previous == debt.point.hist().value(debt.last)
                &&& previous == commit.value().previous as u64
                &&& exchanged@.2.is_some() == (previous != super::encoding::FIRST_EPOCH as u64)
                &&& commit.value().amount ==
                    access.snapshot().unwrap().publication.value().fields.birth.point.hist().value(access.snapshot().unwrap().publication.value().fields.birth.last) + 1
            },
        opens_invariants [self.namespace(), self.ref_count().namespace(), custody.namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn take_debt(&self) -> u64 {
        proof_decl! {
            let ghost evidence;
            let tracked paid;
            let tracked predecessor;
            let tracked restored;
            let tracked available_actor;
            let tracked acknowledgment;
        }
        let value = verus_exec_expr! {{
            let value;
            let tracked invariant = self.refs.proof_invariant();
            let tracked model = self.refs.proof_model();
            open_atomic_invariant!(backing.inner() => registered => {
                let ghost initial = registered;
                let ghost original = access.snapshot().unwrap();
                let ghost entered = vs@;
                let tracked mut held;
                let tracked shell;
                let ghost saved;
                let ghost member;
                proof {
                    BackingPred::opened(backing.constant(), &registered);
                    if access.member.is_some() {
                        let tracked entry = access.member.tracked_unwrap();
                        member = Some(entry.key());
                        let tracked mut support = BackingPred::checkout_record(&mut registered, entry);
                        saved = Some(support);
                        held = support.record.tracked_take();
                        shell = Some(support);
                    } else {
                        member = None;
                        held = access.raw.tracked_unwrap();
                        shell = None;
                        saved = None;
                    }
                    assert(held == original);
                    assert(held.acquired(self.ref_count(), vs@, amount));
                }
                open_atomic_invariant!(custody.inner() => debts => {
                    open_atomic_invariant!(invariant.inner() => reference => {
                    let tracked (counter, (mut ledger, (writes, (rejected, account)))) = reference;
                    let ghost caller = vs@;
                    let ghost publication = held.publication.value();
                    let ghost original_units = held.token.multiset();
                    let ghost original_view = vs@;
                    let ghost unit = original_units.choose();
                    proof {
                        DebtCustody::confirm(&debts, commit);
                        commit.value().facts(commit.key(), self.key().registry);
                        self.refs.take_state_facts((counter, (ledger, (writes, (rejected, account)))));
                        assert(original_units.count(unit) > 0);
                        model.live_refs(original_units, held.birth, &ledger, &held.token);
                        model.current_publication(held.birth, publication, &ledger, &held.publication);
                    }
                    let ghost previous_lease = ledger.value().lease.unwrap();
                    let tracked mut attempt = attempt;
                    proof {
                        let key = attempt.key();
                        if ledger.value().attempts.dom().contains(key) {
                            let tracked duplicate = model.used_debt(key, ledger.value().attempts[key], &ledger);
                            attempt.unique(duplicate);
                            assert(false);
                        }
                    }
                    let tracked mut lease = model.begin_debt(attempt, &mut ledger, attempt);
                    proof { assert(lease == previous_lease); }
                    let tracked removed = held.token.remove(unit);
                    open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                        let tracked (mut permissions, mut authority) = fields;
                        let ghost before = permissions.0;
                        let (word, Ghost(event)) = self.debt.swap(NO_DEBT as u64, Ordering::AcqRel, Tracked(vs), Tracked(&mut permissions.0));
                        value = word;
                        proof {
                            let tracked writer = lease.writer();
                            authority.agree(writer);
                            let previous = writer@;
                            let first = publication.fields.debt;
                            assert(previous == previous_lease.fields());
                            assert(previous.same_publication(publication.fields));
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == word);
                            first.forward(publication.view, caller);
                            first.point.get_timestamp_loc(before, caller);
                            assert(previous.first_debt <= event.load_timestamp <= previous.debt.last);
                            if event.load_timestamp < previous.debt.last {
                                assert(before.hist().contains_timestamp(event.load_timestamp + 1));
                                assert(false);
                            }
                            assert(event.load_timestamp == previous.debt.last);
                            if event.load_timestamp == previous.first_debt {
                                assert(before.hist().get(previous.first_debt) == first.point.hist().get(first.last));
                                assert(word == commit.value().previous as u64);
                            }
                            if word != NO_DEBT as u64 {
                                assert(event.load_timestamp == previous.first_debt);
                                assert(before.hist().get(previous.first_debt) == first.point.hist().get(first.last));
                                if debts.1.0.value().paid.dom().contains(commit.key()) {
                                    let tracked earlier = DebtCustody::payment(&debts, commit);
                                    model.predecessor_paid(earlier.key(), earlier.value(), &ledger, earlier);
                                    assert(false);
                                }
                            }
                            let updated = previous.extend_debt_suffix(permissions.0, caller, vs@, word, event);
                            lease.update_writer(&mut authority, updated);
                            evidence = (before, permissions.0, event);
                            fields = (permissions, authority);
                        }
                    });
                    proof {
                        let new_unit = RefUnit { raw: unit.raw, birth: held.birth, view: vs@ };
                        let debt = lease.fields().debt;
                        assert(lease.binding() == previous_lease.binding());
                        assert(lease.fields().same_publication(publication.fields));
                        assert(debt.seen(vs@));
                        let result = DebtResult { record: self.key(), birth: held.birth, value, event: evidence.2 };
                        let tracked (Tracked(replacement), Tracked(receipt)) =
                            model.finish_debt(lease, unit, vs@, result, &mut ledger, removed, lease);
                        if value != NO_DEBT as u64 {
                            let tracked (checkout, ready_actor, ticket) = DebtCustody::withdraw(&mut debts, &mut registered, commit, receipt.clone(), actor);
                            let tracked paid = model.acknowledge(held.birth, receipt.key(), receipt.value(), &mut ledger, ticket, &receipt);
                            acknowledgment = DebtAcknowledgment { model: model.clone(), paid };
                            available_actor = ready_actor;
                            if checkout.is_some() {
                                let tracked held = checkout.tracked_borrow().borrow_units();
                                let key = held.publication.value().binding.key;
                                held.forward_for(key, commit.value().view, vs@, commit.value().amount);
                            }
                            predecessor = checkout;
                        } else {
                            assert(previous_lease.fields().debt.last > previous_lease.fields().first_debt);
                            let tracked paid = model.observe_acknowledgment(held.birth, &ledger);
                            acknowledgment = DebtAcknowledgment { model: model.clone(), paid };
                            predecessor = None;
                            available_actor = actor;
                        }
                        paid = receipt;
                        held.token.insert(replacement);
                        let refreshed = held.token.multiset();
                        assert(refreshed =~= original_units.remove(unit).insert(new_unit));
                        refresh_debt_reference(original_units, refreshed, unit, new_unit, held.birth, original_view, vs@);
                        assert(ledger.value().units.count(new_unit) > 0);
                        assert(debt_covered(debt, ledger.value().units, counter.hist().thread_view(ledger.value().region.last)));
                        self.refs.put_state_facts((counter, (ledger, (writes, (rejected, account)))));
                        reference = (counter, (ledger, (writes, (rejected, account))));
                    }
                    });
                });
                proof {
                    if member.is_some() {
                        let key = member.unwrap();
                        let tracked mut support = shell.tracked_unwrap();
                        support.record = Some(held);
                        BackingPred::same_record_membership(original, held, self.key(), entered, vs@, amount);
                        BackingPred::preserve_member(key, saved.unwrap(), support, self.key(), vs@, amount);
                        let tracked entry = BackingPred::checkin_record(&mut registered, key, support);
                        restored = RecordSupport { raw: None, member: Some(entry) };
                    } else {
                        restored = RecordSupport { raw: Some(held), member: None };
                    }
                }
            });
            value
        }};
        proof_with! { |= Tracked((Ghost(evidence), paid, predecessor, restored, available_actor, acknowledgment)) }
        value
    }
}
