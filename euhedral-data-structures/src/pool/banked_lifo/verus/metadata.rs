// verus: proven
//! Registered zero-count custody for record and epoch bitmap entries.

use super::chain::LinkDirectory;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

use super::super::free_ids::FreeIds;
use super::IdStart;
use super::backings::{BackingInvariant, BackingPred};
use super::epoch_anchors::EpochAnchorNumber;
use super::epoch_charges::epoch_charges;
use super::epoch_refs::EpochZero;
use super::epoch_word::{EpochReset, EpochWriter};
use super::id_model::{IdLease, OccupationId, registered_anchor};
use super::inventory::bitmap_inventory;
use super::record_fields::VacantRecord;
use super::rejected_records::RejectedRetirement;
use super::slot_actors::RawActorRight;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;

verus! {

pub(in crate::pool) open spec fn record_inventory_namespace(names: (int, int, int, int)) -> int {
    let fields = if names.1 > names.0 { names.1 } else { names.0 };
    let metadata = if names.2 > fields { names.2 } else { fields };
    1 + if names.3 > metadata { names.3 } else { metadata }
}

pub ghost struct MetadataKey {
    pub refs: (CellId, InstanceId),
    pub writer: Loc,
    pub registry: InstanceId,
    pub index: usize,
    pub is_epoch: bool,
    pub budget: (InstanceId, int),
}

impl MetadataKey {
    pub(in crate::pool::banked_lifo) open spec fn accepts_charge(self, charge: epoch_charges::slots) -> bool {
        charge.instance_id() == self.budget.0 && 0 <= charge.element() < self.budget.1
    }

    pub(in crate::pool::banked_lifo) open spec fn record_charge(self, charge: epoch_charges::slots) -> bool {
        !self.is_epoch && self.accepts_charge(charge) && charge.element() == self.index
    }
}

pub ghost struct MetadataBinding {
    pub key: MetadataKey,
    pub instance: InstanceId,
    pub bit: u32,
    pub occupation: OccupationId,
    pub anchor: Option<(InstanceId, nat, nat)>,
}

impl MetadataBinding {
    pub(in crate::pool::banked_lifo) open spec fn registered_by(self, ready: IdStart::ready) -> bool {
        let (capacity, words, keys, inventory, anchor_budget) = ready.value();
        &&& ready.key() == ()
        &&& ready.instance_id() == self.key.registry
        &&& self.key.index < capacity
        &&& keys.get(self.key.index as nat) == Some(self.key)
        &&& self.key.index / 64 < words.len()
        &&& words[(self.key.index / 64) as int].1 == self.instance
        &&& self.bit == (self.key.index % 64) as u32
        &&& self.occupation.inventory == inventory && self.occupation.index == self.key.index
        &&& registered_anchor(self.occupation, self.anchor, anchor_budget)
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(self, ids: &FreeIds, id: usize) -> bool {
        &&& self.key.index == id
        &&& ids.word_at(id).is_some()
        &&& ids.word_at(id).unwrap().1 == self.instance
        &&& self.bit == (id % 64) as u32
        &&& self.occupation.inventory == ids.inventory_id() && self.occupation.index == id
        &&& registered_anchor(self.occupation, self.anchor, ids.anchor_budget())
        &&& ids.keys().dom().contains(id as nat)
        &&& ids.keys()[id as nat] == self.key
    }

    pub(in crate::pool::banked_lifo) proof fn matches_directory(
        self, ids: &FreeIds, id: usize, tracked bound: &IdStart::ready, tracked ready: &IdStart::ready,
    )
        requires
            self.registered_by(*bound), ids.wf(), ids.started(*ready),
            self.key.registry == ids.start_id(), self.key.index == id,
            ids.keys().dom().contains(id as nat), ids.keys()[id as nat] == self.key,
        ensures self.matches(ids, id),
    {
        bound.agree(ready);
        ids.registered_key(id);
        ids.registered_word(id, *ready);
    }
}

pub tracked struct VacantEpoch {
    pub tracked zero: EpochZero,
    pub tracked writer: EpochWriter,
}

impl VacantEpoch {
    pub(in crate::pool::banked_lifo) open spec fn ready_at(self, key: MetadataKey, view: ThreadView) -> bool {
        &&& key.is_epoch
        &&& self.zero.acquired(key.refs, view)
        &&& self.writer.id() == key.writer
        &&& self.writer@.seen(view) && self.writer@.initialized() && self.writer@.live()
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, key: MetadataKey, prior: ThreadView, later: ThreadView)
        requires self.ready_at(key, prior), later.contains(prior),
        ensures self.ready_at(key, later),
    {
        self.zero.forward(key.refs, prior, later);
        self.writer@.forward(prior, later);
    }
}

pub tracked struct MetadataVacancy {
    tracked record: Option<VacantRecord>,
    tracked epoch: Option<VacantEpoch>,
}

impl MetadataVacancy {
    pub(in crate::pool::banked_lifo) open spec fn retirement_registry(backing: Option<&BackingInvariant>) -> Option<InstanceId> {
        if backing.is_some() { Some(backing.unwrap().constant().1) } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn retirement_namespaces(backing: Option<&BackingInvariant>) -> ISet<int> {
        if backing.is_some() { iset![backing.unwrap().namespace()] } else { ISet::empty() }
    }

    pub(in crate::pool::banked_lifo) proof fn for_record(tracked record: VacantRecord)
        -> (tracked vacancy: Self)
        ensures
            forall|key: MetadataKey, view: ThreadView| #[trigger] vacancy.ready_at(key, view) == record.ready_at(key, view),
            vacancy.rejected_birth() == record.zero.rejected_birth(),
            forall|right: RawActorRight| #[trigger] vacancy.idle_final_right(right) == record.zero.idle_final_right(right),
            vacancy.retiring_actor() == (if record.zero.retiring.is_some() {
                record.zero.retiring.unwrap().value().retiring_actor
            } else { None }),
            forall|key: MetadataKey, view: ThreadView, id: OccupationId, registry: Option<InstanceId>|
                #[trigger] vacancy.returnable(key, view, id, registry) ==
                    (record.returning_at(key, view) && record.zero.can_return(id, registry)),
    {
        Self { record: Some(record), epoch: None }
    }

    pub(in crate::pool::banked_lifo) proof fn for_epoch(tracked epoch: VacantEpoch)
        -> (tracked vacancy: Self)
        ensures
            forall|key: MetadataKey, view: ThreadView| #[trigger] vacancy.ready_at(key, view) == epoch.ready_at(key, view),
            vacancy.rejected_birth().is_none(),
            forall|key: MetadataKey, view: ThreadView, id: OccupationId, registry: Option<InstanceId>|
                #[trigger] vacancy.returnable(key, view, id, registry) == epoch.ready_at(key, view),
    {
        Self { record: None, epoch: Some(epoch) }
    }

    pub(in crate::pool::banked_lifo) closed spec fn ready_at(self, key: MetadataKey, view: ThreadView) -> bool {
        if key.is_epoch {
            self.record.is_none() && self.epoch.is_some() && self.epoch.unwrap().ready_at(key, view)
        } else {
            self.epoch.is_none() && self.record.is_some() && self.record.unwrap().ready_at(key, view)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn returnable(
        self, key: MetadataKey, view: ThreadView, id: OccupationId, registry: Option<InstanceId>,
    ) -> bool {
        if key.is_epoch {
            self.ready_at(key, view)
        } else {
            &&& self.epoch.is_none() && self.record.is_some()
            &&& self.record.unwrap().returning_at(key, view)
            &&& self.record.unwrap().zero.can_return(id, registry)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn returned_rejection(self) -> Option<RejectedRetirement> {
        if self.record.is_some() { self.record.unwrap().zero.retirement_returned } else { None }
    }

    pub(in crate::pool::banked_lifo) closed spec fn rejected_birth(self) -> Option<(InstanceId, nat)> {
        if self.record.is_some() { self.record.unwrap().zero.rejected_birth() } else { None }
    }

    pub(in crate::pool::banked_lifo) closed spec fn retiring_actor(self) -> Option<nat> {
        if self.record.is_some() && self.record.unwrap().zero.retiring.is_some() {
            self.record.unwrap().zero.retiring.unwrap().value().retiring_actor
        } else { None }
    }

    pub(in crate::pool::banked_lifo) closed spec fn idle_final_right(self, right: RawActorRight) -> bool {
        self.record.is_some() && self.record.unwrap().zero.idle_final_right(right)
    }

    pub(in crate::pool::banked_lifo) proof fn finish_return(
        tracked mut self, key: MetadataKey, view: ThreadView, id: OccupationId,
        tracked sample: &bitmap_inventory::samples, tracked backing: Option<&BackingInvariant>,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked outcome: (Self, Option<RawActorRight>))
        requires
            self.returnable(key, view, id, Self::retirement_registry(backing)),
            sample.key() == sample.value().revision, sample.instance_id() == id.inventory, sample.value().valid(),
            sample.value().changed_birth == Some(id.birth),
            sample.value().change.is_some() && sample.value().change.unwrap().available,
            sample.value().change.unwrap().index() == id.index,
        ensures
            outcome.0.ready_at(key, view), outcome.0.returned_rejection().is_some() == self.rejected_birth().is_some(),
            outcome.1.is_some() == self.rejected_birth().is_some(),
            outcome.1.is_some() ==> self.idle_final_right(outcome.1.unwrap()),
            outcome.0.returned_rejection().is_some() ==> {
                let returned = outcome.0.returned_rejection().unwrap();
                &&& Self::retirement_registry(backing) == Some(returned.instance_id())
                &&& returned.key() == self.rejected_birth().unwrap()
                &&& self.retiring_actor().is_some()
                &&& returned.value() == (id, self.retiring_actor().unwrap())
            },
        opens_invariants Self::retirement_namespaces(backing),
    {
        let tracked mut pin = None;
        if !key.is_epoch {
            let tracked mut record = self.record.tracked_take();
            if record.zero.retiring.is_some() {
                let tracked registry = backing.tracked_unwrap();
                open_atomic_invariant_in_proof!(credit => registry.inner() => state => {
                    BackingPred::opened(registry.constant(), &state);
                    pin = record.zero.complete_bitmap_return(id, sample, &mut state);
                });
            } else {
                record.zero.empty_retirement_ready();
            }
            self.record = Some(record);
        }
        (self, pin)
    }

    pub(in crate::pool::banked_lifo) proof fn take_record(
        tracked self, key: MetadataKey, view: ThreadView,
    ) -> (tracked vacancy: VacantRecord)
        requires !key.is_epoch, self.ready_at(key, view),
        ensures vacancy.ready_at(key, view),
    {
        self.record.tracked_unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn take_epoch(
        tracked self, key: MetadataKey, view: ThreadView,
    ) -> (tracked vacancy: VacantEpoch)
        requires key.is_epoch, self.ready_at(key, view),
        ensures vacancy.ready_at(key, view),
    {
        self.epoch.tracked_unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, key: MetadataKey, prior: ThreadView, later: ThreadView)
        requires self.ready_at(key, prior), later.contains(prior),
        ensures self.ready_at(key, later),
    {
        if key.is_epoch {
            self.epoch.unwrap().forward(key, prior, later);
        } else {
            self.record.unwrap().forward(key, prior, later);
        }
    }
}

pub tracked struct EpochSlot {
    tracked bit: IdLease,
    tracked writer: EpochWriter,
    tracked registry: IdStart::ready,
    ghost key: MetadataKey,
}

impl EpochSlot {
    pub closed spec fn binding(self) -> MetadataBinding {
        MetadataBinding {
            key: self.key, instance: self.bit.instance_id(), bit: self.bit.bit(),
            occupation: self.bit.occupation_id(), anchor: self.bit.anchor_id(),
        }
    }

    pub open spec fn key(self) -> MetadataKey { self.binding().key }

    pub(in crate::pool::banked_lifo) closed spec fn ready(self, view: ThreadView) -> bool {
        &&& self.key.is_epoch
        &&& self.writer.id() == self.key.writer
        &&& self.writer@.seen(view) && self.writer@.initialized()
        &&& self.binding().registered_by(self.registry)
        &&& self.bit.census_matches()
    }

    pub closed spec fn reset(self) -> EpochReset { self.writer@ }

    pub(in crate::pool::banked_lifo) closed spec fn bit_lease(self) -> IdLease { self.bit }

    pub(in crate::pool::banked_lifo) closed spec fn anchor_registration(self) -> Option<(InstanceId, int, InstanceId)> {
        self.registry.value().4
    }

    pub(in crate::pool::banked_lifo) open spec fn matches_number(self, number: EpochAnchorNumber) -> bool {
        let bit = self.bit_lease().anchor.unwrap();
        &&& self.anchor_registration().is_some() && self.bit_lease().anchor.is_some()
        &&& number.instance_id() == self.anchor_registration().unwrap().2
        &&& number.instance_id() == bit.instance_id()
        &&& number.key() == bit.key() && bit.key() == self.binding().occupation.index
        &&& bit.value() == self.binding().occupation.birth
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_bit(tracked &self) -> (tracked bit: &IdLease)
        ensures *bit == self.bit_lease(), bit.occupation_id() == self.binding().occupation,
    {
        &self.bit
    }

    pub(in crate::pool::banked_lifo) proof fn registered(
        tracked &self, view: ThreadView,
    ) -> (tracked ready: IdStart::ready)
        requires self.ready(view),
        ensures self.binding().registered_by(ready), ready.value().4 == self.anchor_registration(),
    {
        self.registry.clone()
    }

    pub(in crate::pool::banked_lifo) proof fn writer(tracked &self, view: ThreadView) -> (tracked writer: &EpochWriter)
        requires self.ready(view),
        ensures writer.id() == self.key().writer, writer@.seen(view), writer@ == self.reset(),
    {
        &self.writer
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, prior: ThreadView, later: ThreadView)
        requires self.ready(prior), later.contains(prior),
        ensures self.ready(later),
    {
        self.writer@.forward(prior, later);
    }

    pub(in crate::pool::banked_lifo) proof fn publish_reset(
        tracked &mut self, tracked authority: &mut GhostVarAuth<EpochReset>, prior: ThreadView, later: ThreadView, pending: InstanceId, birth: nat,
        domain: (LinkDirectory, u32),
    )
        requires
            old(self).ready(prior), old(self).reset().fresh(), later.contains(prior),
            old(authority).id() == old(self).key().writer,
        ensures
            final(self).ready(later), final(self).binding() == old(self).binding(),
            final(self).bit_lease() == old(self).bit_lease(),
            final(self).anchor_registration() == old(self).anchor_registration(),
            final(self).reset() == old(self).reset().published(pending, Some(birth), domain),
            final(self).reset().initialized(), final(self).reset().seen(later),
            final(authority).id() == old(authority).id(), final(authority)@ == final(self).reset(),
    {
        self.forward(prior, later);
        let active = self.reset().published(pending, Some(birth), domain);
        authority.update(&mut self.writer, active);
    }

    pub(in crate::pool::banked_lifo) proof fn claim(
        ids: &FreeIds, id: usize, tracked bit: IdLease, tracked writer: EpochWriter,
        tracked ready: IdStart::ready, key: MetadataKey, view: ThreadView,
    ) -> (tracked slot: Self)
        requires
            ids.wf(), ids.started(ready), ids.owns(id, bit), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == key, key.is_epoch, writer.id() == key.writer, writer@.seen(view), writer@.initialized(),
        ensures
            slot.key() == key, slot.ready(view), slot.binding().matches(ids, id), slot.reset() == writer@,
            slot.binding().instance == bit.instance_id(), slot.binding().bit == bit.bit(),
            slot.binding().occupation == bit.occupation_id(), slot.bit_lease() == bit,
            slot.binding().registered_by(ready), slot.anchor_registration() == ids.anchor_budget(),
    {
        ids.registered_key(id);
        ids.registered_word(id, ready);
        ids.anchor_agrees(bit);
        Self { bit, writer, registry: ready, key }
    }

    pub(in crate::pool::banked_lifo) proof fn for_return(
        tracked self, ids: &FreeIds, id: usize, tracked ready: &IdStart::ready,
        tracked zero: EpochZero, view: ThreadView,
    ) -> (tracked returned: (IdLease, MetadataVacancy))
        requires
            self.ready(view), self.reset().live(), zero.acquired(self.key().refs, view),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures ids.owns(id, returned.0), returned.1.ready_at(self.key(), view),
            returned.1.returnable(self.key(), view, returned.0.occupation_id(), None),
            returned.0.occupation_id() == self.binding().occupation, returned.0 == self.bit_lease(),
    {
        self.binding().matches_directory(ids, id, &self.registry, ready);
        ids.anchor_agrees(self.bit);
        (self.bit, MetadataVacancy::for_epoch(VacantEpoch { zero, writer: self.writer }))
    }
}

} // verus!
