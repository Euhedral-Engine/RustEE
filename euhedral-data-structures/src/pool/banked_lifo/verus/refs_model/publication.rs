// verus: proven
//! Record generation publication and exclusive lease receipts.

use super::super::super::epoch::EpochRetirement;
use super::super::super::free_ids::FreeIds;
use super::super::super::references::ReferenceCount;
use super::super::IdStart;
use super::super::UniqueElementToken;
use super::super::backings::ChargeTicket;
use super::super::epoch_charges::epoch_charges;
use super::super::epoch_refs::{EpochIdentity, EpochLifetime};
use super::super::epoch_word::EpochReset;
use super::super::id_model::IdLease;
use super::super::inventory::bitmap_inventory;
use super::super::metadata::{MetadataBinding, MetadataKey};
use super::super::record_fields::{FieldState, FieldWriter, VacantRecord};
use super::{ZeroReferenceCount, ref_model};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_multiset_axioms, group_view_history, group_thread_view_axioms};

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

    pub(in crate::pool::banked_lifo) proof fn borrow_census(
        tracked &self,
    ) -> (tracked census: &bitmap_inventory::census)
        requires self.registered(),
        ensures
            census.instance_id() == self.binding().occupation.inventory,
            census.key() == self.binding().occupation.index,
            census.value() == self.binding().occupation.birth,
    {
        &self.token.census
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

} // verus!
