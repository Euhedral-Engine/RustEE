// verus: proven
//! Reserved push authority and predecessor evidence before proposal allocation.

use super::super::super::BankedLifo;
use super::super::super::custody::DebtSettlementReceipt;
use super::super::super::encoding::FIRST_EPOCH;
use super::super::super::references::ReferenceCount;
use super::super::super::trusted::backings::RecordSupport;
use super::super::super::trusted::root_records::{CohortPin, CohortSample};
use super::super::super::trusted::{ActorPhase, BankedReady, RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct ExtensionSettlement<'a> {
    pub tracked observed: CohortSample,
    pub tracked support: RecordSupport,
    pub tracked count: Option<&'a ReferenceCount>,
    pub tracked actor: SlotActor,
    pub tracked idle: Option<RawActorRight>,
    pub tracked payment: DebtSettlementReceipt,
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn extension_settlement_input(
        &self, id: usize, ready: &BankedReady, pin: CohortPin, actor: SlotActor, slot: u32,
        available: u32, entered: ThreadView,
    ) -> bool {
        &&& self.epoch_storage_started(*ready) && self.free_records.started(ready.record_registration().0)
        &&& 0 < available < self.capacity() && self.encoding.valid(available, id)
        &&& id != self.encoding.empty_id()
        &&& actor.instance_id() == self.slot_actor_id() && actor.value() == ActorPhase::Reserved(slot)
        &&& pin.sample.is_some()
        &&& pin.pin.is_some() == (id != FIRST_EPOCH) && pin.idle.is_some() == (id == FIRST_EPOCH)
        &&& pin.idle.is_some() ==> {
            let idle = pin.idle.unwrap();
            idle.instance_id() == actor.instance_id() && idle.key() == actor.key() && idle.value().is_none()
        }
        &&& {
            let observed = pin.sample.unwrap();
            let root = observed.message.value();
            let units = if pin.pin.is_some() { pin.pin.unwrap().units } else { None };
            let source = RecordSupport { raw: units, member: None };
            let commit = if observed.debt.is_some() { Some(&observed.debt.unwrap()) } else { None };
            &&& root.describes(self.encoding, self.free_records.start_id(), (available, id))
            &&& self.debt_settlement_input(id, source, 1, commit, entered)
            &&& pin.pin.is_some() ==> {
                let live = pin.pin.unwrap();
                let source = units.unwrap();
                &&& units.is_some() && live.count == self.records@[id as int].ref_count()
                &&& source.raw_actor() == Some(actor.key())
                &&& root.publication == Some(source.publication.value())
                &&& root.identity == Some((source.publication.instance_id(), source.birth))
            }
        }
    }
}

impl ExtensionSettlement<'_> {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, id: usize, pin: CohortPin, actor: SlotActor,
        entered: ThreadView, finished: ThreadView,
    ) -> bool {
        let root = self.observed.message.value();
        let subject = if root.publication.is_some() {
            Some((root.identity.unwrap(), root.publication.unwrap()))
        } else { None };
        let commit = if self.observed.debt.is_some() { Some(&self.observed.debt.unwrap()) } else { None };
        &&& finished.contains(entered) && self.payment.finished() == finished
        &&& Some(self.observed) == pin.sample && self.actor == actor && self.idle == pin.idle
        &&& self.support.member.is_none() && self.support.for_registry(lifo.backing_id())
        &&& self.support.raw.is_some() == (id != FIRST_EPOCH)
        &&& self.count.is_some() == (id != FIRST_EPOCH)
        &&& self.support.raw.is_some() ==> {
            let old = pin.pin.unwrap().units.unwrap();
            let held = self.support.raw.unwrap();
            &&& self.count.unwrap() == pin.pin.unwrap().count
            &&& self.count.unwrap() == lifo.records@[id as int].ref_count()
            &&& held.acquired(self.count.unwrap(), finished, 1)
            &&& held.raw_actor() == Some(actor.key())
            &&& held.publication == old.publication && held.birth == old.birth
        }
        &&& self.payment.for_head(lifo, id, subject, commit, entered, finished)
        &&& self.payment.discharged().is_some()
            ==> self.payment.discharged().unwrap().value().actor() == Some(actor)
    }
}

} // verus!
