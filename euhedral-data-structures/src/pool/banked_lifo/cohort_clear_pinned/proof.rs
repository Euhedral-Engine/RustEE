// verus: proven
//! Ownership and retirement evidence for the raw-only Clear callers.

use super::super::custody::DebtSettlementReceipt;
use super::super::encoding::FIRST_EPOCH;
use super::super::trusted::backings::{MemberId, MemberKey, MemberMode, RecordSupport};
use super::super::trusted::epoch_refs::EpochLifetime;
use super::super::trusted::id_model::IdRelease;
use super::super::trusted::inventory::{Revision, bitmap_inventory};
use super::super::trusted::pending::BackedPop;
use super::super::trusted::refs_model::RecordDecrement;
use super::super::trusted::root_records::{ClearedRoot, CohortPin};
use super::super::trusted::tagged_actors::SlotActors;
use super::super::trusted::tags::MarkObservation;
use super::super::trusted::{ActorPhase, BankedReady, SlotActor};
use super::super::{BankedLifo, LifoHead};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PinnedClear<'a> {
    pub tracked actors: SlotActors,
    pub tracked retry: Option<(BackedPop, &'a EpochLifetime)>,
    pub tracked root: ClearedRoot,
    pub tracked settlement: DebtSettlementReceipt,
    pub ghost release: (Option<RecordDecrement>, Option<(IdRelease, ThreadView)>),
    pub tracked vacancy: Option<bitmap_inventory::samples>,
    pub ghost after_clear: ThreadView,
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn pinned_clear_input(
        &self, head: &LifoHead, expected: u64, id: usize, ready: &BankedReady, stamp: &MarkObservation,
        pin: CohortPin, actor: SlotActor, retry: Option<(BackedPop, &EpochLifetime)>, push_slot: Option<u32>,
        link_ns: int, entered: ThreadView,
    ) -> bool {
        &&& pin.sample.is_some()
        &&& pin.pin.is_some() == (id != FIRST_EPOCH)
        &&& pin.idle.is_some() == (id == FIRST_EPOCH)
        &&& pin.pin.is_some() ==> pin.pin.unwrap().units.is_some()
        &&& pin.idle.is_some() ==> {
            let idle = pin.idle.unwrap();
            idle.instance_id() == actor.instance_id() && idle.key() == actor.key() && idle.value().is_none()
        }
        &&& {
            let sample = pin.sample.unwrap();
            let held = RecordSupport { raw: if pin.pin.is_some() { pin.pin.unwrap().units } else { None }, member: None };
            let commit = if sample.debt.is_some() { Some(&sample.debt.unwrap()) } else { None };
            self.clear_input(head, expected, id, ready, stamp, &sample.message, held, commit, actor,
                1, link_ns, entered)
        }
        &&& if retry.is_some() {
            let (pop, lifetime) = retry.unwrap();
            let epoch = lifetime.identity();
            &&& push_slot.is_none()
            &&& actor.value() == ActorPhase::Admitted(pop.0.instance(), MemberId::Pop(pop.0.id()))
            &&& lifetime.seen(entered) && lifetime.idle()
            &&& pop.0.epoch() == epoch && Some(pop.0.instance()) == lifetime.pending_id()
            &&& Some(pop.0.domain()) == lifetime.domain()
            &&& pop.1.instance_id() == self.backing_id()
            &&& pop.1.key() == (MemberKey { epoch, pending: pop.0.instance(), member: MemberId::Pop(pop.0.id()) })
            &&& pop.1.value() == MemberMode::Direct(if lifetime.pin().is_some() {
                Some(lifetime.pin().unwrap().charge_key())
            } else { None })
            &&& epoch.index() == pin.sample.unwrap().message.value().closure.unwrap().epoch.identity.index()
        } else {
            &&& push_slot.is_some()
            &&& actor.value() == ActorPhase::Reserved(push_slot.unwrap())
        }
    }
}

impl PinnedClear<'_> {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, expected: u64, id: usize, pin: CohortPin,
        actor: SlotActor, retry: Option<(BackedPop, &EpochLifetime)>, entered: ThreadView, finished: ThreadView,
    ) -> bool {
        let sample = pin.sample.unwrap();
        let root = sample.message.value();
        let subject = if root.publication.is_some() { Some((root.identity.unwrap(), root.publication.unwrap())) } else { None };
        let commit = if sample.debt.is_some() { Some(&sample.debt.unwrap()) } else { None };
        &&& self.actors.0 == actor && self.retry == retry
        &&& self.retry.is_some() ==> self.retry.unwrap().1.seen(finished)
        &&& self.actors.1.instance_id() == actor.instance_id() && self.actors.1.key() == actor.key()
        &&& self.actors.1.value().is_none()
        &&& id == FIRST_EPOCH ==> Some(self.actors.1) == pin.idle
        &&& finished.contains(self.after_clear) && self.after_clear.contains(entered)
        &&& self.root.entered.contains(self.settlement.finished())
        &&& self.root.witnessed(lifo, head, expected, id, root, self.after_clear)
        &&& self.settlement.for_head(lifo, id, subject, commit, entered, self.after_clear)
        &&& self.settlement.discharged().is_some()
            ==> self.settlement.discharged().unwrap().value().actor() == Some(actor)
        &&& self.release.0.is_some() == (id != FIRST_EPOCH)
        &&& self.vacancy.is_some() == self.release.1.is_some()
        &&& if self.release.0.is_some() {
            let decrement = self.release.0.unwrap();
            &&& subject == Some(decrement.subject)
            &&& decrement.witnessed(lifo.records@[id as int].ref_count(), 1, self.after_clear)
            &&& self.release.1.is_some() == (decrement.before == 1)
            &&& if self.release.1.is_some() {
                let (returned, before_return) = self.release.1.unwrap();
                let sample = self.vacancy.unwrap();
                &&& returned.occupation == decrement.subject.1.binding.occupation
                &&& before_return.contains(decrement.view)
                &&& lifo.free_records.released_at_revision(id, returned, sample, before_return, finished)
                &&& !Revision::of(sample).has_occupation(returned.occupation)
            } else { finished == decrement.view }
        } else {
            &&& self.release.1.is_none()
            &&& finished == self.after_clear
        }
    }
}

} // verus!
