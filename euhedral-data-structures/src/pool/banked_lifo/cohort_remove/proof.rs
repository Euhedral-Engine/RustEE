// verus: proven
//! Proof state carried across cohort pop admission, retry, and detached fallback.

use super::super::dispatch::SlotCustody;
use super::super::encoding::FIRST_EPOCH;
use super::super::epoch::Epoch;
use super::super::trusted::backings::{MemberId, MemberKey, MemberMode};
use super::super::trusted::epoch_refs::EpochLifetime;
use super::super::trusted::epoch_word::EpochAccess;
use super::super::trusted::pending::BackedPop;
use super::super::trusted::root_records::CohortSample;
use super::super::trusted::slot_actors::DirectRight;
use super::super::trusted::tagged_actors::SlotActors;
use super::super::trusted::{ActorPhase, CohortRoots};
use super::super::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(super) tracked struct RetainedPop<'a> {
    pub tracked lifetime: EpochLifetime,
    pub tracked pop: BackedPop,
    pub tracked actors: SlotActors,
    pub tracked direct: Option<DirectRight>,
    pub tracked floor: CohortRoots::messages,
    pub tracked epoch_cell: Option<&'a Epoch>,
}

impl<'a> RetainedPop<'a> {
    pub(super) open spec fn valid(
        self, lifo: &BankedLifo, head: &LifoHead, epoch_id: usize, view: ThreadView,
    ) -> bool {
        let epoch = lifo.detached_epoch(head, epoch_id);
        let reset = self.lifetime.reset();
        let selected = self.floor.value().rooted_epoch(head.fast.tagged.inline_registration());
        &&& self.epoch_cell.is_some() == (epoch_id != FIRST_EPOCH)
        &&& self.epoch_cell.is_some() ==> *self.epoch_cell.unwrap() == lifo.epochs@[epoch_id as int]
        &&& self.lifetime.seen(view)
        &&& lifo.epoch_at(epoch_id, self.lifetime.identity())
        &&& self.pop.0.epoch() == self.lifetime.identity()
        &&& self.lifetime.identity().key == epoch.key()
        &&& Some(self.pop.0.instance()) == self.lifetime.pending_id()
        &&& Some(self.pop.0.domain()) == self.lifetime.domain()
        &&& self.pop.0.domain() == (lifo.link_directory(), lifo.capacity())
        &&& reset.cursor.point.loc() == epoch.cursor_loc()
        &&& epoch_id == FIRST_EPOCH ==> epoch.initial_seen(view)
            && reset == epoch.access_reset(EpochAccess::Permanent)
        &&& self.pop.1.instance_id() == lifo.backing_id()
        &&& self.pop.1.key() == (MemberKey {
            epoch: self.pop.0.epoch(), pending: self.pop.0.instance(),
            member: MemberId::Pop(self.pop.0.id()),
        })
        &&& if epoch_id == FIRST_EPOCH {
            &&& self.lifetime.backing().is_none()
            &&& self.pop.1.value() == MemberMode::Direct(None)
        } else {
            &&& self.lifetime.pin().is_some()
            &&& self.lifetime.pin().unwrap().permit.is_none()
            &&& self.lifetime.backing() == Some(lifo.backing_id())
            &&& self.pop.1.value() == MemberMode::Direct(Some(self.lifetime.pin().unwrap().charge_key()))
        }
        &&& self.direct.is_some() == (epoch_id == FIRST_EPOCH)
        &&& self.direct.is_some() ==> {
            let right = self.direct.unwrap();
            &&& right.instance_id() == lifo.slot_actor_id()
            &&& right.element() == self.actors.0.key()
        }
        &&& epoch_id != FIRST_EPOCH ==>
            self.lifetime.charge() == Some(2 * lifo.capacity() + self.actors.0.key())
        &&& self.actors.0.key() < lifo.capacity()
        &&& self.actors.0.instance_id() == lifo.slot_actor_id()
        &&& self.actors.0.value() == ActorPhase::Direct(self.pop.1.key())
        &&& self.actors.1.instance_id() == lifo.slot_actor_id()
        &&& self.actors.1.key() == self.actors.0.key()
        &&& self.actors.1.value().is_none()
        &&& self.floor.instance_id() == head.fast.tagged.record_log_id()
        &&& selected.is_some()
        &&& selected.unwrap().identity == self.lifetime.identity()
        &&& selected.unwrap().pending == self.pop.0.instance()
        &&& selected.unwrap().domain == self.pop.0.domain()
        &&& selected.unwrap().cursor_point == reset.cursor.point
        &&& selected.unwrap().reset_at == reset.cursor.last
    }

    pub(super) open spec fn cursor_visible(self, view: ThreadView) -> bool {
        let reset = self.lifetime.reset();
        &&& reset.cursor.point.get_timestamp(view).is_some()
        &&& reset.cursor.point.get_timestamp(view).unwrap() > reset.cursor.last
    }
}

pub(in crate::pool::banked_lifo) tracked struct CohortEmptySample {
    pub tracked sample: CohortSample,
    pub ghost id: usize,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl CohortEmptySample {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, min_view: ThreadView, max_view: ThreadView,
    ) -> bool {
        let sample = self.sample;
        let word = sample.message.value().word;
        &&& self.entered.contains(min_view)
        &&& self.exited.contains(self.entered)
        &&& max_view.contains(self.exited)
        &&& sample.before.loc() == head.fast.tagged.cohort_loc()
        &&& sample.after.loc() == head.fast.tagged.cohort_loc()
        &&& sample.message.instance_id() == head.fast.tagged.record_log_id()
        &&& sample.stored.instance_id() == head.fast.tagged.record_log_id()
        &&& sample.message.key() == sample.event.load_timestamp
        &&& sample.stored.key() == sample.event.load_timestamp + 1
        &&& sample.stored.value().word == word
        &&& sample.before.hist().is_max_timestamp(sample.event.load_timestamp)
        &&& sample.after.hist().is_max_timestamp(sample.event.load_timestamp + 1)
        &&& sample.event.success_order == Ordering::Acquire
        &&& sample.event.failure_order.is_none()
        &&& sample.event.weak.is_none()
        &&& update_success(
            sample.before, sample.after, self.entered, self.exited,
            word, word, Ordering::Acquire, sample.event,
        )
        &&& lifo.encoding.valid(0, self.id)
        &&& word == lifo.encoding.word(0, self.id)
    }
}

pub(super) tracked struct AdmitOutcome<'a> {
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked removed: Option<SlotCustody>,
    pub tracked retained: Option<RetainedPop<'a>>,
}

pub(super) tracked struct RetryOutcome<'a> {
    pub tracked removed: Option<SlotCustody>,
    pub tracked retained: Option<RetainedPop<'a>>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortPop {
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked custody: Option<SlotCustody>,
}

} // verus!
