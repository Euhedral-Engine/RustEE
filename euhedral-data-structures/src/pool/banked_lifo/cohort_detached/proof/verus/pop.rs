// verus: proven
//! Physical cursor removal and disposition of a detached pop's backing.

use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
use crate::pool::banked_lifo::epoch::Epoch;
use crate::pool::banked_lifo::trusted::backings::{MemberMode, ReleasedBacking, released_for};
use crate::pool::banked_lifo::trusted::chain::owns_write;
use crate::pool::banked_lifo::trusted::epoch_word::{CursorObservation, EpochAccess};
use crate::pool::banked_lifo::trusted::link_model::{LinkOwner, SeenLink};
use crate::pool::banked_lifo::trusted::pending::{BackedPop, PendingSuffix};
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, load_relaxed, update_success};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn detached_epoch<'a>(
        &'a self, head: &'a LifoHead, id: usize,
    ) -> &'a Epoch {
        if id == FIRST_EPOCH { &head.initial_epoch } else { &self.epochs@[id as int] }
    }
}

pub(in crate::pool::banked_lifo) ghost struct CursorStep {
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub returned: ThreadView,
}

impl CursorStep {
    pub(in crate::pool::banked_lifo) open spec fn updated(
        self, epoch: &Epoch, from: u64, to: u64, order: core::sync::atomic::Ordering,
    ) -> bool {
        &&& self.before.loc() == epoch.cursor_loc() && self.after.loc() == epoch.cursor_loc()
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& self.event.success_order == order
        &&& update_success(self.before, self.after, self.entered, self.returned, from, to, order, self.event)
    }
}

pub(in crate::pool::banked_lifo) tracked struct DetachedPop {
    pub tracked owner: LinkOwner,
    pub tracked backing: ReleasedBacking,
    pub tracked suffix: Option<PendingSuffix>,
    pub ghost initial: CursorStep,
    pub ghost sample: CursorObservation,
    pub tracked observed: CursorObservation,
    pub ghost successor: SeenLink,
    pub ghost read_view: ThreadView,
    pub ghost compare: CursorStep,
    pub ghost next: u64,
    pub ghost retries: nat,
}

impl DetachedPop {
    pub(in crate::pool::banked_lifo) open spec fn sampled(
        step: CursorStep, sample: CursorObservation, epoch: &Epoch, access: EpochAccess,
    ) -> bool {
        &&& step.updated(epoch, sample.word, sample.word, Acquire)
        &&& step.event.failure_order.is_none() && step.event.weak.is_none()
        &&& sample.point == step.after && sample.at() == step.event.load_timestamp + 1
        &&& sample.ready(epoch, access, step.returned)
    }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, epoch: &Epoch, access: EpochAccess, pop: BackedPop, slot: u32,
        invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let directory = pop.0.domain().0;
        let update = self.compare;
        let read = self.successor;
        &&& Self::sampled(self.initial, self.sample, epoch, access)
        &&& self.initial.entered == invoked && self.read_view.contains(self.initial.returned)
        &&& update.entered.contains(self.read_view) && update.returned == returned
        &&& self.observed.ready(epoch, access, self.read_view)
        &&& self.sample.at() <= self.observed.at() && self.retries + self.observed.rank() <= self.sample.rank()
        &&& slot == self.observed.word as u32 && slot < pop.0.domain().1
        &&& self.observed.binding.instance_id() == pop.0.instance()
        &&& self.observed.binding.value().directory == directory
        &&& self.suffix.is_some() == ((self.observed.word >> 32) as u32 > 0)
        &&& self.suffix.is_some() ==> self.suffix.unwrap().instance_id() == self.observed.binding.instance_id()
        &&& update.updated(epoch, self.observed.word, self.next, AcqRel)
        &&& update.event.failure_order == Some(Acquire) && update.event.weak == Some(false)
        &&& update.before.hist().contains_timestamp(self.observed.at())
        &&& update.before.hist().value(self.observed.at()) == self.observed.word
        &&& self.observed.at() <= update.event.load_timestamp
        &&& directory.dom().contains(slot as nat)
        &&& read.point.loc() == directory[slot as nat].0
        &&& read.receipt.instance_id() == directory[slot as nat].1
        &&& read.witnessed() && read.load.order == Relaxed
        &&& load_relaxed(read.point, self.read_view, update.entered, self.next as u32,
            read.load.timestamp, read.load.message_view)
        &&& (self.next >> 32) as u32 == (self.observed.word >> 32) as u32
        &&& owns_write(directory, slot as nat, self.owner, returned)
        &&& self.owner.attached_to(self.observed.binding.value().attachment, slot as nat,
            self.observed.binding.value().ordinal, returned)
        &&& self.owner.write.value().at == read.load.timestamp
        &&& self.owner.write.value().successor == self.next as u32
        &&& released_for(self.backing, pop.1)
        &&& self.backing.0.is_none()
        &&& match access {
            EpochAccess::Permanent => self.backing.1.is_none(),
            EpochAccess::Counted(lease) => self.backing.1.is_some()
                && lease.matching_permit(self.backing.1.unwrap())
                && self.backing.1.unwrap().value() == crate::pool::banked_lifo::trusted::backings::ChargeRole::Idle,
            EpochAccess::Record(..) | EpochAccess::DrainRecord { .. } => false,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn direct(
        access: EpochAccess, pop: BackedPop, permanent: bool,
    ) -> bool {
        match access {
            EpochAccess::Permanent => permanent && pop.1.value() == MemberMode::Direct(None),
            EpochAccess::Counted(lease) => !permanent && lease.permit.is_none()
                && lease.backing == pop.1.instance_id()
                && pop.1.value() == MemberMode::Direct(Some(lease.charge_key())),
            EpochAccess::Record(..) | EpochAccess::DrainRecord { .. } => false,
        }
    }
}

} // verus!
