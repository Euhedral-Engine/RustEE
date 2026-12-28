// verus: proven
//! Physical publication and custody receipts for a detached suffix.

use crate::pool::banked_lifo::epoch::{CursorObservation, Epoch};
use crate::pool::banked_lifo::trusted::backings::{ReleasedBacking, released_for};
use crate::pool::banked_lifo::trusted::chain::{OwnedChain, top};
use crate::pool::banked_lifo::trusted::epoch_word::EpochAccess;
use crate::pool::banked_lifo::trusted::pending::{BackedDrain, PendingSuffix};
use crate::pool::banked_lifo::word::INIT;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, update_fail, update_success};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

mod finish;
mod pop;
pub(in crate::pool::banked_lifo) use finish::DetachedCheckout;
pub(in crate::pool::banked_lifo) use pop::{CursorStep, DetachedPop};

verus! {

pub(in crate::pool::banked_lifo) ghost struct SuffixUpdate {
    pub before: AtomicPointsTo<u32>,
    pub after: AtomicPointsTo<u32>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub exchanged: Option<bool>,
}

pub(in crate::pool::banked_lifo) tracked struct InstalledSuffix {
    pub tracked notice: PendingSuffix,
    pub tracked chain: Option<OwnedChain>,
    pub tracked released: Option<ReleasedBacking>,
    pub ghost update: SuffixUpdate,
}

impl InstalledSuffix {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, epoch: &Epoch, access: EpochAccess, cursor: CursorObservation, drain: Option<BackedDrain>,
        first: u32, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let update = self.update;
        let event = update.event;
        let (installed_at, slot) = self.notice.value();
        &&& first == slot && first < cursor.binding.value().limit
        &&& self.notice.instance_id() == cursor.binding.instance_id()
        &&& epoch.access_reset(access).suffix.last < installed_at
        &&& update.after.hist().contains_timestamp(installed_at)
        &&& update.after.hist().value(installed_at) == first
        &&& update.entered.contains(invoked) && returned.contains(update.entered)
        &&& update.before.loc() == epoch.suffix_loc() && update.after.loc() == epoch.suffix_loc()
        &&& match update.exchanged {
            Some(true) => {
                &&& event.success_order == AcqRel && event.failure_order == Some(Acquire)
                &&& event.weak == Some(false)
                &&& update.before.hist().is_max_timestamp(event.load_timestamp)
                &&& update.after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& installed_at == event.load_timestamp + 1
                &&& update_success(update.before, update.after, update.entered, returned, INIT, first, AcqRel, event)
            },
            Some(false) => {
                &&& event.success_order == AcqRel && event.failure_order == Some(Acquire)
                &&& event.weak == Some(false)
                &&& update.before == update.after
                &&& installed_at <= event.load_timestamp
                &&& update_fail(update.before, update.after, update.entered, returned, first, Acquire, event)
            },
            None => {
                let order = event.success_order;
                &&& order == Acquire || order == AcqRel
                &&& event.failure_order.is_none() && event.weak.is_none()
                &&& update.before.hist().is_max_timestamp(event.load_timestamp)
                &&& update.after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& installed_at <= event.load_timestamp
                &&& update_success(update.before, update.after, update.entered, returned, first, first | 0, order, event)
            },
        }
        &&& self.chain.is_some() == drain.is_some()
        &&& self.released.is_some() == drain.is_some()
        &&& drain.is_some() ==> {
            let chain = self.chain.unwrap();
            &&& top(chain.order) == first
            &&& chain.order == drain.unwrap().0.order()
            &&& chain.order.len() == drain.unwrap().0.cut()
            &&& chain.order.len() == cursor.binding.value().cut
            &&& chain.valid(cursor.binding.value().directory, returned)
            &&& chain.attached(cursor.binding.value().attachment, cursor.binding.value().ordinal, returned)
            &&& released_for(self.released.unwrap(), drain.unwrap().1)
        }
    }
}

} // verus!
