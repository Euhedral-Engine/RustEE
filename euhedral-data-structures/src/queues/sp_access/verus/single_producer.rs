// verus: proven
//! Single-producer credit and paired queue-word authority.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::HeadFloor;
use crate::queues::verus::sp_credit::{published_latest, represents, sees_latest};

verus! {

broadcast use group_view_history;

/// The producer's current logical credit and its physical write stamps.
pub(in crate::queues) ghost struct ProducerPositions {
    pub head: CellId,
    pub window: i64,
    pub bounded: bool,
    pub first: (CellId, nat),
    pub current: Option<(CellId, nat)>,
    pub pending: Option<(CellId, nat)>,
    pub tail_stamp: nat,
    pub epoch_stamp: nat,
    pub tail: int,
    pub epoch: int,
}

/// The sole producer's paired tail and epoch histories.
pub(in crate::queues) tracked struct ProducerTickets {
    pub(in crate::queues::sp_access) tail: AtomicPointsTo<i64>,
    pub(in crate::queues::sp_access) epoch: AtomicPointsTo<i64>,
    pub(in crate::queues::sp_access) ghost positions: ProducerPositions,
}

pub(in crate::queues) type ProducerParts = ((AtomicPointsTo<i64>, AtomicPointsTo<i64>), Ghost<ProducerPositions>);

impl ProducerTickets {
    pub(in crate::queues) closed spec fn from_parts(parts: ProducerParts) -> Self {
        Self { tail: parts.0.0, epoch: parts.0.1, positions: parts.1@ }
    }

    pub(in crate::queues::sp_access) proof fn packed_words(parts: ProducerParts)
        ensures
            Self::from_parts(parts).tail_word() == parts.0.0,
            Self::from_parts(parts).epoch_word() == parts.0.1,
    {}

    pub(in crate::queues) proof fn unpack(tracked parts: ProducerParts) -> (tracked tickets: Self)
        ensures tickets == Self::from_parts(parts),
    {
        let tracked ((tail, epoch), Ghost(positions)) = parts;
        Self { tail, epoch, positions }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: ProducerParts)
        ensures Self::from_parts(parts) == self,
    {
        ((self.tail, self.epoch), Ghost(self.positions))
    }

    pub(in crate::queues) closed spec fn tail_word(self) -> AtomicPointsTo<i64> {
        self.tail
    }

    pub(in crate::queues) closed spec fn epoch_word(self) -> AtomicPointsTo<i64> {
        self.epoch
    }

    pub(in crate::queues) closed spec fn positions(self) -> ProducerPositions {
        self.positions
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        let p = self.positions();
        &&& 0 < p.window
        &&& p.window % 2 == 0
        &&& p.bounded ==> p.current.is_none() && p.pending.is_none()
        &&& p.pending.is_some() ==> p.tail == p.epoch
        &&& p.tail % 2 == 0
        &&& p.epoch % 2 == 0
        &&& 0 <= p.epoch - p.tail <= p.window
        &&& self.tail_word().hist().is_max_timestamp(p.tail_stamp)
        &&& self.epoch_word().hist().is_max_timestamp(p.epoch_stamp)
        &&& represents(self.tail_word().hist().value(p.tail_stamp), p.tail)
        &&& represents(self.epoch_word().hist().value(p.epoch_stamp), p.epoch)
    }

    /// Records the real tail Release while keeping the epoch authority unchanged.
    pub(in crate::queues::sp_access) proof fn record_tail(
        tracked &mut self, prior: Self, before: ThreadView, after: ThreadView,
        wire: i64, count: nat, receipt: StoreData,
    )
        requires
            prior.valid(), prior.visible(before), prior.positions().pending.is_none(),
            old(self).positions() == prior.positions(),
            old(self).epoch_word() == prior.epoch_word(),
            0 < count, prior.positions().tail + 2 * count <= prior.positions().epoch,
            represents(wire, prior.positions().tail + 2 * count),
            receipt.order == Ordering::Release,
            store_release(prior.tail_word(), old(self).tail_word(), before, after,
                wire, receipt.timestamp, receipt.message_view),
        ensures
            final(self).valid(), final(self).visible(after),
            final(self).tail_word() == old(self).tail_word(),
            final(self).epoch_word() == prior.epoch_word(),
            final(self).positions() == (ProducerPositions {
                tail: prior.positions().tail + 2 * count,
                tail_stamp: receipt.timestamp,
                ..prior.positions()
            }),
            prior.positions().tail_stamp < receipt.timestamp,
    {
        published_latest(prior.tail_word(), self.tail, before, after, wire, prior.positions().tail_stamp, receipt);
        self.epoch.get_timestamp_monotonic(after, before);
        self.positions = ProducerPositions {
            tail: prior.positions().tail + 2 * count,
            tail_stamp: receipt.timestamp,
            ..prior.positions()
        };
    }

    pub(in crate::queues) open spec fn active(self) -> (CellId, nat) {
        match self.positions().current {
            Some(activation) => activation,
            None => self.positions().first,
        }
    }

    pub(in crate::queues) open spec fn ready_to_stage(self, start: int) -> bool {
        let p = self.positions();
        &&& self.valid()
        &&& !p.bounded
        &&& p.pending.is_none()
        &&& p.tail == p.epoch == start
    }

    pub(in crate::queues) open spec fn staged(self, prior: Self, activation: (CellId, nat)) -> bool {
        &&& self.valid()
        &&& self.tail_word() == prior.tail_word()
        &&& self.epoch_word() == prior.epoch_word()
        &&& self.positions() == (ProducerPositions { pending: Some(activation), ..prior.positions() })
    }

    pub(in crate::queues) open spec fn visible(self, seen: ThreadView) -> bool {
        &&& sees_latest(self.tail_word(), seen, self.positions().tail_stamp)
        &&& sees_latest(self.epoch_word(), seen, self.positions().epoch_stamp)
    }

    /// The latest tail and epoch writes stay visible as the thread's view grows.
    pub(in crate::queues) proof fn visible_later(self, earlier: ThreadView, later: ThreadView)
        requires self.visible(earlier), later.contains(earlier),
        ensures self.visible(later),
    {
        self.tail_word().get_timestamp_monotonic(later, earlier);
        self.epoch_word().get_timestamp_monotonic(later, earlier);
    }
}

pub(in crate::queues) ghost struct CreditRenewal {
    pub sampled: i64,
    pub read: LoadData,
    pub floor: HeadFloor,
    pub epoch_write: Option<StoreData>,
}

pub(in crate::queues::sp_access) broadcast proof fn ticket_fields(value: ProducerTickets)
    ensures
        #![trigger value.tail_word()]
        #![trigger value.epoch_word()]
        #![trigger value.positions()]
        value.tail_word() == value.tail,
        value.epoch_word() == value.epoch,
        value.positions() == value.positions,
{
}

} // verus!
