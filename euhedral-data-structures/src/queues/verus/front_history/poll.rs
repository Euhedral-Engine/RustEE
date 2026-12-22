// verus: proven
//! Native bounded poll receipts carried across the consumer boundary.

use super::FrontRead;
use crate::queues::sp_access::verus::{HeadRight, HeadSample};
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_relaxed, store_relaxed, store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::wrapping::i64_specs::wrapping_add;

verus! {

pub(in crate::queues) ghost struct PollReceipt<P, V, R> {
    pub front: FrontRead<V>,
    pub consumed: Option<PollHit<P, V, R>>,
}

pub(in crate::queues) ghost struct PollHit<P, V, R> {
    pub publication: P,
    pub reload: R,
    pub clear: SlotClear<V>,
    pub head: HeadRelease,
}

pub(in crate::queues) ghost struct SlotClear<V> {
    pub prior: AtomicPointsTo<V>,
    pub emptied: AtomicPointsTo<V>,
    pub before: ThreadView,
    pub after: ThreadView,
    pub write: StoreData,
}

impl<V> SlotClear<V> {
    pub(in crate::queues) open spec fn empties(self, front: FrontRead<V>, vacancy: V) -> bool {
        &&& self.prior == front.point
        &&& self.emptied.loc() == self.prior.loc()
        &&& self.before.contains(front.after)
        &&& self.after.contains(self.before)
        &&& self.write.order == Ordering::Relaxed
        &&& front.read.timestamp < self.write.timestamp
        &&& sees_latest(self.emptied, self.after, self.write.timestamp)
        &&& store_relaxed(self.prior, self.emptied, self.before, self.after,
            vacancy, self.write.timestamp, self.write.message_view)
    }
}

pub(in crate::queues) ghost struct CompactReload {
    pub point: AtomicPointsTo<*mut u8>,
    pub word: *mut u8,
    pub before: ThreadView,
    pub after: ThreadView,
    pub read: LoadData,
}

impl CompactReload {
    pub(in crate::queues) open spec fn rereads(self, front: FrontRead<*mut u8>) -> bool {
        &&& self.point == front.point &&& self.word == front.word
        &&& self.before == front.after
        &&& self.read.order == Ordering::Relaxed
        &&& self.read.timestamp == front.read.timestamp
        &&& self.read.message_view == front.read.message_view
        &&& load_relaxed(self.point, self.before, self.after, self.word,
            self.read.timestamp, self.read.message_view)
    }
}

pub(in crate::queues) ghost struct HeadRelease {
    pub prior: HeadRight,
    pub published: HeadRight,
    pub word: i64,
    pub before: ThreadView,
    pub after: ThreadView,
    pub write: StoreData,
}

impl HeadRelease {
    pub(in crate::queues) open spec fn advances(self, sample: HeadSample, cleared: ThreadView, after: ThreadView) -> bool {
        &&& self.prior.valid() &&& self.published.valid()
        &&& self.prior.word().loc() == sample.head.word().loc()
        &&& self.published.word().loc() == sample.head.word().loc()
        &&& self.before == cleared &&& self.after == after
        &&& self.word == wrapping_add(sample.word, 2)
        &&& sees_latest(self.prior.word(), cleared, self.prior.tip())
        &&& sees_latest(self.published.word(), after, self.published.tip())
        &&& self.prior.positions()[self.prior.tip()] == 2 * sample.ticket
        &&& self.published.positions()[self.published.tip()] == 2 * (sample.ticket + 1)
        &&& self.published.positions() == self.prior.positions().insert(
            self.write.timestamp, 2 * (sample.ticket + 1))
        &&& self.write.order == Ordering::Release
        &&& self.prior.tip() < self.write.timestamp == self.published.tip()
        &&& self.write.message_view.contains(cleared)
        &&& store_release(self.prior.word(), self.published.word(), cleared, after,
            self.word, self.write.timestamp, self.write.message_view)
    }
}

} // verus!
