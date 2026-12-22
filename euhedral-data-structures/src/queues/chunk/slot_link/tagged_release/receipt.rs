// verus: proven
//! Exact history and view of a completed bounded tagged publication.

use crate::queues::chunk::tagged_payload::physical::PublicationParts;
use crate::queues::chunk::{EMPTY, FULL, TaggedSlot};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, store_release};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::queues::chunk) ghost struct TaggedCommit<T> {
    pub message: FrontMessage<u8>,
    pub payload: PublicationParts<T>,
    pub before: AtomicPointsTo<u8>,
    pub after: AtomicPointsTo<u8>,
    pub empty: nat,
    pub seen_before: ThreadView,
    pub release: StoreData,
}

impl<T> TaggedCommit<T> {
    pub(in crate::queues::chunk) open spec fn appends(
        self, slot: &TaggedSlot<T>, value: T, start: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.before.loc() == slot.bounded_word()
        &&& self.after.loc() == slot.bounded_word()
        &&& self.before.hist().get_value(self.empty) == Some(EMPTY)
        &&& sees_latest(self.before, self.seen_before, self.empty)
        &&& self.empty < self.release.timestamp
        &&& self.release.order == Ordering::Release
        &&& self.message == (FrontMessage {
            word: FULL, stamp: self.release.timestamp, message: self.release.message_view,
        })
        &&& self.payload.1@ == (self.release, slot.bounded_word())
        &&& self.payload.0.value().is_init()
        &&& self.payload.0.value().value() == value
        &&& self.seen_before.contains(start)
        &&& self.seen_before.contains(self.payload.0.thread_view())
        &&& sees_latest(self.after, after, self.release.timestamp)
        &&& store_release(self.before, self.after, self.seen_before, after,
            FULL, self.release.timestamp, self.release.message_view)
    }
}

} // verus!
