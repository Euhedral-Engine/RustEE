// verus: proven
//! Bounded activation receives the original queue-word and slot permissions.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod handles;
pub(in crate::queues) mod physical;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use handles::{
    BoundedActors, BoundedHandleStart, bounded_slot_namespace, initial_producer_state,
};

use super::{Config, FirstChunkSlots, QueueWord};
use crate::queues::chunk::SlotStorage;
use crate::queues::sp_access::verus::{EntryCache, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[allow(dead_code, reason = "the queue-word permissions are erased from the native constructor")]
pub(in crate::queues) tracked struct InitialQueueWords {
    pub(super) tracked producer: ProducerTickets,
    pub(super) tracked head: HeadRight,
    pub(super) tracked entry: EntryCache,
    pub(super) tracked seen: ViewSeen,
}

impl InitialQueueWords {
    pub(super) open spec fn matches(
        &self, config: Config, tail: QueueWord, head: QueueWord, epoch: QueueWord,
    ) -> bool {
        &&& self.producer.valid()
        &&& self.head.valid()
        &&& self.head.word().loc() == head.loc()
        &&& self.head.positions()[self.head.tip()] == 0
        &&& crate::queues::verus::sp_credit::sees_latest(self.head.word(), self.seen@, self.head.tip())
        &&& self.producer.tail_word().loc() == tail.loc()
        &&& self.producer.epoch_word().loc() == epoch.loc()
        &&& self.producer.positions().head == head.loc()
        &&& self.producer.positions().bounded == config.bounded_mode()
        &&& self.producer.positions().window == config.credit_window()
        &&& self.producer.positions().tail == 0
        &&& self.producer.positions().epoch == config.credit_window() as int
        &&& self.producer.visible(self.seen@)
        &&& self.entry.current_for(self.producer)
        &&& self.entry.entered(self.head)
        &&& self.entry.start() == 0
        &&& self.entry.floor() == Some(self.entry.origin())
        &&& self.entry.origin().position == 0
        &&& covers_head_message(self.head, self.entry.origin())
        &&& self.seen@.contains(self.entry.origin().seen)
    }
}

/// The original activation permissions for one bounded queue.
#[allow(dead_code, reason = "bounded activation is erased from the native constructor")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct BoundedStart<T, S: SlotStorage<T>> {
    pub(super) tracked slots: FirstChunkSlots<T, S>,
    pub(super) tracked words: InitialQueueWords,
    pub(super) tracked allocation_seen: ViewSeen,
}

impl<T, S: SlotStorage<T>> BoundedStart<T, S> {
    pub(in crate::queues) closed spec fn binding(&self) -> super::FirstChunkBinding<T, S> {
        self.slots.0@
    }

    pub(in crate::queues) closed spec fn entry_cache(&self) -> EntryCache { self.words.entry }

    pub(super) proof fn entry_is_original(&self)
        ensures self.entry_cache() == self.words.entry, self.binding() == self.slots.0@,
    {}
}


} // verus!
