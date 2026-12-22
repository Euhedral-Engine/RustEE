// verus: proven
//! Initial queue-word and slot permissions for Core activation.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod handles;
pub(in crate::queues) mod physical;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use handles::{
    BoundedActors, BoundedHandleStart, bounded_slot_namespace, initial_producer_state,
};

use super::{Config, Core, FirstChunkSlots, QueueWord};
use crate::queues::chunk::SlotStorage;
use crate::queues::core::storage::PointsTo;
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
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
    pub(in crate::queues) closed spec fn snapshot(self) -> (ProducerTickets, HeadRight, EntryCache, ThreadView) {
        (self.producer, self.head, self.entry, self.seen@)
    }

    pub(super) proof fn expose_snapshot(&self)
        ensures self.snapshot() == (self.producer, self.head, self.entry, self.seen@),
    {}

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

pub(in crate::queues) open spec fn initial_entry_matches<T, S: SlotStorage<T>>(
    core: Core<T, S>, words: InitialQueueWords, entry: (EntryRight, PointsTo<bool>),
) -> bool {
    let (right, waiting) = entry;
    &&& waiting.id() == core.entry_cache_id()
    &&& *waiting.value() == false
    &&& right.valid()
    &&& right.owner() == Some(core.head_counter().loc())
    &&& right.initial_entered()
    &&& right.entry().is_none()
    &&& right.start() == 0
    &&& right.activation() == words.snapshot().0.active()
    &&& words.snapshot().3.contains(right.reset_seen())
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn has_growing_start_words(&self, words: InitialQueueWords) -> bool {
        &&& !self.configuration().bounded_mode()
        &&& words.matches(self.configuration(), self.tail_counter(), self.head_counter(), self.epoch_counter())
        &&& words.producer.positions().window == 2 * (self.ring_layout().slots() as int - 1)
    }

    pub(super) proof fn bind_growing_start_words(&self, words: InitialQueueWords)
        requires
            !self.configuration().bounded_mode(),
            words.matches(self.configuration(), self.tail_counter(), self.head_counter(), self.epoch_counter()),
            self.configuration().credit_window() == 2 * (self.ring_layout().slots() as int - 1),
        ensures self.has_growing_start_words(words),
    {}

    pub(in crate::queues) proof fn into_growing_start_words(
        &self, tracked words: InitialQueueWords,
    ) -> (tracked parts: (ProducerTickets, HeadRight, EntryCache, ViewSeen))
        requires self.has_growing_start_words(words),
        ensures
            (parts.0, parts.1, parts.2, parts.3@) == words.snapshot(),
            parts.0.valid(), parts.0.visible(parts.3@),
            parts.0.tail_word().loc() == self.tail_counter().loc(),
            parts.0.epoch_word().loc() == self.epoch_counter().loc(),
            parts.0.positions().head == self.head_counter().loc(),
            !parts.0.positions().bounded, parts.0.positions().tail == 0,
            parts.0.positions().epoch == parts.0.positions().window,
            parts.0.positions().window == 2 * (self.ring_layout().slots() as int - 1),
            parts.1.valid(), parts.1.word().loc() == self.head_counter().loc(),
            parts.1.positions()[parts.1.tip()] == 0,
            parts.2.current_for(parts.0), parts.2.entered(parts.1),
            parts.2.origin().position == 0, parts.3@.contains(parts.2.origin().seen),
    {
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        (producer, head, entry, seen)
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
