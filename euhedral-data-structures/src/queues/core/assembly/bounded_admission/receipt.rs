// verus: proven
//! Exact credit observations and their effect on the bounded writer.

use super::BoundedActors;
use super::{Core, SlotStorage};
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::{CreditRenewal, EntryCache, HeadRight, ProducerPositions};
use crate::queues::verus::bounded_physical::live::WriterProgress;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::sp_credit::represents;
use euhedral_weak_memory::atomic_weak::{LoadData, load_acquire, load_relaxed, store_relaxed};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {

pub(in crate::queues) open spec fn bounded_offer_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, actors: BoundedActors<T, S>, role: RoleRight, seen: ThreadView,
) -> bool {
    &&& core.active_bounded_writer(actors)
    &&& bounded_writer_ready(core, actors, role, seen)
}

pub(in crate::queues) open spec fn bounded_writer_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, actors: BoundedActors<T, S>, role: RoleRight, seen: ThreadView,
) -> bool {
    &&& core.bounded_writer_activation(actors)
    &&& role.matches(&core.role_fields().producer_flag())
    &&& seen.contains(role.required_view())
    &&& seen.contains(actors.writer@.seen)
    &&& seen.contains(actors.allocation_seen@)
    &&& seen.contains(actors.slots_seen@)
}

pub(in crate::queues) open spec fn same_bounded_activation<T, S: SlotStorage<T>>(
    prior: BoundedActors<T, S>, after: BoundedActors<T, S>,
) -> bool {
    &&& after.binding == prior.binding &&& after.key == prior.key
    &&& after.initial_head == prior.initial_head &&& after.reader == prior.reader
    &&& after.allocation_seen == prior.allocation_seen
    &&& after.slots_seen == prior.slots_seen &&& after.words_seen == prior.words_seen
    &&& after.writer.id() == prior.writer.id()
    &&& after.entry.owner() == prior.entry.owner() &&& after.entry.marker() == prior.entry.marker()
    &&& after.entry.floor() == prior.entry.floor() &&& after.entry.start() == prior.entry.start()
}

#[allow(dead_code, reason = "the offer admission receipt is erased")]
pub(in crate::queues) ghost struct BoundedAdmission {
    pub wire_tail: i64,
    pub tail: LoadData,
    pub epoch: LoadData,
    pub before: ThreadView,
    pub between: ThreadView,
    pub sampled: ThreadView,
    pub after: ThreadView,
    pub renewal: Option<(HeadRight, CreditRenewal, Option<i64>)>,
    pub writer: WriterProgress,
    pub entry: EntryCache,
}

impl BoundedAdmission {
    pub(in crate::queues) open spec fn has_credit(self) -> bool {
        self.writer.tickets.positions().tail < self.writer.tickets.positions().epoch
    }

    pub(in crate::queues) open spec fn matches<T, S: SlotStorage<T>>(
        self, prior: BoundedActors<T, S>, before: ThreadView, seen: ThreadView,
    ) -> bool {
        let tickets = prior.writer@.tickets;
        let positions = tickets.positions();
        &&& self.before == before &&& seen.contains(self.after)
        &&& self.tail.order == Ordering::Relaxed &&& self.epoch.order == Ordering::Relaxed
        &&& self.tail.timestamp == positions.tail_stamp &&& self.epoch.timestamp == positions.epoch_stamp
        &&& represents(self.wire_tail, positions.tail)
        &&& load_relaxed(tickets.tail_word(), before, self.between, self.wire_tail,
            self.tail.timestamp, self.tail.message_view)
        &&& load_relaxed(tickets.epoch_word(), self.between, self.sampled,
            tickets.epoch_word().hist().value(self.epoch.timestamp), self.epoch.timestamp, self.epoch.message_view)
        &&& self.renewal.is_some() == (positions.tail == positions.epoch)
        &&& self.writer.end == prior.writer@.end
        &&& self.writer.initial == prior.writer@.initial
        &&& self.writer.park_token == prior.writer@.park_token
        &&& !self.writer.reserved &&& self.writer.pending_refresh.is_none()
        &&& self.writer.tickets.valid() &&& self.writer.tickets.owns_tail() &&& self.writer.tickets.visible(self.after)
        &&& self.writer.tickets.tail_word() == tickets.tail_word()
        &&& self.writer.tickets.epoch_word().loc() == tickets.epoch_word().loc()
        &&& self.entry.current_for(self.writer.tickets) &&& self.entry.origin() == self.writer.floor
        &&& self.entry.start() == prior.entry.start() &&& self.entry.floor() == prior.entry.floor()
        &&& self.entry.owner() == prior.entry.owner() &&& self.entry.marker() == prior.entry.marker()
        &&& self.after.contains(self.writer.seen)
        &&& if let Some((head, refresh, epoch)) = self.renewal {
            &&& head.valid() &&& head.word().loc() == prior.key@.head
            &&& covers_head_message(head, refresh.floor)
            &&& refresh.read.order == Ordering::Acquire &&& refresh.read.timestamp == refresh.floor.stamp
            &&& load_acquire(head.word(), self.sampled, refresh.floor.seen, refresh.sampled,
                refresh.read.timestamp, refresh.read.message_view)
            &&& self.after.contains(refresh.floor.seen)
            &&& epoch.is_some() == refresh.epoch_write.is_some()
            &&& if let Some(wire) = epoch {
                let write = refresh.epoch_write.unwrap();
                &&& self.has_credit() &&& self.writer.floor == refresh.floor &&& self.writer.seen == self.after
                &&& self.writer.tickets.positions() == (ProducerPositions {
                    epoch: refresh.floor.position + positions.window, epoch_stamp: write.timestamp, ..positions
                })
                &&& write.order == Ordering::Relaxed &&& positions.epoch_stamp < write.timestamp
                &&& store_relaxed(tickets.epoch_word(), self.writer.tickets.epoch_word(), refresh.floor.seen,
                    self.after, wire, write.timestamp, write.message_view)
            } else {
                &&& !self.has_credit() &&& refresh.floor.position == prior.writer@.floor.position
                &&& self.writer == prior.writer@ &&& self.entry == prior.entry
            }
        } else {
            &&& self.has_credit() &&& self.after == self.sampled
            &&& self.writer == prior.writer@ &&& self.entry == prior.entry
        }
    }
}

} // verus!
