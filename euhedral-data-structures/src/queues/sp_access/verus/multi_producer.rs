// verus: proven
//! Multi-producer initialization, reservations, and resize custody.

pub(in crate::queues) mod coherence;
pub(in crate::queues) mod custody;
pub(in crate::queues) mod cycle_budget;
pub(in crate::queues) mod fifo;
mod head_boundary;
pub(in crate::queues) mod head_cover;
pub(in crate::queues) mod live;
pub(in crate::queues) mod live_consumer_transitions;
pub(in crate::queues) mod live_transitions;
pub(in crate::queues) mod observations;
mod pre_crossing;
mod producer_state;
pub(in crate::queues) mod shared;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

pub(in crate::queues) use coherence::{
    claim_keeps, coherent, coherent_epoch_bounds, coherent_initial,
    distinct_tickets_differ_in_position, epoch_append_keeps, epoch_load_before_recurrence,
    epoch_no_wrap, epoch_no_wrap_later, epoch_no_wrap_latest, epoch_value_fixes_position_from,
    read_credit, same_ticket_same_position, seen_by, tail_load_before_recurrence, tail_no_wrap,
    tail_no_wrap_later, tail_no_wrap_latest, tail_write_credit, unfrozen_append_keeps,
};
pub(in crate::queues) use custody::ChunkGenerations;
pub(in crate::queues) use head_cover::{
    covering_in_view, head_append_keeps, head_covered, head_covered_after_tail_write,
    head_covered_at, head_covered_initial, head_no_wrap, renewal_distance, renewal_fits_from_head,
};
pub(in crate::queues) use producer_state::{
    claim_ticket_unfrozen, claim_won, epoch_loaded, epoch_position_bound, epoch_tip_bound,
    finish_won, freeze_ticket_frozen, freeze_won, head_loaded, install_won, producer_state,
    producer_state_start, producer_state_valid, ready_for_mp, renewal_above_tail, renewal_premises,
    renewal_won, state_later, tail_loaded,
};

use super::{MpEpochHistory, MpTailHistory, ProducerTickets, ticket_fields};
use crate::queues::chunk::successor::verus::LinkPublication;
use crate::queues::queue_utils::RESIZING;
use crate::queues::verus::sp_credit::sees_latest;

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct MpQueueWords {
    tail: CellId,
    epoch: CellId,
    head: CellId,
    window: i64,
    bounded: bool,
}

impl MpQueueWords {
    pub(in crate::queues) closed spec fn tail(self) -> CellId { self.tail }

    pub(in crate::queues) closed spec fn epoch(self) -> CellId { self.epoch }

    pub(in crate::queues) closed spec fn head(self) -> CellId { self.head }

    pub(in crate::queues) closed spec fn window(self) -> i64 { self.window }

    pub(in crate::queues) closed spec fn bounded(self) -> bool { self.bounded }
}

/// One successful tail update's claim on a logical ticket interval.
pub(in crate::queues) tracked struct TailReservation {
    pub(in crate::queues::sp_access) ghost interval: (CellId, nat, int, int),
}

impl TailReservation {
    pub(in crate::queues) closed spec fn interval(self) -> (CellId, nat, int, int) {
        self.interval
    }
}

impl ProducerTickets {
    pub(in crate::queues) proof fn into_mp(tracked self)
        -> (tracked words: (AtomicPointsTo<i64>, AtomicPointsTo<i64>, Ghost<MpQueueWords>, MpTailHistory, MpEpochHistory))
        requires
            self.valid(), self.owns_tail(), self.positions().pending.is_none(), self.positions().current.is_none(),
            self.tail_word().hist().is_singleton(self.positions().tail_stamp,
                (self.tail_word().hist().value(self.positions().tail_stamp),
                 self.tail_word().hist().thread_view(self.positions().tail_stamp))),
            self.epoch_word().hist().is_singleton(self.positions().epoch_stamp,
                (self.epoch_word().hist().value(self.positions().epoch_stamp),
                 self.epoch_word().hist().thread_view(self.positions().epoch_stamp))),
        ensures
            words.0 == self.tail_word(), words.1 == self.epoch_word(),
            words.2@.tail() == words.0.loc(), words.2@.epoch() == words.1.loc(),
            words.2@.head() == self.positions().head, words.2@.window() == self.positions().window,
            words.2@.bounded() == self.positions().bounded,
            0 < words.2@.window(), words.2@.window() % 2 == 0,
            words.3.valid(words.0), words.3.tip() == self.positions().tail_stamp,
            words.3.positions() == Map::empty().insert(self.positions().tail_stamp, self.positions().tail),
            words.4.valid(words.1), words.4.installed() == self.positions().epoch_stamp,
            words.4.tip() == self.positions().epoch_stamp,
            words.4.positions() == Map::empty().insert(self.positions().epoch_stamp, self.positions().epoch),
    {
        broadcast use ticket_fields;
        let tracked tail_word = self.tail.tracked_unwrap();
        let words = MpQueueWords {
            tail: tail_word.loc(), epoch: self.epoch.loc(), head: self.positions.head, window: self.positions.window,
            bounded: self.positions.bounded,
        };
        let tracked tail = MpTailHistory::singleton(tail_word, self.positions.tail_stamp, self.positions.tail);
        let tracked epoch = MpEpochHistory::singleton(self.epoch, self.positions.epoch_stamp, self.positions.epoch);
        (tail_word, self.epoch, Ghost(words), tail, epoch)
    }
}

pub(in crate::queues) ghost struct ResizeSample {
    pub tail: CellId,
    pub epoch: CellId,
    pub tail_stamp: nat,
    pub epoch_stamp: nat,
    pub ticket: i64,
    pub logical_tail: int,
    pub window: i64,
    pub link_slot: CellId,
    pub successor_cell: CellId,
}

pub(in crate::queues) tracked struct ResizeClaim {
    pub(in crate::queues::sp_access) ghost sample: ResizeSample,
    pub(in crate::queues::sp_access) ghost head: CellId,
    pub(in crate::queues::sp_access) ghost freeze: UpdateData,
    pub(in crate::queues::sp_access) ghost installed: Option<(StoreData, ThreadView)>,
    pub(in crate::queues::sp_access) ghost linked: Option<StoreData>,
}

impl ResizeClaim {
    pub(in crate::queues) closed spec fn sample(self) -> ResizeSample { self.sample }

    pub(in crate::queues) closed spec fn head(self) -> CellId { self.head }

    pub(in crate::queues) closed spec fn freeze(self) -> UpdateData { self.freeze }

    pub(in crate::queues) closed spec fn installed(self) -> Option<(StoreData, ThreadView)> {
        self.installed
    }

    pub(in crate::queues) closed spec fn linked(self) -> Option<StoreData> { self.linked }

    pub(in crate::queues) open spec fn frozen(self, point: AtomicPointsTo<i64>, view: ThreadView) -> bool {
        let stamp = self.freeze().load_timestamp + 1;
        &&& self.sample().tail == point.loc()
        &&& sees_latest(point, view, stamp)
        &&& point.hist().get(stamp) == Some((self.sample().ticket | RESIZING, self.freeze().store_message_view))
        &&& view.contains(self.freeze().store_message_view)
    }

    pub(in crate::queues::sp_access) proof fn begin(words: MpQueueWords, sample: ResizeSample, freeze: UpdateData)
        -> (tracked claim: Self)
        requires sample.tail == words.tail(), sample.epoch == words.epoch(),
        ensures
            claim.sample() == sample, claim.head() == words.head(), claim.freeze() == freeze,
            claim.installed().is_none(), claim.linked().is_none(),
    {
        Self { sample, head: words.head(), freeze, installed: None, linked: None }
    }

    pub(in crate::queues) proof fn record_link<T, A>(
        tracked &mut self, tracked publication: &LinkPublication<T, A>, point: AtomicPointsTo<A>,
    )
        requires
            old(self).installed().is_some(),
            old(self).linked().is_none(),
            publication.recorded_by(point),
            point.hist().is_max_timestamp(publication.receipt().timestamp),
            publication.successor().slot == old(self).sample().link_slot,
            publication.successor().cell.loc() == old(self).sample().successor_cell,
            publication.successor().activation.is_none(),
            publication.receipt().message_view.contains(old(self).installed().unwrap().1),
        ensures
            final(self).sample() == old(self).sample(),
            final(self).head() == old(self).head(),
            final(self).freeze() == old(self).freeze(),
            final(self).installed() == old(self).installed(),
            final(self).linked() == Some(publication.receipt()),
            publication.receipt().message_view.contains(final(self).installed().unwrap().1),
    {
        self.linked = Some(publication.receipt());
    }
}

pub(in crate::queues::sp_access) broadcast proof fn resize_fields(claim: ResizeClaim)
    ensures
        #![trigger claim.sample()]
        #![trigger claim.head()]
        #![trigger claim.freeze()]
        #![trigger claim.installed()]
        #![trigger claim.linked()]
        claim.sample() == claim.sample,
        claim.head() == claim.head,
        claim.freeze() == claim.freeze,
        claim.installed() == claim.installed,
        claim.linked() == claim.linked,
{
}

pub(in crate::queues::sp_access) broadcast proof fn tail_reservation(reservation: TailReservation)
    ensures #[trigger] reservation.interval() == reservation.interval,
{
}

} // verus!
