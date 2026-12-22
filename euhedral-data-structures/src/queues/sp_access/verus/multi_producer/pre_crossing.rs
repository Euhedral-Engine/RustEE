// verus: proven
//! Bounds the old consumer cursor until it crosses the frozen LINK position.

use super::ResizeClaim;
use crate::queues::queue_utils::{EMPTY, FULL, INCREMENT, LINK, RESIZING};
use crate::queues::sp_access::verus::{HeadCursor, HeadRight};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl ResizeClaim {
    pub(in crate::queues) open spec fn before_boundary(self, head: HeadRight, cursor: HeadCursor) -> bool {
        &&& head.word().loc() == self.head()
        &&& cursor.valid()
        &&& cursor.current_for(head)
        &&& cursor.position().logical() <= self.sample().logical_tail
    }

    /// This generation's boundary slot is vacant or has its one LINK.
    pub(in crate::queues) open spec fn boundary_slot(self, point: AtomicPointsTo<u8>, vacant: nat) -> bool {
        &&& point.loc() == self.sample().link_slot
        &&& point.hist().get_value(vacant) == Some(EMPTY)
        &&& match self.linked() {
            None => point.hist().is_max_timestamp(vacant),
            Some(write) => {
                &&& vacant < write.timestamp
                &&& point.hist().is_max_timestamp(write.timestamp)
                &&& point.hist().get(write.timestamp) == Some((LINK, write.message_view))
                &&& forall|stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                    && vacant < stamp ==> stamp == write.timestamp
            },
        }
    }

    /// Record the exact slot transitions without retaining a second history.
    pub(in crate::queues) proof fn preserve_boundary_slot_on_link(
        &self, prior: ResizeClaim, before: AtomicPointsTo<u8>, after: AtomicPointsTo<u8>,
        vacant: nat, incoming: ThreadView, outgoing: ThreadView, write: StoreData,
    )
        requires
            self.sample() == prior.sample(),
            prior.linked().is_none(), prior.boundary_slot(before, vacant),
            self.linked() == Some(write),
            write.order == Ordering::Release,
            after.hist().is_max_timestamp(write.timestamp), vacant < write.timestamp,
            store_release(before, after, incoming, outgoing, LINK, write.timestamp, write.message_view),
        ensures self.boundary_slot(after, vacant),
    {
        assert forall|stamp: nat| #[trigger] after.hist().contains_timestamp(stamp)
            && vacant < stamp implies stamp == write.timestamp by {
            if stamp != write.timestamp {
                assert(before.hist().contains_timestamp(stamp));
                assert(stamp <= vacant);
            }
        };
    }

    pub(in crate::queues) proof fn classify_boundary_load(
        &self, point: AtomicPointsTo<u8>, vacant: nat, before: ThreadView, after: ThreadView,
        word: u8, read: LoadData,
    )
        requires
            self.boundary_slot(point, vacant),
            point.get_timestamp(before) matches Some(floor) && vacant <= floor,
            read.order == Ordering::Acquire,
            load_acquire(point, before, after, word, read.timestamp, read.message_view),
        ensures
            (word == EMPTY && read.timestamp == vacant) ||
                (word == LINK && (self.linked() matches Some(write) &&
                    read.timestamp == write.timestamp && read.message_view == write.message_view)),
    {
        assert(vacant <= read.timestamp);
        assert(point.hist().contains_timestamp(read.timestamp));
        if read.timestamp != vacant {
            assert(self.linked().is_some());
            assert(read.timestamp == self.linked().unwrap().timestamp);
        }
    }

    pub(in crate::queues) proof fn advance_before_boundary(
        &self, head: HeadRight, prior: HeadCursor, cursor: HeadCursor, point: AtomicPointsTo<u8>,
        vacant: nat, before: ThreadView, after: ThreadView, read: LoadData,
    )
        requires
            self.before_boundary(head, prior),
            cursor.valid(), cursor.current_for(head),
            cursor.position().logical() == prior.position().logical() + INCREMENT,
            self.sample().ticket & RESIZING == 0,
            represents(self.sample().ticket, self.sample().logical_tail),
            read.order == Ordering::Acquire,
            load_acquire(point, before, after, FULL, read.timestamp, read.message_view),
            prior.position().logical() == self.sample().logical_tail ==> {
                &&& self.boundary_slot(point, vacant)
                &&& point.get_timestamp(before) matches Some(floor) && vacant <= floor
            },
        ensures self.before_boundary(head, cursor),
    {
        let old = prior.position().logical();
        let boundary = self.sample().logical_tail;
        if old == boundary {
            self.classify_boundary_load(point, vacant, before, after, FULL, read);
            assert(EMPTY != FULL && LINK != FULL) by (compute);
        }
        assert(INCREMENT == 2) by (compute);
        even_logical_boundary(self.sample().ticket, boundary);
        assert(old % 2 == 0);
        assert(cursor.position().logical() <= boundary);
    }
}

proof fn even_logical_boundary(ticket: i64, position: int)
    requires ticket & RESIZING == 0, represents(ticket, position),
    ensures position % 2 == 0,
{
    assert(RESIZING == 1) by (compute);
    assert(ticket % 2 == 0) by (bit_vector)
        requires ticket & 1 == 0;
    let difference = position - ticket as int;
    let turns = difference / TICKET_PERIOD;
    let ticket_items = ticket as int / 2;
    let per_cycle = TICKET_PERIOD / 2;
    lemma_fundamental_div_mod(difference, TICKET_PERIOD);
    lemma_fundamental_div_mod(ticket as int, 2);
    assert(ticket as int == 2 * ticket_items);
    assert(TICKET_PERIOD == 2 * per_cycle) by (compute);
    assert(position == 2 * (ticket_items + turns * per_cycle)) by (nonlinear_arith)
        requires difference == turns * TICKET_PERIOD, position == difference + ticket as int,
            ticket as int == 2 * ticket_items, TICKET_PERIOD == 2 * per_cycle;
    lemma_fundamental_div_mod_converse_mod(position, 2, ticket_items + turns * per_cycle, 0);
}

} // verus!
