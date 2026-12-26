// verus: proven
//! Ticket observations and the shared recurrence predicates.

mod epoch;
mod tail;

pub(in crate::queues) use epoch::MpEpochHistory;
pub(in crate::queues) use tail::MpTailHistory;

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct TicketObservation {
    pub word: CellId,
    pub ticket: i64,
    pub stamp: nat,
    pub message: ThreadView,
    pub seen: ThreadView,
}

pub(in crate::queues) ghost struct TicketEvidence {
    pub(in crate::queues::sp_access) observation: TicketObservation,
}

impl TicketEvidence {
    pub(in crate::queues) proof fn from_observation(observation: TicketObservation) -> (evidence: Self)
        ensures evidence.observation() == observation,
    {
        Self { observation }
    }

    pub(in crate::queues) closed spec fn observation(self) -> TicketObservation {
        self.observation
    }

    pub(in crate::queues) open spec fn recorded(self, point: AtomicPointsTo<i64>, view: ThreadView) -> bool {
        let found = self.observation();
        &&& found.word == point.loc()
        &&& point.hist().get(found.stamp) == Some((found.ticket, found.message))
        &&& point.get_timestamp(view) matches Some(seen) && found.stamp <= seen
        &&& view.contains(found.seen)
        &&& found.seen.contains(found.message)
    }
}

pub(in crate::queues) open spec fn no_ticket_gaps(point: AtomicPointsTo<i64>) -> bool {
    forall |older: nat, newer: nat| #![trigger point.hist().contains_timestamp(older), point.hist().contains_timestamp(newer)]
        point.hist().contains_timestamp(older) && point.hist().contains_timestamp(newer) && older < newer
            ==> point.hist().contains_timestamp(older + 1)
}

pub(in crate::queues) open spec fn same_ticket(point: AtomicPointsTo<i64>, stamp: nat, ticket: i64) -> bool {
    forall |other: nat| #[trigger] point.hist().get_value(other) == Some(ticket) && stamp <= other ==> other == stamp
}

pub(in crate::queues::sp_access) broadcast proof fn ticket_observation(evidence: TicketEvidence)
    ensures #[trigger] evidence.observation() == evidence.observation,
{
}

} // verus!
