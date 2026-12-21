// verus: proven
//! Recurrence bounds for observed queue tickets.

use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;

use super::super::sp_access::verus::{TicketEvidence, same_ticket};
use super::sp_credit::{TICKET_PERIOD, represents};

verus! {

/// Equal ticket bits identify one even position within a strict counter period.
pub(in crate::queues) proof fn same_position_before_recurrence(ticket: i64, older: int, newer: int)
    requires
        represents(ticket, older), represents(ticket, newer),
        older % 2 == 0, newer % 2 == 0,
        0 <= newer - older < TICKET_PERIOD,
    ensures newer == older,
{
    lemma_fundamental_div_mod(older - ticket as int, TICKET_PERIOD);
    lemma_fundamental_div_mod(newer - ticket as int, TICKET_PERIOD);
    let turns = (newer - ticket as int) / TICKET_PERIOD - (older - ticket as int) / TICKET_PERIOD;
    assert(newer - older == turns * TICKET_PERIOD);
    if turns > 0 {
        assert(turns * TICKET_PERIOD >= TICKET_PERIOD);
    } else if turns < 0 {
        assert(turns * TICKET_PERIOD <= -TICKET_PERIOD);
    }
}

/// Relates the observed write to a CAS using the same physical word and a logical history.
pub(in crate::queues) proof fn same_ticket_before_recurrence(
    receipt: TicketEvidence, point: AtomicPointsTo<i64>, seen: ThreadView, positions: Map<nat, int>,
)
    requires
        receipt.recorded(point, seen),
        positions.contains_key(receipt.observation().stamp),
        positions[receipt.observation().stamp] % 2 == 0,
        represents(receipt.observation().ticket, positions[receipt.observation().stamp]),
        forall|other: nat| #[trigger] point.hist().get_value(other) == Some(receipt.observation().ticket)
            && receipt.observation().stamp < other ==> {
            &&& positions.contains_key(other)
            &&& positions[other] % 2 == 0
            &&& represents(receipt.observation().ticket, positions[other])
            &&& 0 < positions[other] - positions[receipt.observation().stamp] < TICKET_PERIOD
        },
    ensures same_ticket(point, receipt.observation().stamp, receipt.observation().ticket),
{
    let observed = receipt.observation();
    assert forall|other: nat| #[trigger] point.hist().get_value(other) == Some(observed.ticket)
        && observed.stamp <= other implies other == observed.stamp by {
        if observed.stamp < other {
            same_position_before_recurrence(observed.ticket, positions[observed.stamp], positions[other]);
        }
    };
}

} // verus!
