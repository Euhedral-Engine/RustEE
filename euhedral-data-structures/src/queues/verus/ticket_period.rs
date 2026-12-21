// verus: proven
//! Recurrence bounds for observed queue tickets.

use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::prelude::*;
use vstd::wrapping::i64_specs::wrapping_add;
use vstd::wrapping::i64_specs::wrapping_sub;

use super::super::sp_access::verus::{TicketEvidence, same_ticket};
use super::sp_credit::{TICKET_PERIOD, exact_ticket_distance, exact_wrapping_credit, represents};
use crate::queues::queue_utils::INCREMENT;

verus! {

/// Equal ticket bits identify one logical position within a strict counter period.
pub(in crate::queues) proof fn same_position_before_recurrence(ticket: i64, older: int, newer: int)
    requires
        represents(ticket, older), represents(ticket, newer),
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
        represents(receipt.observation().ticket, positions[receipt.observation().stamp]),
        forall|other: nat| #[trigger] point.hist().get_value(other) == Some(receipt.observation().ticket)
            && receipt.observation().stamp < other ==> {
            &&& positions.contains_key(other)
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

#[verifier::rlimit(18)]
pub(in crate::queues) proof fn reservation_count<const SINGLE: bool>(
    tail: i64, limit: i64, positions: (int, int), wanted: i64, count: i64, window: i64,
)
    requires
        represents(tail, positions.0), represents(limit, positions.1),
        positions.0 % 2 == 0, positions.1 % 2 == 0,
        0 < positions.1 - positions.0 <= window,
        0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
        if SINGLE {
            count == INCREMENT
        } else {
            let room = wrapping_sub(limit, tail);
            0 < room && count == if wanted < room { wanted } else { room }
        },
    ensures
        0 < count <= wanted && positions.0 + count <= positions.1,
        count % 2 == 0,
        count as int == if wanted <= positions.1 - positions.0 { wanted as int } else { positions.1 - positions.0 },
        represents(wrapping_add(tail, count), positions.0 + count),
{
    let available = positions.1 - positions.0;
    lemma_fundamental_div_mod(positions.0, 2);
    lemma_fundamental_div_mod(positions.1, 2);
    lemma_fundamental_div_mod_converse_mod(available, 2, positions.1 / 2 - positions.0 / 2, 0);
    assert(2 <= available <= i64::MAX);
    exact_ticket_distance(tail, limit, positions.0, positions.1);
    let room = wrapping_sub(limit, tail);
    assert(room as int == available);
    if SINGLE {
        assert(INCREMENT == 2) by (compute);
    } else if wanted < room {
        assert(count == wanted);
    } else {
        assert(count as int == available);
    }
    assert(0 < count <= wanted && count <= available);
    assert(count % 2 == 0);
    exact_wrapping_credit(tail, tail, count, positions.0, positions.0);
}

} // verus!
