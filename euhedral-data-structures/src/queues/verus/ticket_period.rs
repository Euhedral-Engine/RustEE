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

pub(in crate::queues) open spec fn unsigned_ticket_distance(ticket: i64, head: i64) -> u64 {
    wrapping_sub(ticket, head) as u64
}

/// Unsigned used capacity leaves positive room exactly when the signed wrapped grant fits.
pub(in crate::queues) proof fn credit_within_window(head: i64, tail: i64, window: i64)
    requires 0 <= window,
    ensures ({
        let room = wrapping_sub(wrapping_add(head, window), tail);
        (unsigned_ticket_distance(tail, head) < window as u64) <==> (0 < room <= window)
    }),
{
    let next = wrapping_add(head, window);
    let room = wrapping_sub(next, tail) as int;
    let used = unsigned_ticket_distance(tail, head) as int;
    let difference = tail as int - head as int;
    let add_turn = if head as int + window as int > i64::MAX { 1int } else { 0int };
    let distance = next as int - tail as int;
    let sub_turn = if distance > i64::MAX { 1int } else if distance < i64::MIN { -1int } else { 0int };
    assert(head as int + window as int == next as int + add_turn * TICKET_PERIOD);
    assert(distance == room + sub_turn * TICKET_PERIOD);
    lemma_fundamental_div_mod_converse_mod(0, TICKET_PERIOD, 0, 0);
    observed_ticket_residue(tail, head, tail as int, head as int);
    lemma_fundamental_div_mod(difference, TICKET_PERIOD);
    let turns = add_turn + sub_turn + difference / TICKET_PERIOD;
    assert(window as int - used - room == turns * TICKET_PERIOD);
    if used < window || 0 < room <= window {
        assert(-TICKET_PERIOD < window as int - used - room < TICKET_PERIOD);
        if turns > 0 {
            assert(turns * TICKET_PERIOD >= TICKET_PERIOD);
        } else if turns < 0 {
            assert(turns * TICKET_PERIOD <= -TICKET_PERIOD);
        }
        assert(room == window as int - used);
    }
}

/// The unsigned native distance recovers an observed head within one epoch period.
pub(in crate::queues) proof fn exact_observed_head_distance(
    epoch: i64, head: i64, logical_epoch: int, logical_head: int,
)
    requires
        represents(epoch, logical_epoch), represents(head, logical_head),
        0 <= logical_epoch - logical_head < TICKET_PERIOD,
    ensures unsigned_ticket_distance(epoch, head) as int == logical_epoch - logical_head,
{
    observed_ticket_residue(epoch, head, logical_epoch, logical_head);
    lemma_fundamental_div_mod_converse_mod(logical_epoch - logical_head, TICKET_PERIOD, 0, logical_epoch - logical_head);
}

/// Bounded refusal cannot alias a head that advanced almost a full cycle past the sampled tail.
pub(in crate::queues) proof fn bounded_full_distance(
    tail: i64, head: i64, window: i64, logical_tail: int, logical_head: int,
)
    requires
        represents(tail, logical_tail), represents(head, logical_head),
        0 < window, unsigned_ticket_distance(tail, head) == window,
        logical_head - logical_tail < TICKET_PERIOD - window,
    ensures
        window <= logical_tail - logical_head,
        (logical_tail - logical_head) % TICKET_PERIOD == window,
        logical_tail - logical_head < TICKET_PERIOD ==> logical_tail - logical_head == window,
{
    observed_ticket_residue(tail, head, logical_tail, logical_head);
    let distance = logical_tail - logical_head;
    lemma_fundamental_div_mod(distance, TICKET_PERIOD);
    let turns = distance / TICKET_PERIOD;
    if turns < 0 {
        assert(turns * TICKET_PERIOD <= -TICKET_PERIOD);
    }
    if distance < TICKET_PERIOD {
        lemma_fundamental_div_mod_converse_mod(distance, TICKET_PERIOD, 0, distance);
    }
}

proof fn observed_ticket_residue(ticket: i64, head: i64, position: int, logical_head: int)
    requires represents(ticket, position), represents(head, logical_head),
    ensures unsigned_ticket_distance(ticket, head) as int == (position - logical_head) % TICKET_PERIOD,
{
    let raw = ticket as int - head as int;
    let signed = wrapping_sub(ticket, head);
    let used = unsigned_ticket_distance(ticket, head) as int;
    let wrap = if raw > i64::MAX { 1int } else if raw < i64::MIN { -1int } else { 0int };
    let unsigned = if signed < 0 { 1int } else { 0int };
    assert(raw == signed as int + wrap * TICKET_PERIOD);
    let widened = if signed < 0 {
        (signed as i128 + 0x1_0000_0000_0000_0000i128) as i128
    } else {
        signed as i128
    };
    assert(0 <= widened as int <= u64::MAX);
    assert(signed as u64 == widened as u64) by (bit_vector)
        requires widened == if signed < 0 {
            (signed as i128 + 0x1_0000_0000_0000_0000i128) as i128
        } else {
            signed as i128
        };
    assert(used == signed as int + unsigned * TICKET_PERIOD);
    lemma_fundamental_div_mod(position - ticket as int, TICKET_PERIOD);
    lemma_fundamental_div_mod(logical_head - head as int, TICKET_PERIOD);
    let turns = (position - ticket as int) / TICKET_PERIOD
        - (logical_head - head as int) / TICKET_PERIOD + wrap - unsigned;
    assert(position - logical_head == turns * TICKET_PERIOD + used);
    lemma_fundamental_div_mod_converse_mod(position - logical_head, TICKET_PERIOD, turns, used);
}

} // verus!
