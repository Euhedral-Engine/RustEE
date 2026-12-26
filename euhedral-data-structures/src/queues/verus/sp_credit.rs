// verus: proven
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_insert_history, store_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::wrapping::i64_specs::wrapping_add;
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {

pub(in crate::queues) spec const TICKET_PERIOD: int = 0x1_0000_0000_0000_0000;

pub(in crate::queues) open spec fn represents(ticket: i64, position: int) -> bool {
    (position - ticket as int) % TICKET_PERIOD == 0
}

pub(in crate::queues) open spec fn credit_epoch(head: i64, tail: i64, window: i64) -> Option<i64> {
    let next = wrapping_add(head, window);
    let room = wrapping_sub(next, tail);
    if 0 < room <= window { Some(next) } else { None }
}

pub(in crate::queues) open spec fn sees_latest<T>(
    point: AtomicPointsTo<T>, seen: ThreadView, latest: nat,
) -> bool {
    &&& point.hist().is_max_timestamp(latest)
    &&& point.get_timestamp(seen).is_some()
    &&& latest <= point.get_timestamp(seen).unwrap()
}

pub(in crate::queues) proof fn published_latest<T>(
    before: AtomicPointsTo<T>, after: AtomicPointsTo<T>, seen_before: ThreadView,
    seen_after: ThreadView, value: T, latest: nat, publication: StoreData,
)
    requires
        sees_latest(before, seen_before, latest),
        store_insert_history(before, after, value, publication.timestamp, publication.message_view),
        store_timestamp_in_view(before, after, seen_before, seen_after,
            publication.message_view, publication.timestamp),
    ensures
        latest < publication.timestamp,
        sees_latest(after, seen_after, publication.timestamp),
{
    broadcast use group_view_history;

    assert forall|stamp: nat| #[trigger] after.hist().contains_timestamp(stamp)
        implies stamp <= publication.timestamp by {
        if stamp != publication.timestamp {
            assert(before.hist().contains_timestamp(stamp));
        }
    }
}

pub(in crate::queues) proof fn one_ticket_per_position(a: i64, b: i64, position: int)
    requires
        represents(a, position),
        represents(b, position),
    ensures a == b,
{
    let a_turn = (position - a as int) / TICKET_PERIOD;
    let b_turn = (position - b as int) / TICKET_PERIOD;
    lemma_fundamental_div_mod(position - a as int, TICKET_PERIOD);
    lemma_fundamental_div_mod(position - b as int, TICKET_PERIOD);
    let turns = a_turn - b_turn;
    assert(b as int - a as int == turns * TICKET_PERIOD);
    if turns > 0 {
        assert(turns * TICKET_PERIOD >= TICKET_PERIOD);
    } else if turns < 0 {
        assert(turns * TICKET_PERIOD <= -TICKET_PERIOD);
    }
}

pub(in crate::queues) proof fn exact_ticket_distance(
    tail: i64, epoch: i64, logical_tail: int, logical_epoch: int,
)
    requires
        represents(tail, logical_tail),
        represents(epoch, logical_epoch),
        0 <= logical_epoch - logical_tail <= i64::MAX,
    ensures
        wrapping_sub(epoch, tail) as int == logical_epoch - logical_tail,
        (epoch == tail) <==> logical_epoch == logical_tail,
{
    let distance = (logical_epoch - logical_tail) as i64;
    if distance == 0 {
        one_ticket_per_position(tail, epoch, logical_tail);
    } else {
        exact_wrapping_credit(tail, tail, distance, logical_tail, logical_tail);
        one_ticket_per_position(wrapping_add(tail, distance), epoch, logical_epoch);
    }
}

pub(in crate::queues) proof fn exact_ticket_backstep(ticket: i64, position: int)
    requires represents(ticket, position),
    ensures represents(wrapping_sub(ticket, 2), position - 2),
{
    let turn = if ticket as int - 2 < i64::MIN { 1int } else { 0int };
    let prior = wrapping_sub(ticket, 2);
    let turns = (position - ticket as int) / TICKET_PERIOD;
    assert(prior as int == ticket as int - 2 + turn * TICKET_PERIOD);
    lemma_fundamental_div_mod(position - ticket as int, TICKET_PERIOD);
    lemma_fundamental_div_mod_converse_mod(
        position - 2 - prior as int, TICKET_PERIOD, turns - turn, 0,
    );
}

/// The executable calculation has no wrap alias once the sample is in the exhausted window.
pub(in crate::queues) proof fn exact_wrapping_credit(
    head: i64,
    tail: i64,
    window: i64,
    logical_head: int,
    logical_tail: int,
)
    requires
        represents(head, logical_head),
        represents(tail, logical_tail),
        0 < window,
        logical_tail - window <= logical_head <= logical_tail,
    ensures
        represents(wrapping_add(head, window), logical_head + window),
        wrapping_sub(wrapping_add(head, window), tail) as int
            == logical_head + window - logical_tail,
{
    let next = wrapping_add(head, window);
    let room = wrapping_sub(next, tail);
    let add_turn = if head as int + window as int > i64::MAX { 1int } else { 0int };
    let distance = next as int - tail as int;
    let sub_turn = if distance > i64::MAX { 1int } else if distance < i64::MIN { -1int } else { 0int };
    assert(head as int + window as int == next as int + add_turn * TICKET_PERIOD);
    assert(distance == room as int + sub_turn * TICKET_PERIOD);

    lemma_fundamental_div_mod(logical_head - head as int, TICKET_PERIOD);
    lemma_fundamental_div_mod(logical_tail - tail as int, TICKET_PERIOD);
    let head_turn = (logical_head - head as int) / TICKET_PERIOD;
    let tail_turn = (logical_tail - tail as int) / TICKET_PERIOD;
    lemma_fundamental_div_mod_converse_mod(
        logical_head + window - next as int,
        TICKET_PERIOD,
        head_turn + add_turn,
        0,
    );

    let true_room = logical_head + window - logical_tail;
    let turns = head_turn + add_turn - tail_turn + sub_turn;
    assert(true_room - i64::MIN == turns * TICKET_PERIOD + (room as int - i64::MIN));
    lemma_fundamental_div_mod_converse_mod(true_room - i64::MIN, TICKET_PERIOD, turns, room as int - i64::MIN);
    lemma_fundamental_div_mod_converse_mod(true_room - i64::MIN, TICKET_PERIOD, 0, true_room - i64::MIN);
}

/// A positive refresh stays within the consumer's freed capacity and carries its next origin.
pub(in crate::queues) proof fn refreshed_credit_is_safe(
    head: i64,
    tail: i64,
    window: i64,
    logical_head: int,
    logical_tail: int,
    consumer_head: int,
)
    requires
        represents(head, logical_head),
        represents(tail, logical_tail),
        0 < window,
        logical_tail - window <= logical_head <= consumer_head <= logical_tail,
    ensures
        ({
            let next = wrapping_add(head, window);
            let room = wrapping_sub(next, tail);
            &&& credit_epoch(head, tail, window).is_some() <==> logical_tail - window < logical_head
            &&& credit_epoch(head, tail, window).is_some() ==> {
                &&& room as int <= consumer_head + window - logical_tail
                &&& represents(next, logical_head + window)
            }
        }),
{
    exact_wrapping_credit(head, tail, window, logical_head, logical_tail);
}

} // verus!
