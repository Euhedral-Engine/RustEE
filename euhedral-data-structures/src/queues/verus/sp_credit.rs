// verus: proven
use vstd::prelude::*;

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::wrapping::i64_specs::wrapping_add;
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {

spec const TICKET_PERIOD: int = 0x1_0000_0000_0000_0000;

spec fn represents(ticket: i64, position: int) -> bool {
    (position - ticket as int) % TICKET_PERIOD == 0
}

pub(in crate::queues) open spec fn credit_epoch(head: i64, tail: i64, window: i64) -> Option<i64> {
    let next = wrapping_add(head, window);
    let room = wrapping_sub(next, tail);
    if 0 < room <= window { Some(next) } else { None }
}

/// Write-read coherence excludes releases from previous uses of the same chunk.
proof fn entry_acquire_reads_this_activation(reset: nat, entry: nat, source: nat, entered: bool)
    requires
        entry == reset + 1,
        reset <= source <= entry,
        source == reset ==> !entered,
        entered,
    ensures source == entry,
{
}

/// The first credit origin is the entry position; later origins are accepted head samples.
proof fn coherent_head_at_exhaustion(
    head_stores: Seq<int>,
    origin_store: int,
    sample_store: int,
    origin: int,
    tail: int,
    window: i64,
)
    requires
        0 <= origin_store <= sample_store < head_stores.len(),
        forall|i: int, j: int| 0 <= i <= j < head_stores.len()
            ==> #[trigger] head_stores[i] <= #[trigger] head_stores[j],
        head_stores[origin_store] == origin,
        head_stores[sample_store] <= tail,
        tail == origin + window,
        0 < window,
    ensures tail - window <= head_stores[sample_store] <= tail,
{
    assert(head_stores[origin_store] <= head_stores[sample_store]);
}

/// The executable calculation has no wrap alias once the sample is in the exhausted window.
proof fn exact_wrapping_credit(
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
proof fn refreshed_credit_is_safe(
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
