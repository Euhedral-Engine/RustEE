// verus: proven
//! Public FIFO and callback outcomes for the single-owner queue.

use crate::queues::PlainQueue;
use crate::queues::plain_queue::{consume_ready, prepare_callbacks, stop_ready};
use crate::queues::queue_utils::rounded_power_of_two;
use vstd::arithmetic::power::pow;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

#[verus_verify]
fn receive(_item: u32) {}

#[verus_verify]
#[verus_spec(stopped => ensures stopped == (*item == 8u32))]
fn stop_at_eight(item: &u32) -> bool {
    *item == 8
}

#[verus_verify(spinoff_prover)]
fn a_bounded_ring_preserves_the_refused_suffix_and_wraps_in_order() {
    let mut queue = PlainQueue::<u32>::bounded(2);
    let first = queue.offer(3);
    let mut items = vec![5u32, 8u32, 13u32];
    let moved = queue.fill(&mut items);
    let refused = queue.offer(11);
    proof! {
        assert(first.is_ok());
        assert(moved == 1 && items@ =~= seq![8u32, 13u32]);
        assert(refused == Err(11u32));
        assert(queue.contents() =~= seq![3u32, 5u32]);
        assert(queue.ring_count() == 1 && queue.ring_slots() == 3);
    }
    let front = queue.peek();
    proof! { assert(front matches Some(value) && *value == 3u32); }
    let first_out = queue.poll();
    let wrapped = queue.fill(&mut items);
    proof! {
        assert(first_out == Some(3u32));
        assert(wrapped == 1 && items@ =~= seq![13u32]);
        assert(queue.contents() =~= seq![5u32, 8u32]);
        assert(queue.ring_count() == 1 && queue.ring_slots() == 3);
    }
    proof_decl! {
        let tracked none;
        let tracked one;
        let tracked tail;
    }
    let zero = {
        proof_with! { => Tracked(none) }
        queue.drain(receive, 0)
    };
    proof! {
        assert(zero == 0 && none.calls().len() == 0);
        assert(queue.contents() =~= seq![5u32, 8u32]);
        broadcast use prepare_callbacks;
        assert(consume_ready::<u32, _>(receive));
    }
    let taken = {
        proof_with! { => Tracked(one) }
        queue.drain(receive, 1)
    };
    proof! {
        assert(taken == 1 && one.calls()[0].1 == 5u32);
        assert(queue.contents() =~= seq![8u32]);
    }
    let rest = {
        proof_with! { => Tracked(tail) }
        queue.drain_all(receive)
    };
    proof! {
        assert(rest == 1 && tail.calls()[0].1 == 8u32);
        assert(queue.contents().len() == 0 && queue.ring_count() == 1);
    }
}

#[verus_verify(spinoff_prover)]
fn a_growing_ring_stops_before_the_first_matching_occurrence() {
    let mut queue = PlainQueue::<u32>::new(0);
    proof! {
        reveal_with_fuel(pow, 2);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(queue.ring_slots() == 2 && queue.limit() == u64::MAX);
    }
    let mut input = vec![3u32, 5u32, 8u32, 8u32];
    let added = queue.fill(&mut input);
    proof_decl! {
        assert(added == 4 && input@.len() == 0);
        assert(queue.contents() =~= seq![3u32, 5u32, 8u32, 8u32]);
        broadcast use prepare_callbacks;
        assert(consume_ready::<u32, _>(receive));
        assert(stop_ready::<u32, _>(stop_at_eight));
        let tracked observed;
    }
    let count = {
        proof_with! { => Tracked(observed) }
        queue.drain_while(receive, stop_at_eight, 4)
    };
    proof! {
        assert forall |i: int| 0 <= i < observed.checked().len() implies {
            let entry = #[trigger] observed.checked()[i];
            entry.2 == (entry.1 == 8u32)
        } by {
            let entry = observed.checked()[i];
            assert(entry.0 == stop_at_eight);
            let argument = choose |value: &u32| *value == entry.1
                && #[trigger] call_ensures(entry.0, (value,), entry.2);
            assert(*argument == entry.1);
            assert(call_ensures(entry.0, (argument,), entry.2));
        };
        assert(observed.checked().len() >= 1);
        assert(!observed.checked()[0].2);
        assert(observed.checked().len() >= 2);
        assert(!observed.checked()[1].2);
        assert(observed.checked().len() >= 3);
        assert(observed.checked()[2].2);
        assert(count == 2);
        assert(observed.checked().len() == 3);
        assert(observed.checked()[2].1 == 8u32 && observed.checked()[2].2);
        assert(observed.deliveries().len() == 2);
        assert(observed.deliveries()[1].0 == receive);
        assert(observed.deliveries()[0].1 == 3u32 && observed.deliveries()[1].1 == 5u32);
        assert(queue.contents() =~= seq![8u32, 8u32]);
    }
    let first = queue.poll();
    let second = queue.poll();
    let empty = queue.poll();
    proof! { assert(first == Some(8u32) && second == Some(8u32) && empty.is_none()); }
}
