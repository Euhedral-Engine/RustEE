// verus: proven
//! Both public constructors deliver the original bounded activation permissions.

use super::chunk::{compact_payload, tagged_payload};
use super::queue_utils::MAX_SIZE;
use super::{CompactPointer, PointerSlot, Queue, Single};
use vstd::prelude::*;

#[verus_verify]
fn the_bounded_constructor_delivers_the_slot_and_cursor_permissions() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        Queue::<u64, Single, Single>::bounded(3)
    };
    proof! {
        assert(queue.requested_bounded_capacity() == Some(3));
        queue.bound_start_at_core(3, &start);
        let tracked (_, producer, head, _, _, _) = queue.arc().into_bounded_start(3, start);
        assert(producer.positions().head == head.word().loc());
        assert(producer.positions().tail == 0);
    }
}

#[verus_verify]
fn the_handles_constructor_delivers_the_slot_and_cursor_permissions() {
    proof! { assert(5 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked _producer_seen;
        let tracked _consumer_seen;
        let tracked start;
    }
    let (queue, _producer, _consumer) = {
        proof_with! { => (Tracked(_producer_seen), Tracked(_consumer_seen), Tracked(start)) }
        Queue::<u64, Single, Single>::bounded_with_handles(5)
    };
    proof! {
        assert(queue.requested_bounded_capacity() == Some(5));
        queue.bound_start_at_core(5, &start);
        let tracked (_, producer, head, _, _, _) = queue.arc().into_bounded_start(5, start);
        assert(producer.positions().head == head.word().loc());
        assert(producer.positions().window == 10);
    }
}

#[verus_verify]
fn the_compact_constructor_activates_the_original_slot_histories<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        Queue::<T, Single, Single, PointerSlot<T>>::bounded(3)
    };
    proof! {
        queue.bound_start_at_core(3, &start);
        compact_payload::physical::check_initial_activation(&queue.arc(), 3, start);
    }
}

#[verus_verify]
fn the_tagged_handles_constructor_activates_the_original_slots_and_value_cells() {
    proof! { assert(5 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked _producer_seen;
        let tracked _consumer_seen;
        let tracked start;
    }
    let (queue, _producer, _consumer) = {
        proof_with! { => (Tracked(_producer_seen), Tracked(_consumer_seen), Tracked(start)) }
        Queue::<u64, Single, Single>::bounded_with_handles(5)
    };
    proof! {
        queue.bound_start_at_core(5, &start);
        tagged_payload::physical::check_initial_activation(&queue.arc(), 5, start);
    }
}
