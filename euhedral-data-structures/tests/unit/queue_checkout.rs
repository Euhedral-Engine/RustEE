// verus: proven
//! Capacity and role checkout through the public queue contracts.

use crate::queues::queue_utils::{MAX_SIZE, rounded_power_of_two};
use crate::queues::{
    MpmcQueue, MpscQueue, Multi, PartitionedSpscQueue, Queue, Role, SlotStorage, SpmcQueue,
    SpscQueue,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

#[verus_verify]
fn a_bounded_spsc_consumer_can_check_out_using_its_startup_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! { let tracked mut view = queue.bounded_checkout_view(3, &startup); }
    let consumer = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    proof! {
        assert(consumer matches Some(handle) ==> queue.consumer_here(&handle)
            && handle.can_use(view@));
    }
    if let Some(handle) = consumer.as_ref() {
        let reported = handle.capacity();
        proof! { assert(reported == 3); }
    }
}

#[verus_verify]
fn a_bounded_mpsc_consumer_accepts_an_empty_startup_view() {
    proof! {
        assert(3 < MAX_SIZE) by (compute);
        Multi::permits_shared_ownership();
    }
    proof_decl! { let tracked _startup; }
    let queue = {
        proof_with! { => Tracked(_startup) }
        MpscQueue::<u64>::bounded(3)
    };
    proof_decl! { let tracked mut view = ViewSeen::new(); }
    let consumer = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    proof! {
        assert(consumer matches Some(handle) ==> queue.consumer_here(&handle)
            && handle.can_use(view@));
    }
}

#[verus_verify]
#[verus_spec(with Tracked(receiving): Tracked<ViewSeen>)]
fn a_bounded_spsc_producer_can_check_out_again_after_joining_its_startup_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! {
        let tracked startup_seen = queue.bounded_producer_checkout_view(3, &startup);
        let tracked mut view = receiving.join(startup_seen);
        ThreadView::join_contains(receiving@, startup_seen@);
        assert(queue.producer_checkout_ready(view@));
    }
    let first = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    proof! { assert(queue.producer_checkout_ready(view@)); }
    if let Some(handle) = first.as_ref() {
        let reported = handle.capacity();
        proof! { assert(reported == 3); }
        let second = {
            proof_with! { Tracked(&mut view), Tracked(Some(handle)) }
            queue.try_producer()
        };
        proof! {
            assert(second.is_none());
            assert(queue.producer_checkout_ready(view@));
        }
    }
}

#[verus_verify]
#[verus_spec(with Tracked(receiving): Tracked<ViewSeen>)]
fn a_bounded_spmc_producer_can_check_out_from_an_arbitrary_view() {
    proof! {
        assert(3 < MAX_SIZE) by (compute);
        Multi::permits_shared_ownership();
    }
    proof_decl! { let tracked _startup; let tracked mut view = receiving; }
    let queue = {
        proof_with! { => Tracked(_startup) }
        SpmcQueue::<u64>::bounded(3)
    };
    let producer = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    proof! {
        assert(producer matches Some(handle) ==> queue.producer_here(&handle) && handle.can_use(view@));
        assert(queue.producer_checkout_ready(view@));
    }
}

#[verus_verify]
fn a_three_item_bound_is_reported_on_a_four_slot_ring<T, P: Role, C: Role, S: SlotStorage<T>>() {
    proof! {
        assert(3 < MAX_SIZE) by (compute);
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        lemma_pow2_unfold(2);
        rounded_power_of_two(4, 2);
    }
    let (queue, producer, consumer) = {
        proof_with! { => (_, _, _) }
        Queue::<T, P, C, S>::bounded_with_handles(3)
    };
    let bound = queue.capacity();
    let producer_limit = producer.capacity();
    let consumer_limit = consumer.capacity();
    proof! {
        assert(queue.configured_ring_slots() == 4);
        assert(bound == 3 && producer_limit == 3 && consumer_limit == 3);
    }
}

#[verus_verify]
fn handles_issued_later_report_the_original_bound() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    let queue = {
        proof_with! { => _ }
        MpmcQueue::<u64>::bounded(3)
    };
    let bound = queue.capacity();
    let producer_limit = queue.producer().capacity();
    let consumer_limit = queue.consumer().capacity();
    proof! { assert(bound == 3 && producer_limit == 3 && consumer_limit == 3); }
}

#[verus_verify]
fn unbounded_queues_and_handles_report_the_sentinel<T, P: Role, C: Role, S: SlotStorage<T>>() {
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        Queue::<T, P, C, S>::new(3)
    };
    proof! { assert(queue.starts_growing(0, start)); }
    let bound = queue.capacity();
    proof! { assert(bound == u64::MAX); }
    proof_decl! { let tracked start; }
    let (queue, producer, consumer) = {
        proof_with! { => (_, _, Tracked(start)) }
        Queue::<T, P, C, S>::new_with_handles(3)
    };
    proof! {
        assert(queue.starts_growing(0, start));
        assert(queue.issued_producer(&producer) && queue.issued_consumer(&consumer));
    }
    let bound = queue.capacity();
    let producer_limit = producer.capacity();
    let consumer_limit = consumer.capacity();
    proof! {
        assert(bound == u64::MAX);
        assert(producer_limit == bound && consumer_limit == bound);
    }

    proof! { lemma_pow2_pos((usize::BITS - 1) as nat); }
    proof_decl! { let tracked start; }
    let pooled = {
        proof_with! { => Tracked(start) }
        Queue::<T, P, C, S>::with_pool(3, 1)
    };
    proof! { assert(pooled.starts_growing(1, start)); }
    let bound = pooled.capacity();
    proof! { assert(bound == u64::MAX); }
    proof_decl! { let tracked start; }
    let (pooled, producer, consumer) = {
        proof_with! { => (_, _, Tracked(start)) }
        Queue::<T, P, C, S>::with_pool_and_handles(3, 1)
    };
    proof! {
        assert(pooled.starts_growing(1, start));
        assert(pooled.issued_producer(&producer) && pooled.issued_consumer(&consumer));
    }
    let bound = pooled.capacity();
    let producer_limit = producer.capacity();
    let consumer_limit = consumer.capacity();
    proof! {
        assert(bound == u64::MAX);
        assert(producer_limit == bound && consumer_limit == bound);
    }
}

#[verus_verify]
fn a_refused_checkout_names_a_configured_partition<T>(queue: &PartitionedSpscQueue<T>) {
    proof_decl! { let tracked producer_refusal; let tracked consumer_refusal; }
    let producer = {
        proof_with! { => (_, Tracked(producer_refusal)) }
        queue.try_producer()
    };
    proof! {
        if producer.is_none() {
            let refused = producer_refusal.unwrap();
            assert(0 <= refused.partition() < queue.configured().len());
            assert(refused.refuses_producer(queue.configured()[refused.partition()]));
        }
    }
    let consumer = {
        proof_with! { => (_, Tracked(consumer_refusal)) }
        queue.try_consumer()
    };
    proof! {
        if consumer.is_none() {
            let refused = consumer_refusal.unwrap();
            assert(0 <= refused.partition() < queue.configured().len());
            assert(refused.refuses_consumer(queue.configured()[refused.partition()]));
        }
    }
}
