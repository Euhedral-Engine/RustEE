// verus: proven
//! Capacity and role checkout through the public queue contracts.

use crate::queues::queue_utils::{MAX_SIZE, rounded_power_of_two};
use crate::queues::{
    CompactPointer, MpmcQueue, MpscQueue, Multi, PartitionedSpscQueue, PointerMpmcQueue, Queue,
    Role, SlotStorage, SpmcQueue, SpscQueue,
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

#[verus_verify]
#[verus_spec(
    requires
        old(tagged_items)@.len() == 3,
        old(pointer_items)@.len() == 3,
)]
fn external_unbounded_mpmc_offer_and_fill_verify_for_tagged_and_pointer_slots<T: CompactPointer>(
    tagged_first: u64,
    tagged_items: &mut Vec<u64>,
    pointer_first: T,
    pointer_items: &mut Vec<T>,
) {
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked tagged_start;
        let ghost tagged_in = tagged_items@;
    }
    let (tagged_q, tagged_p, _tagged_c) = {
        proof_with! { => (_, _, Tracked(tagged_start)) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (tagged_session, mut tagged_budget, tagged_obs, _tagged_head, mut tagged_view) =
            tagged_q.start_live_mp_growing(0, 2, tagged_start, 100, 200);
        tagged_session.bind_producer(&tagged_q, &tagged_p);
        let tracked tagged_offer_rcpt;
        let tracked tagged_fill_rcpt;
    }
    let tagged_res = {
        proof_with! {
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view)
            => Tracked(tagged_offer_rcpt)
        }
        tagged_p.offer(tagged_first)
    };
    let tagged_moved = {
        proof_with! {
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view)
            => Tracked(tagged_fill_rcpt)
        }
        tagged_p.fill(tagged_items)
    };
    proof! {
        assert(tagged_res == Ok::<(), u64>(()));
        assert(tagged_session.published_offer(&tagged_offer_rcpt, tagged_first));
        assert(tagged_moved == 3 && tagged_items@.len() == 0);
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 0, tagged_in[0]));
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 1, tagged_in[1]));
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 2, tagged_in[2]));
        assert(tagged_fill_rcpt.slot_position(0) < tagged_fill_rcpt.slot_position(1));
        assert(tagged_fill_rcpt.slot_position(1) < tagged_fill_rcpt.slot_position(2));
    }

    proof_decl! {
        let tracked ptr_start;
        let ghost ptr_in = pointer_items@;
    }
    let (ptr_q, ptr_p, _ptr_c) = {
        proof_with! { => (_, _, Tracked(ptr_start)) }
        PointerMpmcQueue::<T>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (ptr_session, mut ptr_budget, ptr_obs, _ptr_head, mut ptr_view) =
            ptr_q.start_live_mp_growing(0, 2, ptr_start, 300, 400);
        ptr_session.bind_producer(&ptr_q, &ptr_p);
        let tracked ptr_offer_rcpt;
        let tracked ptr_fill_rcpt;
    }
    let ptr_res = {
        proof_with! {
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view)
            => Tracked(ptr_offer_rcpt)
        }
        ptr_p.offer(pointer_first)
    };
    let ptr_moved = {
        proof_with! {
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view)
            => Tracked(ptr_fill_rcpt)
        }
        ptr_p.fill(pointer_items)
    };
    proof! {
        assert(ptr_res == Ok::<(), T>(()));
        assert(ptr_session.published_offer(&ptr_offer_rcpt, pointer_first));
        assert(ptr_moved == 3 && pointer_items@.len() == 0);
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 0, ptr_in[0]));
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 1, ptr_in[1]));
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 2, ptr_in[2]));
        assert(ptr_fill_rcpt.slot_position(0) < ptr_fill_rcpt.slot_position(1));
        assert(ptr_fill_rcpt.slot_position(1) < ptr_fill_rcpt.slot_position(2));
    }
}

#[verus_verify]
#[verus_spec(
    requires
        old(tagged_items)@.len() == 2,
        old(pointer_items)@.len() == 2,
)]
fn external_bounded_mpmc_offer_and_fill_verify_for_tagged_and_pointer_slots<T: CompactPointer>(
    tagged_item: u64,
    tagged_items: &mut Vec<u64>,
    pointer_item: T,
    pointer_items: &mut Vec<T>,
) {
    proof_decl! {
        assert(2 < MAX_SIZE) by (compute);
        let tracked tagged_start;
        let ghost tagged_in = tagged_items@;
    }
    let tagged_q = {
        proof_with! { => Tracked(tagged_start) }
        MpmcQueue::<u64>::bounded(2)
    };
    let tagged_p = tagged_q.producer();
    proof_decl! {
        let tracked (tagged_session, mut tagged_budget, tagged_obs, _tagged_head, mut tagged_view) =
            tagged_q.start_live_mp_bounded(2, tagged_start, 100, 200);
        tagged_session.bind_producer(&tagged_q, &tagged_p);
        let tracked tagged_offer_rcpt;
        let tracked tagged_fill_rcpt;
    }
    let tagged_res = {
        proof_with! {
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view)
            => Tracked(tagged_offer_rcpt)
        }
        tagged_p.offer(tagged_item)
    };
    let tagged_moved = {
        proof_with! {
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view)
            => Tracked(tagged_fill_rcpt)
        }
        tagged_p.fill(tagged_items)
    };
    proof! {
        match tagged_res {
            Ok(()) => assert(tagged_session.published_offer(&tagged_offer_rcpt, tagged_item)),
            Err(back) => assert(back == tagged_item),
        }
        assert(0 <= tagged_moved <= 2);
        assert(tagged_items@ == tagged_in.skip(tagged_moved as int));
    }

    proof_decl! {
        let tracked ptr_start;
        let ghost ptr_in = pointer_items@;
    }
    let (ptr_q, ptr_p, ptr_c) = {
        proof_with! { => (_, _, Tracked(ptr_start)) }
        PointerMpmcQueue::<T>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (ptr_session, mut ptr_budget, ptr_obs, _ptr_head, mut ptr_view) =
            ptr_q.start_live_mp_bounded_with_handles(2, ptr_start, &ptr_c, 300, 400);
        ptr_session.bind_producer(&ptr_q, &ptr_p);
        let tracked ptr_offer_rcpt;
        let tracked ptr_fill_rcpt;
    }
    let ptr_res = {
        proof_with! {
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view)
            => Tracked(ptr_offer_rcpt)
        }
        ptr_p.offer(pointer_item)
    };
    let ptr_moved = {
        proof_with! {
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view)
            => Tracked(ptr_fill_rcpt)
        }
        ptr_p.fill(pointer_items)
    };
    proof! {
        match &ptr_res {
            Ok(()) => assert(ptr_session.published_offer(&ptr_offer_rcpt, pointer_item)),
            Err(back) => assert(*back == pointer_item),
        }
        assert(0 <= ptr_moved <= 2);
        assert(pointer_items@ == ptr_in.skip(ptr_moved as int));
    }
}
