// verus: proven
//! Capacity and role checkout through the public queue contracts.

use crate::queues::queue_utils::{MAX_SIZE, rounded_power_of_two};
use crate::queues::{
    CompactPointer, MP_TICKET_PERIOD, MpPublications, MpmcQueue, MpscQueue, Multi,
    PartitionedSpscQueue, PointerMpmcQueue, Queue, Role, SlotStorage, SpmcQueue, SpscQueue,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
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
        proof_with! { Ghost(false) => (_, _, _, _) }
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
        proof_with! { Ghost(false) => (Tracked(start), _) }
        Queue::<T, P, C, S>::new(3)
    };
    proof! { assert(queue.starts_growing(0, start)); }
    let bound = queue.capacity();
    proof! { assert(bound == u64::MAX); }
    proof_decl! { let tracked start; }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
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
        proof_with! { Ghost(false) => (Tracked(start), _) }
        Queue::<T, P, C, S>::with_pool(3, 1)
    };
    proof! { assert(pooled.starts_growing(1, start)); }
    let bound = pooled.capacity();
    proof! { assert(bound == u64::MAX); }
    proof_decl! { let tracked start; }
    let (pooled, producer, consumer) = {
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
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
fn cloned_multi_handles_keep_origin_and_dispatch_history() {
    proof_decl! {
        let tracked births;
        let tracked mut prod_hist;
        let tracked mut cons_hist;
    }
    let pq = {
        proof_with! { => Tracked(births) }
        crate::queues::PartitionedMpmcQueue::<u64>::with_partitions(2, 4)
    };
    let producer = {
        proof_with! { => Tracked(prod_hist) }
        pq.producer()
    };
    let consumer = {
        proof_with! { => Tracked(cons_hist) }
        pq.consumer()
    };
    let cloned_producer = producer.clone();
    let cloned_consumer = consumer.clone();
    proof_decl! {
        assert(cloned_producer.checked_out());
        assert(cloned_consumer.checked_out());
        assert(cloned_producer.producer_partitions() == producer.producer_partitions());
        assert(cloned_consumer.consumer_partitions() == consumer.consumer_partitions());
        assert(prod_hist.matches(cloned_producer.dispatch_identity(), cloned_producer.producer_partitions()));
        assert(cons_hist.matches(cloned_consumer.dispatch_identity(), cloned_consumer.consumer_partitions()));
        let tracked (mut mp_access, _mp_heads, mut mp_view) = pq.start_live_mp(0, births);
        mp_access.bind_producers(pq.configured(), producer.producer_partitions(), mp_view@);
        mp_access.bind_cloned_producers(
            producer.producer_partitions(),
            cloned_producer.producer_partitions(),
            mp_view@,
        );
    }
    let _offered = {
        proof_with! { Tracked(&mut prod_hist), Tracked(&mut mp_access), Tracked(&mut mp_view) => (_, _) }
        cloned_producer.offer(7)
    };
    let _polled = {
        proof_with! { Tracked(&mut mp_view), Tracked(&mut cons_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        cloned_consumer.poll()
    };

    proof! {
        assert(1 <= 4usize < crate::queues::queue_utils::MAX_SIZE) by (compute);
    }
    let (queue, init_p, init_c) = {
        proof_with! { Ghost(false) => _ }
        Queue::<u64, crate::queues::Multi, crate::queues::Multi>::bounded_with_handles(4)
    };
    let p_clone = init_p.clone();
    let c_clone = init_c.clone();
    let extra_p = queue.producer();
    let extra_c = queue.consumer();
    let extra_p_clone = extra_p.clone();
    let extra_c_clone = extra_c.clone();
    proof! {
        assert(p_clone == init_p);
        assert(c_clone == init_c);
        assert(queue.issued_producer(&p_clone));
        assert(queue.issued_consumer(&c_clone));
        assert(extra_p_clone == extra_p);
        assert(extra_c_clone == extra_c);
        assert(queue.issued_producer(&extra_p_clone));
        assert(queue.issued_consumer(&extra_c_clone));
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
        proof_with! { Ghost(false) => (_, _, Tracked(tagged_start), _) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (tagged_session, mut tagged_budget, tagged_obs, _tagged_head, mut tagged_view) =
            tagged_q.start_live_mp_growing(0, tagged_start);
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
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view), Tracked(None), Tracked(None)
            => Tracked(tagged_fill_rcpt)
        }
        tagged_p.fill(tagged_items)
    };
    proof! {
        assert(tagged_res == Ok::<(), u64>(()));
        assert(tagged_session.published_offer(&tagged_offer_rcpt, tagged_first));
        assert(0 <= tagged_offer_rcpt.slot_position());
        assert(tagged_moved == 3 && tagged_items@.len() == 0);
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 0, tagged_in[0]));
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 1, tagged_in[1]));
        assert(tagged_session.published_fill_at(&tagged_fill_rcpt, 2, tagged_in[2]));
        ThreadView::contains_refl(tagged_offer_rcpt.completed_at());
        tagged_session.fifo_order_offer_fill(
            create_open_invariant_credit(),
            &tagged_offer_rcpt,
            tagged_first,
            &tagged_fill_rcpt,
            3,
        );
        assert(tagged_offer_rcpt.slot_position() < tagged_fill_rcpt.slot_position(0));
        assert(tagged_fill_rcpt.slot_position(0) < tagged_fill_rcpt.slot_position(1));
        assert(tagged_fill_rcpt.slot_position(1) < tagged_fill_rcpt.slot_position(2));
    }

    proof_decl! {
        let tracked ptr_start;
        let ghost ptr_in = pointer_items@;
    }
    let (ptr_q, ptr_p, _ptr_c) = {
        proof_with! { Ghost(false) => (_, _, Tracked(ptr_start), _) }
        PointerMpmcQueue::<T>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (ptr_session, mut ptr_budget, ptr_obs, _ptr_head, mut ptr_view) =
            ptr_q.start_live_mp_growing(0, ptr_start);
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
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view), Tracked(None), Tracked(None)
            => Tracked(ptr_fill_rcpt)
        }
        ptr_p.fill(pointer_items)
    };
    proof! {
        assert(ptr_res == Ok::<(), T>(()));
        assert(ptr_session.published_offer(&ptr_offer_rcpt, pointer_first));
        assert(0 <= ptr_offer_rcpt.slot_position());
        assert(ptr_moved == 3 && pointer_items@.len() == 0);
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 0, ptr_in[0]));
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 1, ptr_in[1]));
        assert(ptr_session.published_fill_at(&ptr_fill_rcpt, 2, ptr_in[2]));
        ThreadView::contains_refl(ptr_offer_rcpt.completed_at());
        ptr_session.fifo_order_offer_fill(
            create_open_invariant_credit(),
            &ptr_offer_rcpt,
            pointer_first,
            &ptr_fill_rcpt,
            3,
        );
        assert(ptr_offer_rcpt.slot_position() < ptr_fill_rcpt.slot_position(0));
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
            tagged_q.start_live_mp_bounded(2, tagged_start);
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
            Tracked(&tagged_session), Tracked(&tagged_obs), Tracked(&mut tagged_budget), Tracked(&mut tagged_view), Tracked(None), Tracked(None)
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
        proof_with! { Ghost(false) => (_, _, Tracked(ptr_start), _) }
        PointerMpmcQueue::<T>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (ptr_session, mut ptr_budget, ptr_obs, _ptr_head, mut ptr_view) =
            ptr_q.start_live_mp_bounded_with_handles(2, ptr_start, &ptr_c);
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
            Tracked(&ptr_session), Tracked(&ptr_obs), Tracked(&mut ptr_budget), Tracked(&mut ptr_view), Tracked(None), Tracked(None)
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

/// A sole reader removes equal offers at successive positions. Producers renew
/// their shared counter space after each removal, including a handoff between
/// two fills and an intervening offer.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    requires
        old(batch1)@.len() == 2,
        old(batch2)@.len() == 2,
)]
fn external_mpmc_tagged_cycle_renewal_peer_quorum_and_fifo_ordering(
    batch1: &mut Vec<u64>,
    batch2: &mut Vec<u64>,
) {
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        Multi::permits_shared_ownership();
        let tracked start;
        let tracked initial;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(true) => (_, _, Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    let peer = producer.clone();
    proof_decl! {
        let tracked (session, mut budget, mut obs, mut head, mut view) =
            queue.start_live_mp_growing(0, start);
        let ghost init_view = view@;
        session.bind_producer(&queue, &producer);
        session.bind_cloned_producer(&producer, &peer);
        session.bind_consumer(&queue, &consumer);
        let ghost full_budget = (MP_TICKET_PERIOD - 1 - session.window()) as nat;
        assert(budget.remaining() == full_budget);
        let tracked mut r1;
        let tracked r2;
    }
    // Two consecutive offers carrying identical duplicate value `7u64`.
    let res1 = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r1)
        }
        producer.offer(7u64)
    };
    proof! {
        assert(res1 == Ok::<(), u64>(()));
        session.consumer_head_ready_monotonic(&head, init_view, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r1, 7u64, view@,
        );
        assert(r1.slot_position() == 0);
    }
    let res2 = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r2)
        }
        producer.offer(7u64)
    };
    proof_decl! {
        assert(res2 == Ok::<(), u64>(()));
        ThreadView::contains_refl(r1.completed_at());
        session.fifo_order_offer_offer(create_open_invariant_credit(), &r1, 7u64, &r2, 7u64);
        session.distinct_offer_positions(create_open_invariant_credit(), &mut r1, 7u64, &r2, 7u64);
        session.published_item_unique(create_open_invariant_credit(), &r1, 7u64, &r1, 7u64);
        session.consumer_head_ready_monotonic(&head, r1.completed_at(), view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r2, 7u64, view@,
        );
        assert(r1.slot_position() == 0 && r2.slot_position() == 1);
        assert(r1.slot_position() < r2.slot_position());
        ThreadView::contains_trans(view@, r2.started_at(), r1.completed_at());
        ThreadView::contains_trans(view@, r1.completed_at(), r1.started_at());
        let ghost before_poll1 = view@;
        session.visible_offer(&consumer, &r1, 7u64, view@);
        let tracked after_first;
        let tracked c1_deq_opt;
        let tracked head_obs1_opt;
    }
    let c1 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(&r1))
                => (_, Tracked(c1_deq_opt), Tracked(head_obs1_opt), Tracked(after_first), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(c1 == Some(7u64) && after_first.unwrap().published() == 1);
        let tracked deq1 = c1_deq_opt.tracked_unwrap();
        let tracked head_obs1 = head_obs1_opt.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq1);
        session.bind_head_observation(&consumer, &head_obs1);
        assert(deq1.position() == 0);
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq1, &r1, 7u64);

        let ghost new_floor1 = head_obs1.position();
        assert(new_floor1 == 2 * (deq1.position() + 1) && new_floor1 >= 2);
        session.head_observation_after_observer(
            create_open_invariant_credit(), &obs, &head_obs1, before_poll1,
        );
        ThreadView::contains_trans(view@, before_poll1, r1.started_at());
        session.observer_ready_monotonic(&obs, before_poll1, view@);
        session.consumer_head_ready_monotonic(&head, before_poll1, view@);
        let tracked head_obs1_for_obs = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs1, &obs, view@,
        );
        obs = session.advance_observer(create_open_invariant_credit(), obs, head_obs1_for_obs, view@);
        assert(obs.floor() == new_floor1 && obs.is_sole());
        let ghost pre_replenish = budget.remaining();
        let tracked replenished = session.slide_cycle_floor_sole(
            create_open_invariant_credit(), &mut obs, &mut head, new_floor1, view@,
        );
        assert(replenished.remaining() == new_floor1 as nat && replenished.remaining() > 0);
        budget.join_for(&session, replenished);
        assert(budget.remaining() == pre_replenish + new_floor1 as nat);
        assert(head.cycle_floor() == new_floor1);
        let tracked (obs_a, peer_obs) = session.enter_peer_observer(
            create_open_invariant_credit(), obs, view@,
        );
        assert(obs_a.floor() == new_floor1 && peer_obs.floor() == new_floor1);
        let tracked mut peer_budget = budget.split_for(&session, 100);
        let ghost after_slide1 = view@;
        let tracked rf1;
        let tracked r3;
        let tracked rf2;
    }
    let moved1 = {
        proof_with! {
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut view), Tracked(None), Tracked(None)
            => Tracked(rf1)
        }
        peer.fill(batch1)
    };
    proof! {
        session.observer_ready_monotonic(&obs_a, rf1.started_at(), view@);
    }
    let res3 = {
        proof_with! {
            Tracked(&session), Tracked(&obs_a), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r3)
        }
        producer.offer(99u64)
    };
    proof! {
        session.observer_ready_monotonic(&peer_obs, rf1.completed_at(), view@);
    }
    let moved2 = {
        proof_with! {
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut view), Tracked(None), Tracked(None)
            => Tracked(rf2)
        }
        peer.fill(batch2)
    };
    proof_decl! {
        assert(moved1 == 2 && res3 == Ok::<(), u64>(()) && moved2 == 2);
        ThreadView::contains_refl(after_slide1);
        ThreadView::contains_trans(rf1.started_at(), after_slide1, before_poll1);
        session.fifo_order_offer_fill(create_open_invariant_credit(), &r2, 7u64, &rf1, 2);
        ThreadView::contains_refl(rf1.completed_at());
        session.fifo_order_fill_offer(create_open_invariant_credit(), &rf1, 2, &r3, 99u64);
        ThreadView::contains_trans(rf2.started_at(), r3.started_at(), rf1.completed_at());
        session.fifo_order_fill_fill(create_open_invariant_credit(), &rf1, 2, &rf2, 2);
        assert(r2.slot_position() < rf1.slot_position(0));
        assert(rf1.slot_position(1) < r3.slot_position());
        assert(rf1.slot_position(1) < rf2.slot_position(0));
        ThreadView::contains_trans(view@, rf2.started_at(), r3.started_at());
        ThreadView::contains_trans(view@, r3.started_at(), rf1.started_at());
        ThreadView::contains_trans(view@, rf1.started_at(), after_slide1);
        session.consumer_head_ready_monotonic(&head, after_slide1, view@);
        session.observer_ready_monotonic(&obs_a, r3.completed_at(), view@);
        let ghost before_poll2 = view@;
        ThreadView::contains_trans(view@, after_slide1, before_poll1);
        session.visible_offer(&consumer, &r2, 7u64, view@);
        let tracked after_second;
        let tracked c2_deq_opt;
        let tracked head_obs2_opt;
    }
    let c2 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(after_first), Tracked(Some(&r2))
                => (_, Tracked(c2_deq_opt), Tracked(head_obs2_opt), Tracked(after_second), _)
        }
        consumer.poll()
    };
    proof_decl! {
        let ghost after_poll2 = view@;
        session.observer_ready_monotonic(&obs_a, before_poll2, after_poll2);
    }
    let _sampled_head = {
        proof_with! {
            Tracked(&session), Tracked(&obs_a), Tracked(&mut view)
            => _
        }
        producer.mp_observe_head()
    };
    proof! {
        assert(c2 == Some(7u64) && after_second.unwrap().published() == 2);
        let tracked deq2 = c2_deq_opt.tracked_unwrap();
        let tracked head_obs2 = head_obs2_opt.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq2);
        assert(deq2.position() == 1);
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq2, &r2, 7u64);
        session.bind_head_observation(&consumer, &head_obs2);
        let ghost new_floor2 = head_obs2.position();
        session.head_observation_after_observer(
            create_open_invariant_credit(), &obs_a, &head_obs2, before_poll2,
        );
        session.head_observation_after_observer(
            create_open_invariant_credit(), &peer_obs, &head_obs2, before_poll2,
        );
        assert(new_floor1 <= 2 * deq2.position() && new_floor2 == 2 * (deq2.position() + 1));
        assert(new_floor1 == 2 && new_floor2 == 4);
        ThreadView::contains_trans(view@, after_poll2, before_poll2);
        ThreadView::contains_trans(view@, after_poll2, head_obs2.seen_at());
        session.consumer_head_ready_monotonic(&head, before_poll2, view@);
        session.observer_ready_monotonic(&peer_obs, before_poll2, view@);
        let tracked head_obs2_a = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs2, &obs_a, view@,
        );
        let tracked head_obs2_peer = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs2, &peer_obs, view@,
        );
        let tracked obs_a2 = session.advance_observer(
            create_open_invariant_credit(), obs_a, head_obs2_a, view@,
        );
        let tracked peer_obs2 = session.advance_observer(
            create_open_invariant_credit(), peer_obs, head_obs2_peer, view@,
        );
        assert(obs_a2.floor() == new_floor2 && peer_obs2.floor() == new_floor2);
        let tracked (obs_a3, peer_obs3, replenished2) = session.slide_cycle_floor_pair(
            create_open_invariant_credit(), obs_a2, peer_obs2, &mut head, new_floor2, view@,
        );
        assert(replenished2.remaining() == (new_floor2 - new_floor1) as nat && replenished2.remaining() > 0);
        budget.join_for(&session, replenished2);
        budget.join_for(&session, peer_budget);
        let tracked retired = session.leave_observer(
            create_open_invariant_credit(), peer_obs3, view@,
        );
        let tracked sole_again = session.reclaim_observer_share(
            create_open_invariant_credit(), obs_a3, retired, view@,
        );
        assert(sole_again.is_sole() && sole_again.floor() == new_floor2);
    }
}

/// After the first poll, a peer fills two compact slots, the first
/// producer offers another value, and the peer fills two more. One drain
/// must deliver the remaining six values in their physical ticket order.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    requires old(batch)@.len() == 2, old(trailing)@.len() == 2,
)]
fn external_mpmc_pointer_cycle_renewal_and_fifo_ordering<T: CompactPointer>(
    first: T,
    second: T,
    batch: &mut Vec<T>,
    middle: T,
    trailing: &mut Vec<T>,
) {
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        Multi::permits_shared_ownership();
        let tracked start;
        let tracked initial;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(true) => (_, _, Tracked(start), Tracked(initial)) }
        PointerMpmcQueue::<T>::new_with_handles(2)
    };
    let peer = producer.clone();
    proof_decl! {
        let tracked (session, mut budget, mut obs, mut head, mut view) =
            queue.start_live_mp_growing(0, start);
        let ghost init_view = view@;
        session.bind_producer(&queue, &producer);
        session.bind_cloned_producer(&producer, &peer);
        session.bind_consumer(&queue, &consumer);
        let tracked r1;
        let tracked r2;
    }
    let res1 = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r1)
        }
        producer.offer(first)
    };
    proof! {
        assert(res1 == Ok::<(), T>(()));
        session.consumer_head_ready_monotonic(&head, init_view, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r1, first, view@,
        );
        assert(r1.slot_position() == 0);
    }
    let res2 = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r2)
        }
        producer.offer(second)
    };
    proof_decl! {
        assert(res2 == Ok::<(), T>(()));
        ThreadView::contains_refl(r1.completed_at());
        session.fifo_order_offer_offer(create_open_invariant_credit(), &r1, first, &r2, second);
        assert(r1.slot_position() < r2.slot_position());
        ThreadView::contains_trans(view@, r2.started_at(), r1.completed_at());
        session.consumer_head_ready_monotonic(&head, r1.completed_at(), view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r2, second, view@,
        );
        assert(r2.slot_position() == 1);
        let ghost before_poll = view@;
        session.visible_offer(&consumer, &r1, first, view@);
        let tracked after_first;
        let tracked c1_deq_opt;
        let tracked head_obs1_opt;
    }
    let c1 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(&r1))
                => (_, Tracked(c1_deq_opt), Tracked(head_obs1_opt), Tracked(after_first), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(c1 == Some(first) && after_first.unwrap().published() == 1);
        let tracked deq1 = c1_deq_opt.tracked_unwrap();
        let tracked head_obs1 = head_obs1_opt.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq1);
        session.bind_head_observation(&consumer, &head_obs1);
        assert(deq1.position() == 0);
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq1, &r1, first);

        let ghost new_floor = head_obs1.position();
        assert(new_floor == 2 * (deq1.position() + 1) && new_floor >= 2);
        session.head_observation_after_observer(
            create_open_invariant_credit(), &obs, &head_obs1, before_poll,
        );
        session.observer_ready_monotonic(&obs, before_poll, view@);
        session.consumer_head_ready_monotonic(&head, before_poll, view@);
        let tracked head_obs1_for_obs = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs1, &obs, view@,
        );
        obs = session.advance_observer(create_open_invariant_credit(), obs, head_obs1_for_obs, view@);
        let tracked replenished = session.slide_cycle_floor_sole(
            create_open_invariant_credit(), &mut obs, &mut head, new_floor, view@,
        );
        assert(replenished.remaining() == new_floor as nat && replenished.remaining() > 0);
        budget.join_for(&session, replenished);
        let tracked head_obs_for_peer = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs1, &obs, view@,
        );
        let tracked (obs_a, peer_obs) = session.enter_peer_observer_at_head(
            create_open_invariant_credit(), obs, head_obs_for_peer, view@,
        );
        assert(new_floor == 2 && peer_obs.floor() == 2);
        let tracked mut peer_budget = budget.split_for(&session, 100);
        let ghost after_slide = view@;
        let ghost input = batch@;
        let ghost tail = trailing@;
        let tracked rf1;
        let tracked r3;
        let tracked rf2;
    }
    let moved1 = {
        proof_with! {
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut view), Tracked(None), Tracked(None)
            => Tracked(rf1)
        }
        peer.fill(batch)
    };
    proof! {
        session.observer_ready_monotonic(&obs_a, rf1.started_at(), view@);
    }
    let res3 = {
        proof_with! {
            Tracked(&session), Tracked(&obs_a), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(r3)
        }
        producer.offer(middle)
    };
    proof! {
        session.observer_ready_monotonic(&peer_obs, rf1.completed_at(), view@);
    }
    let moved2 = {
        proof_with! {
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut view), Tracked(None), Tracked(None)
            => Tracked(rf2)
        }
        peer.fill(trailing)
    };
    proof_decl! {
        assert(moved1 == 2 && res3 == Ok::<(), T>(()) && moved2 == 2);
        ThreadView::contains_refl(after_slide);
        ThreadView::contains_trans(rf1.started_at(), after_slide, before_poll);
        session.fifo_order_offer_fill(create_open_invariant_credit(), &r2, second, &rf1, 2);
        ThreadView::contains_refl(rf1.completed_at());
        session.fifo_order_fill_offer(create_open_invariant_credit(), &rf1, 2, &r3, middle);
        ThreadView::contains_trans(rf2.started_at(), r3.started_at(), rf1.completed_at());
        session.fifo_order_fill_fill(create_open_invariant_credit(), &rf1, 2, &rf2, 2);
        assert(r2.slot_position() < rf1.slot_position(0));
        assert(rf1.slot_position(1) < r3.slot_position());
        assert(rf1.slot_position(1) < rf2.slot_position(0));
        ThreadView::contains_trans(view@, rf2.started_at(), r3.started_at());
        ThreadView::contains_trans(view@, r3.started_at(), rf1.started_at());
        ThreadView::contains_trans(view@, rf1.started_at(), after_slide);
        session.consumer_head_ready_monotonic(&head, after_slide, view@);
        ThreadView::contains_refl(r3.completed_at());
        session.fifo_order_offer_fill(create_open_invariant_credit(), &r3, middle, &rf2, 2);
        assert(r3.slot_position() < rf2.slot_position(0));
        budget.join_for(&session, peer_budget);
        session.fill_position_budget_bound(create_open_invariant_credit(), &head, &budget, &rf2, 2, view@);
        assert(rf1.slot_position(0) < rf1.slot_position(1));
        assert(rf2.slot_position(0) < rf2.slot_position(1) <= 6);
        assert(rf1.slot_position(0) == 2 && rf1.slot_position(1) == 3 && r3.slot_position() == 4);
        assert(rf2.slot_position(0) == 5 && rf2.slot_position(1) == 6);
        assert(batch@.len() == 0 && trailing@.len() == 0);
        ThreadView::contains_trans(view@, after_slide, before_poll);
        ThreadView::contains_trans(view@, rf2.started_at(), rf1.completed_at());
        let tracked mut pubs = MpPublications::empty();
        session.visible_offer(&consumer, &r2, second, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r2, view@);
        session.fill_publication(&rf1, 0, input[0]);
        ThreadView::contains_trans(view@, rf1.completed_at(), rf1.publication_at(0));
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &rf1, 0, input[0], view@);
        session.fill_publication(&rf1, 1, input[1]);
        ThreadView::contains_trans(view@, rf1.completed_at(), rf1.publication_at(1));
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &rf1, 1, input[1], view@);
        session.visible_offer(&consumer, &r3, middle, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r3, view@);
        session.fill_publication(&rf2, 0, tail[0]);
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &rf2, 0, tail[0], view@);
        session.fill_publication(&rf2, 1, tail[1]);
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &rf2, 1, tail[1], view@);
        let ghost visible = view@;
        let tracked deqs;
        let ghost items;
        let tracked next;
        let tracked miss;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(after_first), Tracked(Some(pubs))
                => (_, Tracked(deqs), _, Ghost(items), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_item: T| {}, 6)
    };
    proof! {
        if count < 6 {
            assert(pubs.visible(&consumer, 1 + count as int, visible));
            assert(false);
        }
        assert(count == 6 && next.unwrap().published() == 7 && miss.is_none());
        let tracked deq0 = deqs.tracked_borrow(0);
        session.bind_dequeue(&consumer, deq0);
        session.dequeued_matches_offer(create_open_invariant_credit(), deq0, &r2, second);
        assert(deq0.position() == 1 && items[0] == second);
        let tracked deq1 = deqs.tracked_borrow(1);
        session.bind_dequeue(&consumer, deq1);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq1, &rf1, 0, input[0]);
        assert(deq1.position() == 2 && items[1] == input[0]);
        let tracked deq2 = deqs.tracked_borrow(2);
        session.bind_dequeue(&consumer, deq2);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq2, &rf1, 1, input[1]);
        assert(deq2.position() == 3 && items[2] == input[1]);
        let tracked deq3 = deqs.tracked_borrow(3);
        session.bind_dequeue(&consumer, deq3);
        session.dequeued_matches_offer(create_open_invariant_credit(), deq3, &r3, middle);
        assert(deq3.position() == 4 && items[3] == middle);
        let tracked deq4 = deqs.tracked_borrow(4);
        session.bind_dequeue(&consumer, deq4);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq4, &rf2, 0, tail[0]);
        assert(deq4.position() == 5 && items[4] == tail[0]);
        let tracked deq5 = deqs.tracked_borrow(5);
        session.bind_dequeue(&consumer, deq5);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq5, &rf2, 1, tail[1]);
        assert(deq5.position() == 6 && items[5] == tail[1]);
        assert(items =~= seq![second] + input + seq![middle] + tail);
    }
}
