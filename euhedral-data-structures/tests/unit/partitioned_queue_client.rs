// verus: proven
//! External-module constructor-rooted client exercising the public partitioned queue contracts
//! across all four role combinations (`Spsc`, `Spmc`, `Mpsc`, `Mpmc`) for both `TaggedSlot` and
//! `PointerSlot` storage.
//!
//! Imported at crate root outside `crate::queues` so every specification, dispatch history,
//! callback receipt, clear receipt, and live multi-producer session verified here relies solely on
//! `crate::queues::*` public exports.

use crate::queues::partitioned::sample_sum;
use crate::queues::{
    CompactPointer, Dispatch, MpPublications, PartitionedMpAccess, PartitionedMpmcQueue,
    PartitionedMpscQueue, PartitionedPointerMpmcQueue, PartitionedPointerMpscQueue,
    PartitionedPointerSpmcQueue, PartitionedPointerSpscQueue, PartitionedSpmcQueue,
    PartitionedSpscQueue, Queue,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

/// Exercises `PartitionedSpscQueue<u64>` and `PartitionedPointerSpscQueue<T>` through
/// `new`, `with_partitions_and_handles`, `with_pool_and_handles`, `try_producer`, `try_consumer`,
/// `iter_partitions`, `size`, `size_long`, `is_empty`, `is_empty_partition`, `offer_to` (in-range
/// and out-of-bounds), `offer_seeded`, `offer`, `poll_partition`, `poll`, `peek_partition`,
/// `peek`, `drain_partition`, `drain_partition_while`, `drain`, `drain_from`, `drain_while`,
/// `drain_all`, `clear_partition`, `clear`, and `into_partitions`.
#[verus_verify(spinoff_prover)]
fn partitioned_spsc_tagged_and_pointer_client<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! { let tracked mut poll_view = ViewSeen::new(); }
    // 1. Multi-partition tagged SPSC via with_partitions_and_handles.
    proof_decl! {
        let tracked histories;
        let tracked _births;
    }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(_births), _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut p_hist, mut c_hist) = histories;
        assert(queue.configured().len() == 2);
        assert(queue.configured().no_duplicates());
        assert(producer.checked_out() && consumer.checked_out());
        assert(p_hist.matches(producer.dispatch_identity(), producer.producer_partitions()));
        assert(c_hist.matches(consumer.dispatch_identity(), consumer.consumer_partitions()));
        let ghost p_parts = producer.producer_partitions();
        let ghost c_parts = consumer.consumer_partitions();
    }

    let count = queue.partitions();
    let cap = queue.capacity();
    let pooled = {
        proof_with! { => _ }
        queue.max_pooled_chunks()
    };
    let mut iter = queue.iter_partitions();
    let iter_p0 = iter.next();
    let iter_p1 = iter.next();
    let iter_end = iter.next();
    proof_decl! { let tracked mut measurements = ViewSeen::new(); }
    let sz0 = {
        proof_with! { Tracked(&mut measurements), Tracked(None) => (_, _) }
        queue.size(0)
    };
    let sz_oob = {
        proof_with! { Tracked(&mut measurements), Tracked(None) => (_, _) }
        queue.size(5)
    };
    let empty0 = {
        proof_with! { Tracked(&mut measurements), Tracked(None) => (_, _) }
        queue.is_empty_partition(0)
    };
    let total_sz = {
        proof_with! { Tracked(&mut measurements), Tracked(None) => (_, _) }
        queue.size_long()
    };
    let _all_empty = {
        proof_with! { Tracked(&mut measurements), Tracked(None) => (_, _) }
        queue.is_empty()
    };
    proof! {
        assert(count == 2 && cap == u64::MAX && pooled == 0);
        assert(iter_p0.is_some() && iter_p1.is_some() && iter_end.is_none());
        assert(sz0.is_some() && sz_oob.is_none() && empty0.is_some());
        assert(total_sz <= u64::MAX);
    }

    // Valid offer_to produces SpscEnqueue receipt and appends Dispatch::Offer.
    proof_decl! {
        let ghost obs_offer0;
        let tracked enq0_opt;
    }
    let res0 = {
        proof_with! { Tracked(&mut p_hist) => (Ghost(obs_offer0), Tracked(enq0_opt)) }
        producer.offer_to(0, 11)
    };
    proof! {
        assert(res0 == Ok(()));
        assert(p_hist.events() == seq![Dispatch::Offer {
            offer_handle: p_parts[0],
            offer_item: 11u64,
            offer_result: Ok(()),
        }]);
        assert(enq0_opt matches Some(enq0) && enq0.item() == 11u64);
    }

    // Out-of-bounds offer_to refuses item intact without touching dispatch history.
    proof_decl! {
        let ghost p_before_oob = p_hist.events();
        let ghost obs_oob;
        let tracked enq_oob;
    }
    let res_oob = {
        proof_with! { Tracked(&mut p_hist) => (Ghost(obs_oob), Tracked(enq_oob)) }
        producer.offer_to(3, 99)
    };
    proof! {
        assert(res_oob == Err(99u64));
        assert(obs_oob.is_none() && enq_oob.is_none());
        assert(p_hist.events() == p_before_oob);
    }

    // Seeded and randomized offers.
    proof_decl! {
        let ghost obs_seeded;
        let tracked enq_seeded;
    }
    let res_seeded = {
        proof_with! { Tracked(&mut p_hist) => (Ghost(obs_seeded), Tracked(enq_seeded)) }
        producer.offer_seeded(0x8000_0000_0000_0000u64, 22)
    };
    proof! {
        assert(res_seeded == Ok(()));
        assert(obs_seeded.is_some() && obs_seeded.unwrap().0 == 1);
        assert(enq_seeded matches Some(enq) && enq.item() == 22u64);
    }
    proof_decl! {
        let ghost p_before_rand = p_hist.events();
        let ghost obs_rand;
        let tracked enq_rand;
    }
    let res_rand = {
        proof_with! { Tracked(&mut p_hist) => (Ghost(obs_rand), Tracked(enq_rand)) }
        producer.offer(33)
    };
    proof! {
        assert(res_rand == Ok(()));
        assert(obs_rand.1.is_some() && enq_rand.is_some());
        assert(p_hist.events().len() == p_before_rand.len() + 2);
        assert(p_hist.events()[p_before_rand.len() as int] == Dispatch::Seed { seed: obs_rand.0 });
    }

    // Single-consumer peek, peek_partition, poll_partition, poll, drains, clears, into_partitions.
    proof_decl! { let ghost _pk_part_obs; }
    let _pk0 = {
        proof_with! { Tracked(&poll_view), Tracked(&mut c_hist), Tracked(None) => (Ghost(_pk_part_obs), _) }
        consumer.peek_partition(0)
    };
    proof_decl! { let ghost _pk_scan_obs; }
    let _pk_any = {
        proof_with! { Tracked(&poll_view), Tracked(&mut c_hist), Tracked(None) => (Ghost(_pk_scan_obs), _, _) }
        consumer.peek()
    };
    proof_decl! { let ghost _poll0_obs; }
    let _polled0 = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (Ghost(_poll0_obs), _) }
        consumer.poll_partition(0)
    };
    proof_decl! { let ghost _poll_any_obs; }
    let _polled_any = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (Ghost(_poll_any_obs), _) }
        consumer.poll()
    };
    let dp = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain_partition(0, |_v: u64| {}, 2)
    };
    let dpw = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain_partition_while(1, |_v: u64| {}, |v: &u64| *v >= 30, 2)
    };
    let d1 = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain(|_v: u64| {}, 2)
    };
    let df = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain_from(|_v: u64| {}, 2, 1)
    };
    let dw = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain_while(|_v: u64| {}, |v: &u64| *v == 0, 2)
    };
    let _da = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
        consumer.drain_all(|_v: u64| {})
    };
    let cleared1 = {
        proof_with! { Tracked(ViewSeen::new()), Tracked(None), Tracked(&mut c_hist) => (_, _) }
        consumer.clear_partition(1)
    };
    let cleared_oob = {
        proof_with! { Tracked(ViewSeen::new()), Tracked(None), Tracked(&mut c_hist) => (_, _) }
        consumer.clear_partition(9)
    };
    {
        proof_with! { Tracked(ViewSeen::new()), Tracked(Map::tracked_empty()), Tracked(&mut c_hist) => (_, _) }
        consumer.clear();
    }
    let parts_out = consumer.into_partitions();
    proof! {
        assert(dp matches Some(n) && n <= 2);
        assert(dpw matches Some(n) && n <= 2);
        assert(d1 <= 2 && df <= 2 && dw <= 2);
        assert(cleared1 && !cleared_oob);
        assert(parts_out@.len() == 2);
        assert(parts_out@[0].same_handle_as(&c_parts[0]));
        assert(parts_out@[1].same_handle_as(&c_parts[1]));
    }

    // 2. Pointer SPSC via new + try_producer + try_consumer, plus with_pool_and_handles.
    proof_decl! { let tracked _ptr_births; }
    let ptr_q = {
        proof_with! { => Tracked(_ptr_births) }
        PartitionedPointerSpscQueue::<T>::new(4)
    };
    proof_decl! {
        let tracked ptr_p_hist_opt;
        let tracked _ptr_p_refusal;
        let tracked ptr_c_hist_opt;
        let tracked _ptr_c_refusal;
    }
    let ptr_p_opt = {
        proof_with! { => (Tracked(ptr_p_hist_opt), Tracked(_ptr_p_refusal)) }
        ptr_q.try_producer()
    };
    let ptr_c_opt = {
        proof_with! { => (Tracked(ptr_c_hist_opt), Tracked(_ptr_c_refusal)) }
        ptr_q.try_consumer()
    };
    if ptr_p_opt.is_some() && ptr_c_opt.is_some() {
        let mut ptr_p = ptr_p_opt.unwrap();
        let mut ptr_c = ptr_c_opt.unwrap();
        proof_decl! {
            let tracked mut ptr_p_hist = ptr_p_hist_opt.tracked_unwrap();
            let tracked mut ptr_c_hist = ptr_c_hist_opt.tracked_unwrap();
        }
        let r_p0 = {
            proof_with! { Tracked(&mut ptr_p_hist) => (_, _) }
            ptr_p.offer_to(0, p0)
        };
        let _r_p1 = {
            proof_with! { Tracked(&mut ptr_p_hist) => (_, _) }
            ptr_p.offer(p1)
        };
        let _pk = {
            proof_with! { Tracked(&poll_view), Tracked(&mut ptr_c_hist), Tracked(None) => (_, _, _) }
            ptr_c.peek()
        };
        let _polled = {
            proof_with! { Tracked(&mut poll_view), Tracked(&mut ptr_c_hist), Tracked(None) => (_, _) }
            ptr_c.poll()
        };
        {
            proof_with! { Tracked(ViewSeen::new()), Tracked(Map::tracked_empty()), Tracked(&mut ptr_c_hist) => (_, _) }
            ptr_c.clear();
        }
        proof! { assert(r_p0 == Ok::<(), T>(())); }
    } else {
        let _ = (p0, p1);
    }

    proof! { Queue::<u64, crate::queues::Single, crate::queues::Single>::small_pool_limit_supported(4); }
    let (pooled_q, _pooled_p, _pooled_c) = {
        proof_with! { Ghost(false) => (_, _, _) }
        PartitionedSpscQueue::<u64>::with_pool_and_handles(2, 4, 4)
    };
    let pooled_limit = {
        proof_with! { => _ }
        pooled_q.max_pooled_chunks()
    };
    proof! { assert(pooled_q.configured().len() == 2 && pooled_limit == 4); }
}

/// Exercises `PartitionedSpmcQueue<u64>` and `PartitionedPointerSpmcQueue<T>`:
/// single-producer offers + cloned multi-consumer `poll`, `peek_partition_with::<R>`,
/// `peek_with::<R>` (preserving callback across empty partitions + `call_ensures`),
/// `drain_partition`, `drain_partition_while`, `drain`, `drain_while`, `drain_all`,
/// `clear_partition`, `clear` (with `ClearReceipt`), and `into_partitions`.
#[verus_verify(spinoff_prover)]
fn partitioned_spmc_tagged_and_pointer_client<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! { let tracked mut poll_view = ViewSeen::new(); }
    proof_decl! {
        let tracked histories;
        let tracked _births;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(_births), _) }
        PartitionedSpmcQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    let consumer2 = consumer.clone();
    proof_decl! {
        let tracked (mut p_hist, mut c_hist) = histories;
        assert(consumer2.checked_out());
        assert(consumer2.consumer_partitions() == consumer.consumer_partitions());
        assert(c_hist.matches(consumer2.dispatch_identity(), consumer2.consumer_partitions()));
    }

    let ok0 = {
        proof_with! { Tracked(&mut p_hist) => (_, _) }
        producer.offer_to(0, 100)
    };
    let ok1 = {
        proof_with! { Tracked(&mut p_hist) => (_, _) }
        producer.offer_to(1, 200)
    };
    let ok2 = {
        proof_with! { Tracked(&mut p_hist) => (_, _) }
        producer.offer(300)
    };
    proof! { assert(ok0 == Ok(()) && ok1 == Ok(()) && ok2 == Ok(())); }

    // Explicit single-type-arg turbofish peek_partition_with::<u64> and peek_with::<u64>.
    let look_part = verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } };
    let peeked_part = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.peek_partition_with::<u64>(0, look_part)
    };
    proof! {
        if peeked_part is Some {
            let r = peeked_part->Some_0;
            let v = choose|v: &u64| #[trigger] call_ensures(look_part, (v,), r);
            assert(r == *v);
        }
    }

    let look_any = verus_exec_expr! { |x: &u64| -> (res: bool) ensures res == (*x >= 0) { true } };
    let peeked_any = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.peek_with::<bool>(look_any)
    };
    proof! {
        if peeked_any is Some {
            let r = peeked_any->Some_0;
            let v = choose|v: &u64| #[trigger] call_ensures(look_any, (v,), r);
            assert(r == (*v >= 0) && r);
        }
    }

    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked receipt;
        crate::queues::Single::requires_exclusive_ownership();
        consumer2.shared_consumers();
        let ghost handle = consumer2.consumer_partitions()[0];
        queue.partition_ready(0);
        handle.bind_spsc_ready_from_queue(&queue.configured()[0]);
    }
    let polled0 = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, Tracked(receipt), _) }
        consumer2.poll_partition(0)
    };
    proof! {
        let visit = receipt.unwrap();
        let read = visit.read.unwrap();
        assert(read.spsc_issued_for(&handle, visit.before, visit.after));
        assert(read.item() == polled0);
        assert(polled0.is_none() == (read.busy() || read.unavailable()));
        assert(read.busy() == read.position().is_none());
        if polled0.is_some() {
            assert(read.position() == Some(visit.spsc.unwrap().ticket()));
            assert(poll_view@.contains(visit.spsc.unwrap().published_view()));
        }
    }
    let _polled = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.poll()
    };
    let dp = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.drain_partition(1, |_v: u64| {}, 2)
    };
    let dpw = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.drain_partition_while(0, |_v: u64| {}, |v: &u64| *v >= 250, 2)
    };
    let d = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.drain(|_v: u64| {}, 2)
    };
    let dw = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.drain_while(|_v: u64| {}, |v: &u64| *v == 0, 2)
    };
    let _da = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.drain_all(|_v: u64| {})
    };
    proof_decl! {
        let ghost clear_p_obs;
        let tracked clear_p_receipt;
        let ghost clear_all_obs;
        let tracked clear_all_receipt;
    }
    let cleared_part = {
        proof_with! { Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (Ghost(clear_p_obs), Tracked(clear_p_receipt), _) }
        consumer.clear_partition(0)
    };
    let cleared_all = {
        proof_with! { Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(Map::tracked_empty()) => (Ghost(clear_all_obs), Tracked(clear_all_receipt), _) }
        consumer2.clear()
    };
    proof! {
        assert(dp matches Some(n) && n <= 2);
        assert(dpw matches Some(n) && n <= 2);
        assert(d <= 2 && dw <= 2);
        assert(clear_p_obs == Some(consumer.consumer_partitions()[0]));
        assert(clear_p_receipt matches Some(r) && r.backs(consumer.consumer_partitions()[0], cleared_part));
        assert(clear_all_receipt.backs_all(consumer2.consumer_partitions(), cleared_all, clear_all_obs));
        clear_all_receipt.expose_all(consumer2.consumer_partitions(), cleared_all, clear_all_obs);
        if !cleared_all && clear_all_obs.2.len() == 1 {
            assert(clear_all_obs.0[0].1 && !clear_all_obs.0[1].1);
            assert(!clear_all_receipt.batches().contains_key(0usize));
            let tracked first = clear_all_receipt.release(0usize);
            assert(first.spsc_progress() matches Some(pair) && pair.0 == clear_all_receipt.acquired_head(0usize));
            assert(!clear_all_receipt.releases().contains_key(1usize));
        }
    }
    let out_parts = consumer2.into_partitions();
    proof! {
        crate::queues::Multi::permits_shared_ownership();
        assert(out_parts@ == consumer.consumer_partitions());
        assert(queue.configured().len() == 2);
    }

    // Pointer SPMC variant.
    proof_decl! {
        let tracked ptr_hists;
        let tracked _ptr_births;
    }
    let (_ptr_q, mut ptr_p, ptr_c) = {
        proof_with! { Ghost(false) => (Tracked(ptr_hists), Tracked(_ptr_births), _) }
        PartitionedPointerSpmcQueue::<T>::with_partitions_and_handles(2, 4)
    };
    proof_decl! { let tracked (mut ptr_ph, mut ptr_ch) = ptr_hists; }
    let r0 = {
        proof_with! { Tracked(&mut ptr_ph) => (_, _) }
        ptr_p.offer_to(0, p0)
    };
    let r1 = {
        proof_with! { Tracked(&mut ptr_ph) => (_, _) }
        ptr_p.offer_to(1, p1)
    };
    let _pk = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut ptr_ch), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        ptr_c.peek_with::<bool>(|_x: &T| true)
    };
    let _cl = {
        proof_with! { Tracked(&mut ptr_ch), Tracked(None), Tracked(None), Tracked(Map::tracked_empty()) => (_, _, _) }
        ptr_c.clear()
    };
    proof! { assert(r0 == Ok::<(), T>(()) && r1 == Ok::<(), T>(())); }
}

/// Exercises `PartitionedMpscQueue<u64>` and `PartitionedPointerMpscQueue<T>`:
/// `with_partitions` + `start_live_mp` -> `(PartitionedMpAccess, PartitionedMpHeads)`,
/// `producer` + `producer.clone()` + `bind_producers` + `bind_cloned_producers`,
/// `offer_to` (budget accounting + out-of-bounds preservation), `offer_seeded`, `offer`,
/// and single-consumer `try_consumer` + `poll` + `peek` + `drain` + `clear`.
#[verus_verify(spinoff_prover)]
fn partitioned_mpsc_tagged_and_pointer_client<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! { let tracked mut poll_view = ViewSeen::new(); }
    proof_decl! {
        let tracked births;
        let tracked mut p_hist;
        let tracked c_hist_opt;
        let tracked _c_refusal;
    }
    let queue = {
        proof_with! { => Tracked(births) }
        PartitionedMpscQueue::<u64>::with_partitions(2, 4)
    };
    let producer = {
        proof_with! { => Tracked(p_hist) }
        queue.producer()
    };
    let producer2 = producer.clone();
    let consumer_opt = {
        proof_with! { => (Tracked(c_hist_opt), Tracked(_c_refusal)) }
        queue.try_consumer()
    };
    proof_decl! {
        let tracked (mut mp, _heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        mp.bind_cloned_producers(producer.producer_partitions(), producer2.producer_partitions(), view@);
        assert(mp.has_budget_all(2, PartitionedMpAccess::<u64, crate::queues::TaggedSlot<u64>>::initial_budget_floor()));
        let ghost b0_init = mp.budgets[0].remaining();
        let ghost b1_init = mp.budgets[1].remaining();
        assert(PartitionedMpAccess::<u64, crate::queues::TaggedSlot<u64>>::initial_budget_floor() >= 6) by (compute);
        assert(mp.has_budget(0, PartitionedMpAccess::<u64, crate::queues::TaggedSlot<u64>>::initial_budget_floor()));
        assert(mp.has_budget(1, PartitionedMpAccess::<u64, crate::queues::TaggedSlot<u64>>::initial_budget_floor()));
        assert(b0_init >= 6 && b1_init >= 6);
        let ghost obs0;
        let tracked r0_opt;
    }
    let res0 = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (Ghost(obs0), Tracked(r0_opt)) }
        producer.offer_to(0, 42)
    };
    proof! {
        assert(res0 == Ok(()));
        assert(mp.budgets[0].remaining() == b0_init - 2);
        assert(mp.budgets[1].remaining() == b1_init);
        assert(r0_opt matches Some(r0) && r0.item() == Some(42u64) && 0 <= r0.slot_position());
    }

    // Out-of-bounds offer_to leaves item and all budgets intact.
    proof_decl! {
        let ghost obs_oob;
        let tracked r_oob;
    }
    let res_oob = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (Ghost(obs_oob), Tracked(r_oob)) }
        producer2.offer_to(4, 77)
    };
    proof! {
        assert(res_oob == Err(77u64));
        assert(obs_oob.is_none() && r_oob.is_none());
        assert(mp.budgets[0].remaining() == b0_init - 2);
        assert(mp.budgets[1].remaining() == b1_init);
    }

    // Seeded and randomized offers via cloned producer.
    let res_seeded = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (_, _) }
        producer2.offer_seeded(0x8000_0000_0000_0000u64, 55)
    };
    let res_rand = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (_, _) }
        producer2.offer(66)
    };
    proof! {
        assert(res_seeded == Ok(()) && res_rand == Ok(()));
        assert(mp.ready_for(producer.producer_partitions(), view@));
    }

    if consumer_opt.is_some() {
        let mut consumer = consumer_opt.unwrap();
        proof_decl! { let tracked mut c_hist = c_hist_opt.tracked_unwrap(); }
        let _pk = {
            proof_with! { Tracked(&poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _, _) }
            consumer.peek()
        };
        let _polled = {
            proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
            consumer.poll()
        };
        let drained = {
            proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None) => (_, _) }
            consumer.drain_while(|_v: u64| {}, |v: &u64| *v == 0, 4)
        };
        {
            proof_with! { Tracked(ViewSeen::new()), Tracked(Map::tracked_empty()), Tracked(&mut c_hist) => (_, _) }
            consumer.clear();
        }
        proof! { assert(drained <= 4); }
    }

    // Pointer MPSC variant.
    proof_decl! {
        let tracked ptr_hists;
        let tracked ptr_births;
    }
    let (ptr_q, ptr_p, mut ptr_c) = {
        proof_with! { Ghost(false) => (Tracked(ptr_hists), Tracked(ptr_births), _) }
        PartitionedPointerMpscQueue::<T>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut ptr_ph, mut ptr_ch) = ptr_hists;
        let tracked (mut ptr_mp, _ptr_heads, mut ptr_view) = ptr_q.start_live_mp(0, ptr_births);
        ptr_mp.bind_producers(ptr_q.configured(), ptr_p.producer_partitions(), ptr_view@);
        assert(PartitionedMpAccess::<T, crate::queues::PointerSlot<T>>::initial_budget_floor() >= 4) by (compute);
        assert(ptr_mp.budgets[0].remaining() >= 4 && ptr_mp.budgets[1].remaining() >= 4);
    }
    let pr0 = {
        proof_with! { Tracked(&mut ptr_ph), Tracked(&mut ptr_mp), Tracked(&mut ptr_view) => (_, _) }
        ptr_p.offer_to(0, p0)
    };
    proof! {
        assert(ptr_mp.budgets[0].remaining() >= 2 && ptr_mp.budgets[1].remaining() >= 2);
        assert(ptr_mp.has_budget_all(2, 2));
    }
    let pr1 = {
        proof_with! { Tracked(&mut ptr_ph), Tracked(&mut ptr_mp), Tracked(&mut ptr_view) => (_, _) }
        ptr_p.offer(p1)
    };
    let _ppk = {
        proof_with! { Tracked(&poll_view), Tracked(&mut ptr_ch), Tracked(None) => (_, _) }
        ptr_c.peek_partition(0)
    };
    let _ppoll = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut ptr_ch), Tracked(None) => (_, _) }
        ptr_c.poll()
    };
    proof! { assert(pr0 == Ok::<(), T>(()) && pr1 == Ok::<(), T>(())); }
}

/// Each partition still has its complete reservation budget. No exclusive
/// consumer is needed to prove an exact zero or a missing targeted visit.
#[verus_verify(spinoff_prover)]
fn two_fresh_partitions_contribute_two_empty_measurements() {
    proof_decl! { let tracked births; }
    let queue = {
        proof_with! { => Tracked(births) }
        PartitionedMpmcQueue::<u64>::with_partitions(2, 4)
    };
    proof_decl! {
        let tracked (mp, heads, mut view) = queue.start_live_mp(0, births);
        let ghost start = view@;
        assert(heads.heads.contains_key(0) && heads.heads.contains_key(1));
        let tracked zero = mp.sessions[0].initial_size(
            &queue.configured()[0], heads.heads.tracked_borrow(0), mp.budgets.tracked_borrow(0), view@,
        );
        let tracked one = mp.sessions[1].initial_size(
            &queue.configured()[1], heads.heads.tracked_borrow(1), mp.budgets.tracked_borrow(1), view@,
        );
        let tracked mut idle = Map::tracked_empty();
        idle.tracked_insert(0, zero);
        idle.tracked_insert(1, one);
        assert(queue.sizes_ready(&idle, view@));
        let ghost observed;
        let ghost measured;
    }
    let total = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => (Ghost(observed), Ghost(measured)) }
        queue.size_long()
    };
    proof_decl! {
        assert(measured.len() == 2);
        assert(measured[0].0.count() == 0 && measured[1].0.count() == 0);
        assert(observed[0].1 == 0 && observed[1].1 == 0);
        reveal_with_fuel(sample_sum, 3);
        assert(observed.drop_last().last() == observed[0]);
        assert(total == 0);
        assert(queue.configured()[1].sampled_size(measured[1].0, measured[0].1, view@));
        queue.configured()[0].size_ready_later(idle[0], start, view@);
        queue.configured()[1].size_ready_later(idle[1], start, view@);
        let ghost reads;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => (_, Ghost(reads)) }
        queue.is_empty()
    };
    proof_decl! {
        assert(empty && reads.len() == 2);
        let ghost before = view@;
        let ghost none;
    }
    let missing = {
        proof_with! { Tracked(&mut view), Tracked(None) => (_, Ghost(none)) }
        queue.size(2)
    };
    proof! { assert(missing.is_none() && none.is_none() && before == view@); }
}

/// An accepted offer in the second partition contributes one reservation
/// and stops the emptiness scan at the second visit.
#[verus_verify(spinoff_prover)]
fn a_partition_offer_counts_once_and_ends_the_empty_scan() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        crate::queues::Multi::permits_shared_ownership();
        let tracked births;
        let tracked histories;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedMpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked checkout = consumer.borrow_checkout_view();
        assert(consumer.consumer_partitions()[1].mp_consumed() == 0);
        assert(consumer.consumer_partitions()[1].mp_attached_at(consumer.acquired_views()[1]@));
        let ghost taken = consumer.acquired_views()[1]@;
        let tracked (mut history, _) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        assert(mp.sessions[0].tail_ceiling(&heads.heads[0], &mp.budgets[0]) == 0);
        assert(mp.sessions[1].tail_ceiling(&heads.heads[1], &mp.budgets[1]) == 0);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.budgets[0].remaining() >= 2 && mp.budgets[1].remaining() >= 2);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let mut readers = consumer.into_partitions();
    let second = readers.pop().unwrap();
    let sent = {
        proof_with! { Tracked(&mut history), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 42)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let tracked offer = granted.tracked_unwrap();
        assert(offer.item() == Some(42u64) && offer.started_at() == start && offer.completed_at() == view@);
        let ghost published = view@;
        ThreadView::join_contains(checkout@, published);
        view = checkout.join(view);
        ThreadView::contains_trans(view@, published, start);
        ThreadView::contains_trans(view@, checkout@, taken);
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        let tracked budget = mp.budgets.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.bind_consumer(&queue.configured()[1], &second);
        second.mp_attached_later(taken, view@);
        assert(second.mp_consumed() == 0);
        session.offer_position_budget_bound(create_open_invariant_credit(), head, budget, &offer, 42u64, view@);
        assert(offer.slot_position() == 0);
        let tracked one = session.size_after_offer(&second, head, budget, &offer, 42u64, view@);
        ThreadView::contains_refl(view@);
        queue.configured()[1].issued_size_rights(&producer.producer_partitions()[1], &second, one, view@, view@);
        mp.sessions[0].consumer_head_ready_monotonic(&heads.heads[0], start, view@);
        let tracked zero = mp.sessions[0].initial_size(
            &queue.configured()[0], heads.heads.tracked_borrow(0), mp.budgets.tracked_borrow(0), view@,
        );
        let tracked mut idle = Map::tracked_empty();
        idle.tracked_insert(0, zero);
        idle.tracked_insert(1, one);
        let ghost ready = view@;
        assert(queue.sizes_ready(&idle, ready));
        let ghost measured;
        let ghost observed;
    }
    let total = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => (Ghost(observed), Ghost(measured)) }
        queue.size_long()
    };
    proof_decl! {
        assert(measured.len() == 2 && observed[0].1 == 0 && observed[1].1 == 1);
        reveal_with_fuel(sample_sum, 3);
        assert(observed.drop_last().last() == observed[0]);
        assert(total == 1);
        queue.configured()[0].size_ready_later(idle[0], ready, view@);
        queue.configured()[1].size_ready_later(idle[1], ready, view@);
        let ghost after_total = view@;
        let ghost scanned;
        let ghost reads;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => (Ghost(scanned), Ghost(reads)) }
        queue.is_empty()
    };
    proof_decl! {
        assert(idle[1].count() == 1);
        assert(!empty);
        assert(0 < reads.len() <= 2);
        assert(reads[0].0.count() == 0 && scanned[0].1);
        assert(!empty && reads.len() == 2);
        assert(reads[0].0.count() == 0 && reads[1].0.count() == 1);
        queue.configured()[1].size_ready_later(idle[1], after_total, view@);
        let ghost visit;
        let ghost later = view@;
    }
    let target = {
        proof_with! { Tracked(&mut view), Tracked(Some(idle.tracked_borrow(1))) => (_, Ghost(visit)) }
        queue.size(1)
    };
    proof_decl! {
        assert(target == Some(1u64) && visit.unwrap().positions(idle[1]));
        queue.configured()[1].size_ready_later(idle[1], later, view@);
    }
    let targeted_empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(idle.tracked_borrow(1))) => (_, _) }
        queue.is_empty_partition(1)
    };
    proof! { assert(targeted_empty == Some(false)); }
}

/// Exercises `PartitionedMpmcQueue<u64>` and `PartitionedPointerMpmcQueue<T>`:
/// `with_pool_and_handles`, `new_with_handles`, `start_live_mp`, cloned multi-producers and
/// cloned multi-consumers, `offer_to`, `offer`, `peek_with::<R>`, `peek_partition_with::<R>`,
/// `poll_partition`, `poll`, `drain_from`, `drain_while`, `clear_partition`, `clear`,
/// `size_long`, `is_empty`, and `into_partitions`.
#[verus_verify(spinoff_prover)]
fn partitioned_mpmc_tagged_and_pointer_client<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! { let tracked mut poll_view = ViewSeen::new(); }
    proof! { Queue::<u64, crate::queues::Multi, crate::queues::Multi>::small_pool_limit_supported(4); }
    proof_decl! {
        let tracked histories;
        let tracked births;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedMpmcQueue::<u64>::with_pool_and_handles(2, 4, 4)
    };
    let producer2 = producer.clone();
    let consumer2 = consumer.clone();
    proof_decl! {
        let tracked (mut p_hist, mut c_hist) = histories;
        let tracked (mut mp, _heads, mut view) = queue.start_live_mp(4, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        mp.bind_cloned_producers(producer.producer_partitions(), producer2.producer_partitions(), view@);
        assert(PartitionedMpAccess::<u64, crate::queues::TaggedSlot<u64>>::initial_budget_floor() >= 6) by (compute);
        assert(mp.budgets[0].remaining() >= 6 && mp.budgets[1].remaining() >= 6);
    }

    let ok0 = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (_, _) }
        producer.offer_to(0, 7)
    };
    proof! { assert(mp.budgets[0].remaining() >= 4 && mp.budgets[1].remaining() >= 6); }
    let ok1 = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (_, _) }
        producer2.offer_to(1, 8)
    };
    proof! {
        assert(mp.budgets[0].remaining() >= 4 && mp.budgets[1].remaining() >= 4);
        assert(mp.has_budget_all(2, 2));
    }
    let ok2 = {
        proof_with! { Tracked(&mut p_hist), Tracked(&mut mp), Tracked(&mut view) => (_, _) }
        producer2.offer(9)
    };
    let _sz = {
        proof_with! { Tracked(&mut view), Tracked(None) => (_, _) }
        queue.size_long()
    };
    let _empty = {
        proof_with! { Tracked(&mut view), Tracked(None) => (_, _) }
        queue.is_empty()
    };
    let look = verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } };
    let peeked = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.peek_with::<u64>(look)
    };
    proof! {
        assert(ok0 == Ok(()) && ok1 == Ok(()) && ok2 == Ok(()));
        if peeked is Some {
            let r = peeked->Some_0;
            let v = choose|v: &u64| #[trigger] call_ensures(look, (v,), r);
            assert(r == *v);
        }
    }
    let _pk1 = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.peek_partition_with::<u64>(1, |x: &u64| *x)
    };
    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked receipt;
        consumer.shared_consumers();
        let ghost handle = consumer.consumer_partitions()[1];
        queue.partition_ready(1);
        handle.bind_mp_ready_from_queue(&queue.configured()[1]);
    }
    let polled1 = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, Tracked(receipt), _) }
        consumer.poll_partition(1)
    };
    proof! {
        let visit = receipt.unwrap();
        let read = visit.read.unwrap();
        assert(read.issued_for(&handle, visit.before, visit.after));
        assert(read.item() == polled1);
        assert(polled1.is_none() == (read.busy() || read.unavailable()));
        assert(read.busy() == read.position().is_none());
        if polled1.is_some() {
            assert(read.position() == Some(visit.mp.unwrap().position()));
            assert(poll_view@.contains(visit.mp.unwrap().published_view()));
        }
    }
    let _polled = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.poll()
    };
    let df = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.drain_from(|_v: u64| {}, 2, 1)
    };
    let dw = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.drain_while(|_v: u64| {}, |v: &u64| *v == 0, 2)
    };
    let _cp = {
        proof_with! { Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.clear_partition(0)
    };
    let _ca = {
        proof_with! { Tracked(&mut c_hist), Tracked(None), Tracked(None), Tracked(Map::tracked_empty()) => (_, _, _) }
        consumer2.clear()
    };
    let out_parts = consumer.into_partitions();
    proof! {
        assert(df <= 2 && dw <= 2);
        assert(out_parts@.len() == 2);
    }

    // Pointer MPMC via new_with_handles.
    proof_decl! {
        let tracked ptr_hists;
        let tracked ptr_births;
    }
    let (ptr_q, ptr_p, ptr_c) = {
        proof_with! { Ghost(false) => (Tracked(ptr_hists), Tracked(ptr_births), _) }
        PartitionedPointerMpmcQueue::<T>::new_with_handles(4)
    };
    proof_decl! {
        let tracked (mut ptr_ph, mut ptr_ch) = ptr_hists;
        let tracked (mut ptr_mp, _ptr_heads, mut ptr_view) = ptr_q.start_live_mp(0, ptr_births);
        ptr_mp.bind_producers(ptr_q.configured(), ptr_p.producer_partitions(), ptr_view@);
        assert(PartitionedMpAccess::<T, crate::queues::PointerSlot<T>>::initial_budget_floor() >= 4) by (compute);
        assert(ptr_mp.budgets[0].remaining() >= 4);
    }
    let pr0 = {
        proof_with! { Tracked(&mut ptr_ph), Tracked(&mut ptr_mp), Tracked(&mut ptr_view) => (_, _) }
        ptr_p.offer_to(0, p0)
    };
    proof! {
        assert(ptr_mp.budgets[0].remaining() >= 2);
        assert(ptr_mp.has_budget_all(1, 2));
    }
    let pr1 = {
        proof_with! { Tracked(&mut ptr_ph), Tracked(&mut ptr_mp), Tracked(&mut ptr_view) => (_, _) }
        ptr_p.offer(p1)
    };
    let _ppk = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut ptr_ch), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        ptr_c.peek_with::<bool>(|_x: &T| true)
    };
    let _ppoll = {
        proof_with! { Tracked(&mut poll_view), Tracked(&mut ptr_ch), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        ptr_c.poll()
    };
    let _pcl = {
        proof_with! { Tracked(&mut ptr_ch), Tracked(None), Tracked(None), Tracked(Map::tracked_empty()) => (_, _, _) }
        ptr_c.clear()
    };
    proof! { assert(pr0 == Ok::<(), T>(()) && pr1 == Ok::<(), T>(())); }
}

/// A missed index leaves both tickets for the next two polls across a chunk link.
#[verus_verify(spinoff_prover)]
fn an_absent_partition_preserves_the_visible_first_ticket() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 2)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked offered;
        let ghost first = consumer.live_consumers()[0];
        let ghost second = consumer.live_consumers()[1];
        let ghost checkout = consumer.checkout_view();
        second.spsc_attached_later(consumer.acquired_views()[1]@, checkout);
    }
    let sent = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(offered)) }
        producer.offer_to(1, 42)
    };
    proof_decl! {
        let ghost published = producer.checkout_view();
        let tracked other;
    }
    let also_sent = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(other)) }
        producer.offer_to(1, 43)
    };
    proof_decl! {
        let tracked mut view = producer.borrow_checkout_view();
        let tracked later = other.tracked_unwrap();
        assert(also_sent == Ok(()));
        assert(later.registry() == second.spsc_registry() && later.ticket() == 1);
        let tracked enq = offered.tracked_unwrap();
        assert(sent == Ok(()));
        assert(enq.registry() == second.spsc_registry() && enq.ticket() == 0);
        let tracked absent;
        let ghost seen = view@;
    }
    let miss = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(absent)) }
        consumer.poll_partition(2)
    };
    proof_decl! {
        assert(miss.is_none() && absent.is_none() && view@ == seen);
        assert(consumer.live_consumers()[1] == second);
        let tracked receipt;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(receipt)) }
        consumer.poll_partition(1)
    };
    proof_decl! {
        let tracked visit = receipt.tracked_unwrap();
        second.spsc_attached_later(checkout, visit.before);
        ThreadView::contains_trans(seen, published, enq.published_view());
        ThreadView::contains_trans(visit.before, seen, enq.published_view());
        if item.is_none() {
            visit.empty.tracked_borrow().excludes_visible(&enq, visit.before);
        }
        visit.spsc.tracked_borrow().agrees_with(&enq);
        assert(item == Some(42u64));
        assert(view@.contains(enq.published_view()));
        assert(consumer.live_consumers()[1].spsc_ticket() == 1);
        assert(consumer.live_consumers()[0] == first);
        let ghost advanced = consumer.live_consumers()[1];
        assert(advanced.spsc_registry() == second.spsc_registry());
        let ghost between = view@;
        ThreadView::contains_trans(between, seen, later.published_view());
        let tracked last;
    }
    let following = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(last)) }
        consumer.poll_partition(1)
    };
    proof! {
        let tracked step = last.tracked_unwrap();
        advanced.spsc_attached_later(visit.after, step.before);
        ThreadView::contains_trans(step.before, between, later.published_view());
        if following.is_none() {
            step.empty.tracked_borrow().excludes_visible(&later, step.before);
        }
        step.spsc.tracked_borrow().agrees_with(&later);
        assert(following == Some(43u64) && view@.contains(later.published_view()));
        assert(consumer.live_consumers()[1].spsc_ticket() == 2);
        assert(consumer.live_consumers()[0] == first);
    }
}

/// All credits for partition zero are unspent. The scan must reach the
/// visible reservation in partition one and leave partition two untouched.
#[verus_verify(spinoff_prover)]
fn a_scan_skips_a_vacant_partition_and_takes_the_next_visible_reservation(discard: bool) {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        crate::queues::Multi::permits_shared_ownership();
        let tracked births;
        let tracked histories;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedMpscQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 42)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost before = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        before[0].mp_attached_later(consumer.acquired_views()[0]@, checkout);
        before[1].mp_attached_later(consumer.acquired_views()[1]@, checkout);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &before[0]);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &before[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 42u64, view@,
        );
        assert(offer.slot_position() == 0);
        ThreadView::contains_refl(view@);
        session.visible_offer(&before[1], &offer, 42u64, view@);
    }
    if discard {
        proof_decl! {
            before[2].mp_attached_later(consumer.acquired_views()[2]@, checkout);
            mp.sessions[2].bind_consumer(&queue.configured()[2], &before[2]);
            let ghost published = view@;
            let tracked mut pubs = crate::queues::MpPublications::empty();
            pubs.include_from_session(
                create_open_invariant_credit(), session, &before[1], &offer, published,
            );
            let tracked mut known = Map::tracked_empty();
            known.tracked_insert(1, &pubs);
            let tracked batches;
        }
        {
            proof_with! { Tracked(view), Tracked(known), Tracked(&mut consume) => (_, Tracked(batches)) }
            consumer.clear();
        }
        proof! {
            let ghost next = consumer.live_consumers();
            let tracked batch = batches.tracked_borrow(1);
            before[1].mp_attached_later(checkout, batch.before);
            pubs.carry_visibility(&before[1], 0, published, batch.before);
            assert(batch.count > 0);
            session.bind_same_consumer(&before[1], &next[1]);
            let tracked release = batch.head.tracked_borrow();
            session.bind_head_observation(&next[1], release);
            session.head_position_budget_bound(
                create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), release, published,
            );
            assert(batch.count == 1 && next[1].mp_consumed() == 1);
            assert(release.position() == 2 && release.prior_position() == Some(0int));
            assert(batch.vacant.unwrap().unavailable() && batch.vacant.unwrap().position() == Some(1int));
            let tracked taken = batch.multi.tracked_borrow(0);
            session.bind_dequeue(&next[1], taken);
            session.dequeued_matches_offer(create_open_invariant_credit(), taken, &offer, 42u64);
            assert(taken.position() == 0 && taken.item() == 42u64);
            ThreadView::contains_trans(consumer.checkout_view(), batch.after, taken.published_view());
            assert(consumer.checkout_view().contains(taken.published_view()));
            let tracked b0 = batches.tracked_borrow(0);
            before[0].mp_attached_later(checkout, b0.before);
            let tracked s0 = mp.sessions.tracked_borrow(0);
            s0.bind_same_consumer(&before[0], &next[0]);
            let tracked release0 = b0.head.tracked_borrow();
            s0.bind_head_observation(&next[0], release0);
            s0.head_position_budget_bound(
                create_open_invariant_credit(), heads.heads.tracked_borrow(0), mp.budgets.tracked_borrow(0),
                release0, start,
            );
            assert(b0.count == 0 && next[0].mp_consumed() == 0);
            assert(b0.vacant.unwrap().unavailable() && b0.vacant.unwrap().position() == Some(0int));
            let tracked b2 = batches.tracked_borrow(2);
            before[2].mp_attached_later(checkout, b2.before);
            let tracked s2 = mp.sessions.tracked_borrow(2);
            s2.bind_same_consumer(&before[2], &next[2]);
            let tracked release2 = b2.head.tracked_borrow();
            s2.bind_head_observation(&next[2], release2);
            s2.head_position_budget_bound(
                create_open_invariant_credit(), heads.heads.tracked_borrow(2), mp.budgets.tracked_borrow(2),
                release2, start,
            );
            assert(b2.count == 0 && next[2].mp_consumed() == 0);
            assert(b2.vacant.unwrap().unavailable() && b2.vacant.unwrap().position() == Some(0int));
            assert(batch.before.contains(b0.after) && b2.before.contains(batch.after));
            assert(consumer.checkout_view() == b2.after && !batches.contains_key(3));
        }
        return;
    }
    proof_decl! {
        let tracked mut visible = Map::tracked_empty();
        visible.tracked_insert(1, offer);
        assert(consumer.visible_entries(Some(&visible), view@));
        let ghost visits;
        let tracked reads;
        let ghost published = view@;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&visible))
                => (Ghost(visits), Tracked(reads))
        }
        consumer.poll()
    };
    proof! {
        assert(visits.len() > 0);
        let tracked first = reads.tracked_borrow(0);
        before[0].mp_attached_later(checkout, first.before);
        let tracked read = first.read.tracked_borrow();
        if read.item().is_some() {
            let tracked session = mp.sessions.tracked_borrow(0);
            let tracked head = heads.heads.tracked_borrow(0);
            ThreadView::contains_trans(first.before, published, start);
            session.consumer_head_ready_monotonic(head, start, first.before);
            session.read_position_budget_bound(
                create_open_invariant_credit(), &before[0], head, mp.budgets.tracked_borrow(0),
                read, first.before, first.after,
            );
        }
        assert(read.unavailable() && read.position() == Some(0int));
        assert(visits.len() >= 2);
        assert(reads[1].read.unwrap().position() == Some(0int));
        assert(item == Some(42u64) && visits.len() == 2);
        assert(reads[1].mp.unwrap().position() == 0 && reads[1].head.unwrap().position() == 2);
        assert(view@.contains(reads[1].mp.unwrap().published_view()));
        assert(consumer.live_consumers()[0].mp_consumed() == 0);
        assert(consumer.live_consumers()[1].mp_consumed() == 1);
        assert(consumer.live_consumers()[2] == before[2] && !reads.contains_key(2));
    }
}

/// A fresh alias needs the exclusive claim even when the original handle has
/// never polled. Releasing that claim allows a later poll under a shared pass.
#[verus_verify(spinoff_prover)]
fn a_reserved_alias_takes_the_visible_publication_then_shares_the_claim() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        crate::queues::Multi::permits_shared_ownership();
        let tracked histories;
        let tracked rights;
    }
    let (queue, mut producer, original) = {
        proof_with! { Ghost(true) => (Tracked(histories), _, Tracked(rights)) }
        PartitionedSpmcQueue::<u64>::new_with_handles(4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked offered;
        let tracked mut history;
    }
    let alias = {
        proof_with! { => Tracked(history) }
        queue.consumer()
    };
    proof_decl! {
        original.shared_consumers();
        alias.shared_consumers();
        let ghost issued = original.consumer_partitions()[0];
        let ghost handle = alias.consumer_partitions()[0];
        queue.partition_ready(0);
        handle.bind_spsc_ready_from_queue(&queue.configured()[0]);
        issued.bind_spsc_ready_from_queue(&queue.configured()[0]);
        queue.configured()[0].issued_consumer_shared(&handle);
        queue.configured()[0].issued_consumer_shared(&issued);
        assert(!alias.checked_out() && !original.checked_out());
        queue.bind_reservation(&alias, rights.unwrap());
    }
    let sent = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(offered)) }
        producer.offer_to(0, 73)
    };
    proof_decl! {
        let tracked mut view = producer.borrow_checkout_view();
        let tracked enq = offered.tracked_unwrap();
        assert(sent == Ok(()) && enq.ticket() == 0);
        assert(enq.registry() == handle.spsc_registry());
        let ghost seen = view@;
        let tracked peek_receipt;
        let tracked held;
    }
    let look = verus_exec_expr! { |x: &u64| -> (r: u64) ensures r == *x { *x } };
    let front = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut history), Tracked(None), Tracked(None), Tracked(rights)
                => (_, Tracked(peek_receipt), Tracked(held))
        }
        alias.peek_partition_with::<u64>(0, look)
    };
    proof_decl! {
        let tracked peek = peek_receipt.tracked_unwrap();
        let tracked acquired = peek.read.tracked_borrow();
        assert(acquired.position() == Some(0int) && !acquired.busy());
        if front.is_none() {
            acquired.spsc_empty(&handle, seen, view@).excludes_visible(&enq, seen);
        }
        let tracked publication = acquired.spsc_publication(&handle, seen, view@);
        publication.agrees_with(&enq);
        assert(front == Some(73u64) && held.unwrap()[0].published() == 0);
        assert(history.events() == seq![Dispatch::Peek { peek_handle: handle, peek_result: front }]);
        assert(view@.contains(enq.published_view()));
        let ghost seen = view@;
        let tracked receipt;
        let tracked next;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut history), Tracked(None), Tracked(None), Tracked(held)
                => (_, Tracked(receipt), Tracked(next))
        }
        alias.poll_partition(0)
    };
    proof! {
        let tracked visit = receipt.tracked_unwrap();
        let tracked read = visit.read.tracked_borrow();
        assert(!read.busy() && read.position() == Some(0int));
        if item.is_none() {
            let tracked empty = read.spsc_empty(&handle, visit.before, visit.after);
            ThreadView::contains_trans(visit.before, seen, enq.published_view());
            empty.excludes_visible(&enq, visit.before);
        }
        visit.spsc.tracked_borrow().agrees_with(&enq);
        publication.agrees_with_dequeue(visit.spsc.tracked_borrow());
        assert(item == Some(73u64) && view@.contains(enq.published_view()));
        assert(next.unwrap()[0].published() == 1);
    }
    let mut handles = alias.into_partitions();
    let reader = handles.pop().unwrap();
    proof_decl! {
        let tracked mut tokens = next.tracked_unwrap();
        let tracked token = tokens.tracked_remove(0);
        let tracked pass = reader.share_consumption(create_open_invariant_credit(), token);
        queue.configured()[0].issued_consumer_permissions(&reader, &issued);
        let tracked mut passes = Map::tracked_empty();
        passes.tracked_insert(0, pass.borrow());
        assert(original.poll_access(None, Some(&passes)));
        let tracked shared_read;
    }
    let identity = verus_exec_expr! { |x: &u64| -> (r: u64) ensures r == *x { *x } };
    let observed = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(None), Tracked(Some(&passes)), Tracked(None)
                => (_, Tracked(shared_read), _)
        }
        original.peek_partition_with::<u64>(0, identity)
    };
    proof_decl! {
        let ghost sample = shared_read.unwrap().read.unwrap();
        assert(sample.item() == observed);
        assert(observed.is_none() == (sample.busy() || sample.unavailable()));
        assert(sample.busy() == sample.position().is_none());
        let tracked released;
    }
    let shared = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(None), Tracked(Some(&passes)), Tracked(None)
                => (_, Tracked(released), _)
        }
        original.poll_partition(0)
    };
    proof! {
        let visit = released.unwrap();
        let read = visit.read.unwrap();
        assert(read.item() == shared);
        assert(shared.is_none() == (read.busy() || read.unavailable()));
        assert(read.busy() == read.position().is_none());
    }
}

/// A clone can carry all rights through an empty visit, take the next
/// reservation and return every unvisited right unchanged.
#[verus_verify(spinoff_prover)]
fn a_reserved_clone_returns_the_successor_head_only_for_the_winning_partition() {
    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked rights;
    }
    let (queue, producer, owner) = {
        proof_with! { Ghost(true) => (Tracked(histories), Tracked(births), Tracked(rights)) }
        PartitionedMpmcQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    let alias = owner.clone();
    proof_decl! {
        alias.shared_consumers();
        assert(alias.consumer_partitions() == owner.consumer_partitions());
        queue.configured()[0].issued_consumer_shared(&alias.consumer_partitions()[0]);
        assert(!alias.checked_out());
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 91)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost handles = alias.consumer_partitions();
        queue.partition_ready(0);
        queue.partition_ready(1);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &handles[0]);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &handles[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 91u64, view@,
        );
        ThreadView::contains_refl(view@);
        session.visible_offer(&handles[1], &offer, 91u64, view@);
        assert(offer.slot_position() == 0);
        let tracked mut visible = Map::tracked_empty();
        visible.tracked_insert(1, offer);
        assert(alias.visible_entries(Some(&visible), view@));
        let ghost published = view@;
        let ghost initial = rights.unwrap();
        let ghost lookups;
        let tracked peeks;
        let tracked held;
    }
    let look = verus_exec_expr! { |x: &u64| -> (r: bool) ensures r == (*x == 91) { *x == 91 } };
    let found = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&visible)), Tracked(None), Tracked(rights)
                => (Ghost(lookups), Tracked(peeks), Tracked(held))
        }
        alias.peek_with::<bool>(look)
    };
    proof_decl! {
        let tracked mut peeks = peeks;
        let tracked first = peeks.tracked_borrow(0).0.read.tracked_borrow();
        assert(first.position() == Some(0int) && !first.busy());
        if first.item().is_some() {
            let tracked session = mp.sessions.tracked_borrow(0);
            let tracked head = heads.heads.tracked_borrow(0);
            session.consumer_head_ready_monotonic(head, start, published);
            session.read_position_budget_bound(
                create_open_invariant_credit(), &handles[0], head, mp.budgets.tracked_borrow(0),
                first, published, peeks[0].1@,
            );
        }
        assert(first.unavailable() && lookups.0.len() >= 2);
        assert(peeks[1].0.item == Some(91u64));
        assert(found == Some(true) && lookups.0.len() == 2);
        assert(consume.events().skip(0) =~= consume.events());
        assert(consume.events()[0] == Dispatch::Peek { peek_handle: handles[0], peek_result: None });
        assert(consume.events()[1] == Dispatch::Peek { peek_handle: handles[1], peek_result: Some(91u64) });
        assert(held.unwrap()[0].published() == 0 && held.unwrap()[1].published() == 0);
        assert(held.unwrap()[2] == initial[2]);
        let tracked (winner, Ghost(after)) = peeks.tracked_remove(1);
        let tracked projected = winner.read.tracked_unwrap().into_projection(&handles[1], winner.before, after);
        let tracked mut carried = Map::tracked_empty();
        carried.tracked_insert(1, projected);
        assert(alias.visible_entries(Some(&carried), view@));
        ThreadView::contains_trans(view@, published, start);
        let ghost visits;
        let tracked reads;
        let tracked next;
        let ghost published = view@;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&carried)), Tracked(None), Tracked(held)
                => (Ghost(visits), Tracked(reads), Tracked(next))
        }
        alias.poll()
    };
    proof! {
        assert(visits.len() > 0);
        let tracked first = reads.tracked_borrow(0);
        let tracked read = first.read.tracked_borrow();
        assert(read.position() == Some(0int) && !read.busy());
        if read.item().is_some() {
            let tracked session = mp.sessions.tracked_borrow(0);
            let tracked head = heads.heads.tracked_borrow(0);
            ThreadView::contains_trans(first.before, published, start);
            session.consumer_head_ready_monotonic(head, start, first.before);
            session.read_position_budget_bound(
                create_open_invariant_credit(), &handles[0], head, mp.budgets.tracked_borrow(0),
                read, first.before, first.after,
            );
        }
        assert(read.unavailable() && visits.len() >= 2);
        assert(reads[1].read.unwrap().position() == Some(0int));
        assert(item == Some(91u64) && visits.len() == 2);
        assert(reads[1].mp.unwrap().position() == 0 && reads[1].head.unwrap().position() == 2);
        assert(view@.contains(reads[1].mp.unwrap().published_view()));
        assert(next.unwrap()[0].published() == 0 && next.unwrap()[1].published() == 1);
        assert(next.unwrap()[2] == initial[2]);
        assert(owner.reserved(next.unwrap()));
    }
}

#[verus_verify(spinoff_prover)]
fn a_reserved_clear_discards_the_visible_item_and_releases_both_heads() {
    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked rights;
    }
    let (queue, producer, owner) = {
        proof_with! { Ghost(true) => (Tracked(histories), Tracked(births), Tracked(rights)) }
        PartitionedMpmcQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    let alias = owner.clone();
    let sibling = owner.clone();
    proof! { sibling.shared_consumers(); }
    let parts = sibling.into_partitions();
    let selected = &parts[1];
    proof_decl! {
        alias.shared_consumers();
        assert(alias.consumer_partitions() == owner.consumer_partitions());
        queue.configured()[0].issued_consumer_shared(&alias.consumer_partitions()[0]);
        assert(!alias.checked_out());
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 91)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost handles = alias.consumer_partitions();
        queue.partition_ready(0);
        queue.partition_ready(1);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &handles[0]);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &handles[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 91u64, view@,
        );
        ThreadView::contains_refl(view@);
        session.visible_offer(&handles[1], &offer, 91u64, view@);
        assert(offer.slot_position() == 0);
        let tracked mut pubs = crate::queues::MpPublications::empty();
        assert(*selected == handles[1]);
        pubs.include(create_open_invariant_credit(), selected, &offer, view@);
        let tracked mut known = Map::tracked_empty();
        known.tracked_insert(1int, &pubs);
        let ghost before = view@;
        let ghost obs;
        let tracked receipt;
        let tracked next;
    }
    let cleared = {
        proof_with! {
            Tracked(&mut consume), Tracked(None), Tracked(Some((rights.tracked_unwrap(), view))),
            Tracked(known) => (Ghost(obs), Tracked(receipt), Tracked(next))
        }
        alias.clear()
    };
    proof! {
        assert(cleared);
        receipt.expose_all(handles, cleared, obs);
        assert(next.is_some() && owner.reserved(next.unwrap()));
        assert(known.get(1) == Some(&pubs));
        let tracked empty = receipt.batch(0usize);
        let tracked first = mp.sessions.tracked_borrow(0);
        let tracked zero = heads.heads.tracked_borrow(0);
        first.consumer_head_ready_monotonic(zero, start, before);
        let tracked empty_release = empty.head.tracked_borrow();
        first.bind_head_observation(&handles[0], empty_release);
        first.head_position_budget_bound(
            create_open_invariant_credit(), zero, mp.budgets.tracked_borrow(0), empty_release, before,
        );
        assert(empty.start == 0 && empty.end == 0);
        assert(next.unwrap()[0].published() == 0);
        let tracked batch = receipt.batch(1usize);
        assert(batch.start == 0 && receipt.acquired_head(1usize) == 0);
        assert(pubs.visible(&handles[1], 0, before));
        assert(batch.count > 0);
        let tracked release = batch.head.tracked_borrow();
        session.bind_head_observation(&handles[1], release);
        session.head_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), release, before,
        );
        assert(batch.count == 1 && batch.end == 1);
        let tracked value = batch.multi.tracked_borrow(0);
        session.bind_dequeue(&handles[1], value);
        session.dequeued_matches_offer(create_open_invariant_credit(), value, &offer, 91u64);
        assert(batch.items[0] == 91u64 && batch.after.contains(value.published_view()));
        assert(next.unwrap()[1].published() == 1);
        assert(receipt.releases()[1usize].spsc_progress().unwrap().0 == 1);
    }
}

/// The dispatch scan borrows its winner a second time. Both reads witness the
/// original release and a later poll consumes that exact retained ticket.
#[verus_verify(spinoff_prover)]
fn both_partition_peeks_preserve_the_single_writer_release_until_poll() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked offered;
        let ghost prior = consumer.live_consumers()[0];
        let ghost checkout = consumer.checkout_view();
        prior.spsc_attached_later(consumer.acquired_views()[0]@, checkout);
    }
    let sent = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(offered)) }
        producer.offer_to(0, 73)
    };
    proof_decl! {
        let tracked enq = offered.tracked_unwrap();
        let tracked mut view = producer.borrow_checkout_view();
        assert(sent == Ok(()) && enq.registry() == prior.spsc_registry() && enq.ticket() == 0);
        let tracked visits;
        let tracked borrowed;
    }
    let peeked = {
        proof_with! { Tracked(&view), Tracked(&mut consume), Tracked(None)
        => (_, Tracked(visits), Tracked(borrowed)) }
        consumer.peek()
    };
    proof_decl! {
        let tracked mut visits = visits;
        let tracked visit = visits.tracked_remove(0).0;
        prior.spsc_attached_later(checkout, visit.before);
        ThreadView::contains_trans(visit.before, view@, enq.published_view());
        if visit.item.is_none() {
            visit.empty.tracked_borrow().excludes_visible(&enq, visit.before);
        }
        visit.spsc.tracked_borrow().agrees_with(&enq);
        assert(peeked matches Some(v) && *v == 73u64);
        let ghost winner = Dispatch::Peek { peek_handle: consumer.consumer_partitions()[0], peek_result: Some(73u64) };
        assert(consume.events().skip(0) =~= consume.events());
        assert(consume.events()[0] == winner && consume.events()[1] == winner);
        let tracked retained = borrowed.tracked_unwrap().spsc.tracked_unwrap();
        retained.agrees_with(&enq);
        assert(retained.ticket() == 0 && retained.item() == 73);
        assert(consumer.checkout_view().contains(enq.published_view()));
        assert(consumer.live_consumers()[0].spsc_ticket() == 0);
        let ghost held = consumer.live_consumers()[0];
        let ghost after_scan = consumer.checkout_view();
        let tracked targeted;
    }
    let front = {
        proof_with! { Tracked(&view), Tracked(&mut consume), Tracked(None) => (_, Tracked(targeted)) }
        consumer.peek_partition(0)
    };
    proof_decl! {
        held.spsc_attached_later(after_scan, targeted.unwrap().before);
        assert(front matches Some(v) && *v == 73u64);
        assert(targeted.unwrap().spsc.unwrap().ticket() == retained.ticket());
        let ghost parked = consumer.live_consumers()[0];
        let ghost seen = consumer.checkout_view();
        let tracked receipt;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(receipt)) }
        consumer.poll_partition(0)
    };
    proof_decl! {
        let tracked visit = receipt.tracked_unwrap();
        parked.spsc_attached_later(seen, visit.before);
        retained.agrees_with_dequeue(visit.spsc.tracked_borrow());
        assert(item == Some(73u64) && consumer.live_consumers()[0].spsc_ticket() == 1);
        let ghost first = consumer.live_consumers()[0];
        let ghost before = consumer.checkout_view();
        let tracked reads;
    }
    let _next = {
        proof_with! { Tracked(&view), Tracked(&mut consume), Tracked(None) => (_, Tracked(reads), _) }
        consumer.peek()
    };
    proof! {
        first.spsc_attached_later(before, reads[0].0.before);
        assert(consumer.live_consumers()[0].spsc_attached_at(consumer.checkout_view()));
        assert(consumer.live_consumers()[0].spsc_ticket() == 1);
    }
}

#[verus_verify(spinoff_prover)]
fn a_partition_borrow_projects_the_visible_winner_into_the_next_poll() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        crate::queues::Multi::permits_shared_ownership();
        let tracked births;
        let tracked histories;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedMpscQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 42)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost before = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        before[0].mp_attached_later(consumer.acquired_views()[0]@, checkout);
        before[1].mp_attached_later(consumer.acquired_views()[1]@, checkout);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &before[0]);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &before[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 42u64, view@,
        );
        assert(offer.slot_position() == 0);
        ThreadView::contains_refl(view@);
        session.visible_offer(&before[1], &offer, 42u64, view@);
        let tracked mut visible = Map::tracked_empty();
        visible.tracked_insert(1, offer);
        assert(consumer.visible_entries(Some(&visible), view@));
        let ghost initial = consumer;
        let ghost lookups;
        let tracked visits;
        let tracked borrowed;
    }
    let peeked = {
        proof_with! {
            Tracked(&view), Tracked(&mut consume), Tracked(Some(&visible))
                => (Ghost(lookups), Tracked(visits), Tracked(borrowed))
        }
        consumer.peek()
    };
    proof_decl! {
        let ghost first = visits[0].0;
        before[0].mp_attached_later(checkout, first.before);
        let tracked read = visits.tracked_borrow(0).0.read.tracked_borrow();
        if read.item().is_some() {
            let tracked session = mp.sessions.tracked_borrow(0);
            let tracked head = heads.heads.tracked_borrow(0);
            ThreadView::contains_trans(first.before, view@, start);
            session.consumer_head_ready_monotonic(head, start, first.before);
            session.read_position_budget_bound(
                create_open_invariant_credit(), &before[0], head, mp.budgets.tracked_borrow(0),
                read, first.before, visits[0].1@,
            );
        }
        assert(read.unavailable() && read.position() == Some(0int));
        assert(lookups.0.len() >= 2);
        assert(visits[1].0.read.unwrap().position() == Some(0int));
        assert(visits[1].0.item == Some(42u64));
        assert(lookups.0.len() == 2 && !visits.contains_key(2));
        assert(peeked matches Some(v) && *v == 42u64);
        let ghost winner = Dispatch::Peek { peek_handle: consumer.consumer_partitions()[1], peek_result: Some(42u64) };
        assert(consume.events().skip(0) =~= consume.events());
        assert(consume.events()[1] == winner && consume.events()[2] == winner);
        consumer.same_partition_consumer(&initial, 0);
        let ghost missed = consumer.live_consumers()[0];
        missed.same_handle_preserves_consumer(&before[0], &queue.configured()[0]);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &missed);
        assert(missed.mp_attached_at(consumer.checkout_view()) && missed.mp_consumed() == 0);
        assert(borrowed.unwrap().read.unwrap().position() == Some(0int));
        let tracked hit = borrowed.tracked_unwrap();
        let ghost after = consumer.checkout_view();
        let tracked read = hit.read.tracked_unwrap();
        consumer.same_partition_consumer(&initial, 1);
        let ghost parked = consumer.live_consumers()[1];
        read.same_consumer(&before[1], &parked, hit.before, after);
        let tracked projected = read.into_projection(&parked, hit.before, after);
        let tracked mut seen = consumer.borrow_checkout_view();
        assert(after == seen@);
        assert(consumer.visible_entry(1, Some(&projected), seen@));
        let tracked receipt;
    }
    let item = {
        proof_with! { Tracked(&mut seen), Tracked(&mut consume), Tracked(Some(&projected))
        => (_, Tracked(receipt)) }
        consumer.poll_partition(1)
    };
    proof_decl! {
        assert(item == Some(42u64));
        assert(receipt.unwrap().mp.unwrap().position() == 0);
        assert(consumer.live_consumers()[1].mp_consumed() == 1);
        missed.mp_attached_later(after, consumer.checkout_view());
        let ghost first_offer = view@;
        let tracked second;
    }
    let sent_later = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(second)) }
        producer.offer_to(0, 19)
    };
    proof_decl! {
        assert(sent_later == Ok(()));
        let tracked offered = second.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked head = heads.heads.tracked_borrow(0);
        ThreadView::contains_trans(view@, first_offer, start);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(0), &offered, 19u64, view@,
        );
        ThreadView::contains_refl(view@);
        session.visible_offer(&missed, &offered, 19u64, view@);
        assert(consumer.visible_entry(0, Some(&offered), view@));
        let tracked next;
    }
    let later = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&offered))
        => (_, Tracked(next)) }
        consumer.poll_partition(0)
    };
    proof! {
        assert(later == Some(19u64) && next.unwrap().mp.unwrap().position() == 0);
    }
}

/// A predicate stops at the actual visible ticket. A second partition and its
/// callback state are unaffected by a targeted visit.
#[verus_verify(spinoff_prover)]
fn a_targeted_stop_retains_the_visible_ticket_for_the_next_poll() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked offered;
        let ghost original = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        original[1].spsc_attached_later(consumer.acquired_views()[1]@, checkout);
    }
    let sent = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(offered)) }
        producer.offer_to(1, 19)
    };
    proof_decl! {
        let tracked enq = offered.tracked_unwrap();
        let tracked mut view = producer.borrow_checkout_view();
        let ghost published = view@;
        assert(sent == Ok(()) && enq.registry() == original[1].spsc_registry() && enq.ticket() == 0);
        let tracked receipt;
    }
    let stop = verus_exec_expr! { |x: &u64| -> (hit: bool) ensures hit == (*x == 19) { *x == 19 } };
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(receipt))
        }
        consumer.drain_partition_while(1, |_item| {}, stop, 3)
    };
    proof_decl! {
        let tracked visit = receipt.tracked_unwrap();
        original[1].spsc_attached_later(checkout, visit.before);
        ThreadView::contains_trans(visit.before, published, enq.published_view());
        if visit.items.len() > 0 {
            visit.spsc.tracked_borrow(0).agrees_with(&enq);
            assert(visit.items[0] == 19u64);
        }
        assert(count == Some(0u64));
        if visit.stopped.is_none() {
            visit.empty.tracked_borrow().excludes_visible(&enq, visit.before);
        }
        let tracked retained = visit.held.tracked_unwrap();
        retained.agrees_with(&enq);
        assert(retained.item() == 19 && retained.ticket() == 0);
        assert(visit.stopped == Some(19u64) && view@.contains(enq.published_view()));
        assert(consumer.live_consumers()[0] == original[0]);
        let tracked zero;
        let ghost prior = consumer.live_consumers()[1];
        let ghost prev = consumer.checkout_view();
    }
    let got = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(zero)) }
        consumer.drain_partition(1, |_item| {}, 0)
    };
    proof_decl! {
        let tracked batch = zero.tracked_unwrap();
        prior.spsc_attached_later(prev, batch.before);
        let ghost next = consumer.live_consumers()[1];
        assert(got == Some(0u64) && batch.items.len() == 0);
        assert(prior.spsc_held_peek());
        assert(next.spsc_attached_at(consumer.checkout_view()));
        assert(next.spsc_held_peek());
        assert(next.spsc_held_item() == prior.spsc_held_item());
        assert(next.spsc_front_ready() && next.spsc_ticket() == retained.ticket());
        let ghost parked = next;
        let ghost seen = consumer.checkout_view();
        let tracked polled;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(polled)) }
        consumer.poll_partition(1)
    };
    proof! {
        let tracked read = polled.tracked_unwrap();
        parked.spsc_attached_later(seen, read.before);
        retained.agrees_with_dequeue(read.spsc.tracked_borrow());
        assert(item == Some(19u64) && consumer.live_consumers()[1].spsc_ticket() == 1);
    }
}

/// The borrowed callback leaves the multi-producer winner available to a
/// later operation through the same reserved consumer.
#[verus_verify(spinoff_prover)]
fn a_reserved_targeted_drain_stops_at_the_visible_publication() {
    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked rights;
    }
    let (queue, producer, owner) = {
        proof_with! { Ghost(true) => (Tracked(histories), Tracked(births), Tracked(rights)) }
        PartitionedMpmcQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    let alias = owner.clone();
    proof_decl! {
        alias.shared_consumers();
        assert(alias.consumer_partitions() == owner.consumer_partitions());
        queue.configured()[0].issued_consumer_shared(&alias.consumer_partitions()[0]);
        assert(!alias.checked_out());
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 91)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost handles = alias.consumer_partitions();
        queue.partition_ready(1);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &handles[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 91u64, view@,
        );
        ThreadView::contains_refl(view@);
        session.visible_offer(&handles[1], &offer, 91u64, view@);
        assert(offer.slot_position() == 0);
        let tracked mut prefix = MpPublications::empty();
        prefix.include_from_session(create_open_invariant_credit(), session, &handles[1], &offer, view@);
        let ghost initial = rights.unwrap();
        let tracked batch;
        let tracked idle;
    }
    let stop = verus_exec_expr! { |x: &u64| -> (hit: bool) ensures hit == (*x == 91) { *x == 91 } };
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(prefix)), Tracked(None), Tracked(rights)
                => (_, Tracked(batch), Tracked(idle))
        }
        alias.drain_partition_while(1, |_item| {}, stop, 2)
    };
    proof_decl! {
        let tracked visit = batch.tracked_unwrap();
        if visit.items.len() > 0 {
            let tracked first = visit.mp.tracked_borrow(0);
            session.bind_dequeue(&handles[1], first);
            session.dequeued_matches_offer(create_open_invariant_credit(), first, &offer, 91u64);
            assert(visit.items[0] == 91u64);
        }
        assert(count == Some(0u64));
        assert(visit.stopped == Some(91u64) && visit.miss.is_none());
        assert(idle.unwrap()[0] == initial[0] && idle.unwrap()[2] == initial[2]);
        assert(idle.unwrap()[1].published() == 0);
        let tracked hit = visit.stop.tracked_unwrap();
        let tracked retained = hit.into_projection(&handles[1], visit.before, visit.after);
        assert(retained.slot_position() == 0);
        let tracked next;
        let tracked receipt;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&retained)), Tracked(None), Tracked(idle)
                => (_, Tracked(receipt), Tracked(next))
        }
        owner.poll_partition(1)
    };
    proof_decl! {
        assert(item == Some(91u64) && next.unwrap()[1].published() == 1);
        let tracked visit = receipt.tracked_unwrap();
        let tracked first = visit.mp.tracked_borrow();
        session.bind_dequeue(&handles[1], first);
        session.dequeued_matches_offer(create_open_invariant_credit(), first, &offer, 91u64);
        assert(view@.contains(offer.completed_at()));
        let tracked short;
        let tracked returned;
    }
    let after_poll = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(None), Tracked(None), Tracked(next)
                => (_, Tracked(short), Tracked(returned))
        }
        alias.drain_partition(1, |_item| {}, 1)
    };
    proof! {
        let tracked batch = short.tracked_unwrap();
        if batch.items.len() > 0 {
            let tracked release = batch.head.tracked_borrow();
            session.bind_head_observation(&handles[1], release);
            session.head_position_budget_bound(
                create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), release, start,
            );
            assert(batch.mp[0].position() == 1);
        }
        assert(after_poll == Some(0u64));
        let tracked miss = batch.miss.tracked_borrow();
        assert(miss.position() == Some(1int));
        assert(miss.unavailable() && !miss.busy());
        assert(returned.unwrap()[1].published() == 1 && owner.reserved(returned.unwrap()));
    }
}

/// Equal callback values belong to distinct FIFO positions. An invalid index
/// makes no dispatch, while a zero budget on a valid partition records a visit.
#[verus_verify(spinoff_prover)]
fn a_targeted_drain_consumes_both_equal_tickets_in_order() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked first;
        let tracked second;
        let ghost original = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        original[1].spsc_attached_later(consumer.acquired_views()[1]@, checkout);
    }
    let a = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(first)) }
        producer.offer_to(1, 25)
    };
    proof_decl! { let ghost after_a = producer.checkout_view(); }
    let b = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(second)) }
        producer.offer_to(1, 25)
    };
    proof_decl! {
        let tracked one = first.tracked_unwrap();
        let tracked two = second.tracked_unwrap();
        let tracked mut view = producer.borrow_checkout_view();
        assert(a == Ok(()) && b == Ok(()));
        assert(one.ticket() == 0 && two.ticket() == 1);
        ThreadView::contains_trans(view@, after_a, one.published_view());
        let ghost published = view@;
        let ghost prior = consume.events();
        let tracked absent;
    }
    let missing = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(absent)) }
        consumer.drain_partition(2, |_item| {}, 1)
    };
    proof_decl! {
        assert(missing.is_none() && absent.is_none() && consume.events() == prior);
        assert(consumer.live_consumers()[1] == original[1]);
        let tracked zero;
    }
    let none = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(zero)) }
        consumer.drain_partition(1, |_item| {}, 0)
    };
    proof_decl! {
        let tracked empty = zero.tracked_unwrap();
        original[1].spsc_attached_later(checkout, empty.before);
        assert(none == Some(0u64) && empty.items.len() == 0 && empty.empty.is_none());
        assert(consume.events().len() == prior.len() + 1);
        let ghost start = view@;
        let ghost start_handle = consumer.live_consumers()[1];
        assert(start_handle.spsc_ticket() == 0);
        let tracked receipt;
    }
    let callback = |_item: u64| {};
    let count = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(receipt)) }
        consumer.drain_partition(1, callback, 2)
    };
    proof! {
        let tracked visit = receipt.tracked_unwrap();
        start_handle.spsc_attached_later(start, visit.before);
        ThreadView::contains_trans(visit.before, start, published);
        ThreadView::contains_trans(visit.before, published, one.published_view());
        ThreadView::contains_trans(visit.before, published, two.published_view());
        if visit.items.len() == 0 {
            visit.empty.tracked_borrow().excludes_visible(&one, visit.before);
        }
        if visit.items.len() == 1 {
            visit.empty.tracked_borrow().excludes_visible(&two, visit.before);
        }
        assert(count == Some(2u64));
        let tracked first_read = visit.spsc.tracked_borrow(0);
        let tracked second_read = visit.spsc.tracked_borrow(1);
        first_read.agrees_with(&one);
        second_read.agrees_with(&two);
        assert(first_read.ticket() < second_read.ticket());
        assert(visit.items[0] == 25u64 && visit.items[1] == 25u64);
        assert(view@.contains(first_read.published_view()) && view@.contains(second_read.published_view()));
        assert(call_ensures(callback, (visit.items[0],), ()));
        assert(call_ensures(callback, (visit.items[1],), ()));
        assert(consumer.live_consumers()[1].spsc_ticket() == 2);
        assert(consumer.live_consumers()[0] == original[0]);
    }
}

/// A single reader can reuse the publication map across calls. A stop
/// leaves the same position for a second check and a later poll.
#[verus_verify(spinoff_prover)]
fn a_single_reader_can_recheck_a_stopped_publication_before_polling() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        crate::queues::Multi::permits_shared_ownership();
        let tracked births;
        let tracked histories;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedMpscQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(1, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(1, 42)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost before = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        before[1].mp_attached_later(consumer.acquired_views()[1]@, checkout);
        mp.sessions[1].bind_consumer(&queue.configured()[1], &before[1]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(1);
        let tracked head = heads.heads.tracked_borrow(1);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(1), &offer, 42u64, view@,
        );
        assert(offer.slot_position() == 0);
        ThreadView::contains_refl(view@);
        session.visible_offer(&before[1], &offer, 42u64, view@);
        let tracked mut known = MpPublications::empty();
        known.include_from_session(create_open_invariant_credit(), session, &before[1], &offer, view@);
        let ghost published = view@;
        let ghost initial = consumer;
        let tracked first;
    }
    let stop = verus_exec_expr! { |x: &u64| -> (hit: bool) ensures hit == (*x == 42) { *x == 42 } };
    let count = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&known)) => (_, Tracked(first)) }
        consumer.drain_partition_while(1, |_item| {}, stop, 1)
    };
    proof_decl! {
        let tracked visit = first.tracked_unwrap();
        before[1].mp_attached_later(checkout, visit.before);
        known.carry_visibility(&before[1], 0, published, visit.before);
        consumer.same_partition_consumer(&initial, 1);
        let ghost parked = consumer.live_consumers()[1];
        parked.same_handle_preserves_consumer(&before[1], &queue.configured()[1]);
        session.bind_consumer(&queue.configured()[1], &parked);
        if visit.items.len() > 0 {
            let tracked removed = visit.mp.tracked_borrow(0);
            session.bind_dequeue(&parked, removed);
            session.dequeued_matches_offer(create_open_invariant_credit(), removed, &offer, 42u64);
            assert(visit.items[0] == 42u64);
        }
        assert(count == Some(0u64));
        assert(visit.stopped == Some(42u64) && visit.stop.unwrap().position() == Some(0int));
        assert(parked.mp_held_peek() && parked.mp_consumed() == 0);
        let ghost held = consumer;
        let tracked zero;
        let ghost prior = consumer.live_consumers()[1];
        let ghost prev = consumer.checkout_view();
    }
    let got = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(zero)) }
        consumer.drain_partition(1, |_item| {}, 0)
    };
    proof_decl! {
        let tracked batch = zero.tracked_unwrap();
        prior.mp_attached_later(prev, batch.before);
        let ghost next = consumer.live_consumers()[1];
        assert(got == Some(0u64) && batch.items.len() == 0);
        assert(prior.mp_held_peek());
        assert(next.mp_attached_at(consumer.checkout_view()));
        assert(next.mp_held_peek());
        assert(next.mp_held_item() == prior.mp_held_item());
        assert(next.mp_consumed() == 0 && next.mp_held_item() == Some(42u64));
        consumer.same_partition_consumer(&held, 1);
        next.same_handle_preserves_consumer(&parked, &queue.configured()[1]);
        let ghost parked = next;
        let tracked second;
        let ghost after = view@;
        let ghost intermediate = consumer;
    }
    let retry = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&known)) => (_, Tracked(second)) }
        consumer.drain_partition_while(1, |_item| {}, stop, 1)
    };
    proof_decl! {
        let tracked visit = second.tracked_unwrap();
        parked.mp_attached_later(after, visit.before);
        consumer.same_partition_consumer(&intermediate, 1);
        let ghost current = consumer.live_consumers()[1];
        current.same_handle_preserves_consumer(&parked, &queue.configured()[1]);
        session.bind_consumer(&queue.configured()[1], &current);
        if visit.items.len() > 0 {
            let tracked removed = visit.mp.tracked_borrow(0);
            session.bind_dequeue(&current, removed);
            session.dequeued_matches_offer(create_open_invariant_credit(), removed, &offer, 42u64);
            assert(visit.items[0] == 42u64);
        }
        assert(retry == Some(0u64) && visit.stopped == Some(42u64));
        let tracked hit = visit.stop.tracked_unwrap();
        hit.same_consumer(&parked, &current, visit.before, visit.after);
        let tracked projected = hit.into_projection(&current, visit.before, visit.after);
        assert(consumer.visible_entry(1, Some(&projected), view@));
        let tracked receipt;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(&projected)) => (_, Tracked(receipt))
        }
        consumer.poll_partition(1)
    };
    proof! {
        assert(item == Some(42u64) && receipt.unwrap().mp.unwrap().position() == 0);
        assert(consumer.live_consumers()[1].mp_consumed() == 1);
    }
}

/// Matching the predicate shortens just the first visit. The next partition
/// can spend the remaining budget, and a later poll takes the retained item.
#[verus_verify(spinoff_prover)]
fn a_stopped_partition_passes_the_budget_to_the_next_partition() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 4)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let tracked first;
        let tracked second;
        let ghost original = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        original[0].spsc_attached_later(consumer.acquired_views()[0]@, checkout);
        original[1].spsc_attached_later(consumer.acquired_views()[1]@, checkout);
    }
    let a = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(first)) }
        producer.offer_to(0, 19)
    };
    proof_decl! { let ghost after_a = producer.checkout_view(); }
    let b = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(second)) }
        producer.offer_to(1, 25)
    };
    proof_decl! {
        let tracked one = first.tracked_unwrap();
        let tracked two = second.tracked_unwrap();
        let tracked mut view = producer.borrow_checkout_view();
        assert(a == Ok(()) && b == Ok(()));
        ThreadView::contains_trans(view@, after_a, one.published_view());
        let ghost published = view@;
        let tracked scan;
        let tracked batches;
    }
    let callback = |_item: u64| {};
    let stop = verus_exec_expr! { |x: &u64| -> (hit: bool) ensures hit == (*x == 19) { *x == 19 } };
    let count = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (Tracked(scan), Tracked(batches)) }
        consumer.drain_while(callback, stop, 1)
    };
    proof_decl! {
        let ghost visits = scan.visits();
        assert(visits.len() > 0 && visits[0].0 == 0 && visits[0].1.1 == 1);
        assert(batches.contains_key(0));
        let tracked first = batches.tracked_borrow(0);
        assert(first.tested(Some(stop)));
        original[0].spsc_attached_later(checkout, first.before);
        ThreadView::contains_trans(first.before, published, one.published_view());
        if first.items.len() > 0 {
            first.spsc.tracked_borrow(0).agrees_with(&one);
            assert(first.items[0] == 19u64);
        }
        if first.stopped.is_none() {
            first.empty.tracked_borrow().excludes_visible(&one, first.before);
        }
        let tracked retained = first.held.tracked_borrow();
        retained.agrees_with(&one);
        assert(first.stopped == Some(19u64) && visits[0].1.2 == 0);
        assert(visits.len() == 2 && visits[1].0 == 1 && visits[1].1.1 == 1);
        assert(batches.contains_key(1));
        let tracked second = batches.tracked_borrow(1);
        assert(second.tested(Some(stop)) && second.delivered(callback));
        ThreadView::contains_trans(second.before, first.before, checkout);
        original[1].spsc_attached_later(checkout, second.before);
        ThreadView::contains_trans(second.before, first.before, published);
        ThreadView::contains_trans(second.before, published, two.published_view());
        if second.stopped.is_some() {
            second.held.tracked_borrow().agrees_with(&two);
            assert(second.stopped == Some(25u64));
        }
        if second.items.len() == 0 {
            second.empty.tracked_borrow().excludes_visible(&two, second.before);
        }
        second.spsc.tracked_borrow(0).agrees_with(&two);
        assert(count == 1 && second.items[0] == 25u64);
        assert(call_ensures(callback, (second.items[0],), ()));
        assert(consumer.live_consumers()[1].spsc_ticket() == 1);
        let ghost parked = consumer.live_consumers()[0];
        let ghost seen = consumer.checkout_view();
        assert(parked.spsc_attached_at(seen) && parked.spsc_ticket() == 0);
        let tracked next;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(&mut consume), Tracked(None) => (_, Tracked(next)) }
        consumer.poll_partition(0)
    };
    proof! {
        let tracked read = next.tracked_unwrap();
        parked.spsc_attached_later(seen, read.before);
        retained.agrees_with_dequeue(read.spsc.tracked_borrow());
        assert(item == Some(19u64) && consumer.live_consumers()[0].spsc_ticket() == 1);
    }
}

/// Starting at the last partition visits it before wrapping to zero.
/// The first matching dequeue spends the budget and the middle claim stays untouched.
#[verus_verify(spinoff_prover)]
fn a_wrapped_drain_returns_the_unvisited_middle_claim() {
    proof_decl! {
        crate::queues::Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked rights;
    }
    let (queue, producer, owner) = {
        proof_with! { Ghost(true) => (Tracked(histories), Tracked(births), Tracked(rights)) }
        PartitionedMpmcQueue::<u64>::with_partitions_and_handles(3, 4)
    };
    let alias = owner.clone();
    proof_decl! {
        alias.shared_consumers();
        assert(alias.consumer_partitions() == owner.consumer_partitions());
        queue.configured()[0].issued_consumer_shared(&alias.consumer_partitions()[0]);
        assert(!alias.checked_out());
        let tracked (mut produce, mut consume) = histories;
        let tracked (mut mp, heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        assert(mp.has_budget(0, 2));
        let ghost start = view@;
        let tracked granted;
    }
    let sent = {
        proof_with! { Tracked(&mut produce), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(granted)) }
        producer.offer_to(0, 91)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost handles = alias.consumer_partitions();
        queue.partition_ready(0);
        queue.partition_ready(2);
        mp.sessions[2].bind_consumer(&queue.configured()[2], &handles[2]);
        mp.sessions[0].bind_consumer(&queue.configured()[0], &handles[0]);
        let tracked offer = granted.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked head = heads.heads.tracked_borrow(0);
        session.consumer_head_ready_monotonic(head, start, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), head, mp.budgets.tracked_borrow(0), &offer, 91u64, view@,
        );
        ThreadView::contains_refl(view@);
        session.visible_offer(&handles[0], &offer, 91u64, view@);
        assert(offer.slot_position() == 0);
        let tracked mut prefix = MpPublications::empty();
        prefix.include_from_session(create_open_invariant_credit(), session, &handles[0], &offer, view@);
        let tracked mut prefixes = Map::tracked_empty();
        prefixes.tracked_insert(0, prefix);
        let ghost initial = rights.unwrap();
        let ghost published = view@;
        let ghost prior = consume.events();
        let tracked no_visits;
        let tracked no_batches;
        let tracked untouched;
    }
    let zero = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(None), Tracked(None), Tracked(rights)
                => (Tracked(no_visits), Tracked(no_batches), Tracked(untouched))
        }
        alias.drain(|_item| {}, 0)
    };
    proof_decl! {
        assert(zero == 0 && no_visits.visits().len() == 0);
        assert(no_batches.dom().is_empty() && view@ == published);
        assert(consume.events() =~= prior);
        assert(untouched.unwrap()[0] == initial[0] && untouched.unwrap()[1] == initial[1]);
        assert(untouched.unwrap()[2] == initial[2]);
        let tracked scan;
        let tracked batches;
        let tracked next;
    }
    let callback = |_item: u64| {};
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(&mut consume), Tracked(Some(prefixes)), Tracked(None), Tracked(untouched)
                => (Tracked(scan), Tracked(batches), Tracked(next))
        }
        alias.drain_from(callback, 1, 5)
    };
    proof! {
        let ghost visits = scan.visits();
        assert(handles.len() == 3);
        assert(5usize % 3usize == 2usize) by (compute);
        assert(visits.len() > 0);
        assert(visits[0].0 == 2);
        assert(visits[0].1.1 == 1);
        assert(batches.contains_key(2));
        let tracked empty = batches.tracked_borrow(2);
        if empty.items.len() > 0 {
            let tracked last = mp.sessions.tracked_borrow(2);
            let tracked zero = heads.heads.tracked_borrow(2);
            last.consumer_head_ready_monotonic(zero, start, published);
            let tracked released = empty.head.tracked_borrow();
            last.bind_head_observation(&handles[2], released);
            last.head_position_budget_bound(
                create_open_invariant_credit(), zero, mp.budgets.tracked_borrow(2), released, published,
            );
        }
        assert(visits[0].1.2 == 0 && next.unwrap()[2].published() == 0);
        let tracked miss = empty.miss.tracked_borrow();
        assert(miss.position() == Some(0int) && miss.unavailable() && !miss.busy());
        assert(visits.len() >= 2 && visits[1].0 == 0 && visits[1].1.1 == 1);
        assert(batches.contains_key(0));
        let tracked batch = batches.tracked_borrow(0);
        prefix.carry_visibility(&handles[0], 0, published, batch.before);
        assert(batch.items.len() == 1);
        let tracked first = batch.mp.tracked_borrow(0);
        session.bind_dequeue(&handles[0], first);
        session.dequeued_matches_offer(create_open_invariant_credit(), first, &offer, 91u64);
        assert(visits[1].1.2 == 1 && visits.len() == 2 && count == 1);
        assert(first.position() == 0 && batch.items[0] == 91u64);
        assert(call_ensures(callback, (batch.items[0],), ()));
        assert(view@.contains(first.published_view()));
        assert(next.unwrap()[0].published() == 1 && next.unwrap()[1] == initial[1]);
        assert(!batches.contains_key(1) && owner.reserved(next.unwrap()));
    }
}
