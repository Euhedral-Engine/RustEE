// verus: proven
//! Constructor-rooted single-producer clients across growing, bounded, pooled, checkout, and compact queues.

use super::queue::role_types::single_requires_exclusive_ownership;
use super::queue_utils::MAX_SIZE;
use super::{CompactPointer, PointerSpscQueue, SpscQueue};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
fn growing_spsc_handles_offer_and_fill_across_chunk_growth() {
    proof_decl! {
        let tracked mut p_view;
        let tracked _c_view;
        let tracked _birth;
    }
    let (queue, mut producer, _consumer) = {
        proof_with! { => (Tracked(p_view), Tracked(_c_view), Tracked(_birth)) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(queue.spsc_ready());
        assert(producer.spsc_attached_at(p_view@));
        assert(producer.spsc_registry() == queue.spsc_registry());
        assert(producer.spsc_ticket() == 0);
        assert(producer.requested_bounded_capacity().is_none());
    }

    // Three single-item offers (with duplicate 42) force chunk growth on a 2-slot chunk.
    proof_decl! { let tracked r0; }
    let res0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(42)
    };
    proof_decl! { let tracked r1; }
    let res1 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(42)
    };
    proof_decl! { let tracked r2; }
    let res2 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(7)
    };
    proof! {
        assert(res0 == Ok(()) && res1 == Ok(()) && res2 == Ok(()));
        let ghost e0 = r0.unwrap();
        let ghost e1 = r1.unwrap();
        let ghost e2 = r2.unwrap();
        assert(e0.registry() == queue.spsc_registry() && e0.ticket() == 0 && e0.item() == 42u64);
        assert(e1.registry() == queue.spsc_registry() && e1.ticket() == 1 && e1.item() == 42u64);
        assert(e2.registry() == queue.spsc_registry() && e2.ticket() == 2 && e2.item() == 7u64);
        assert(producer.spsc_ticket() == 3);
    }

    // Batch fill with duplicates spanning multiple chunks drains the entire Vec on normal return.
    let mut batch: Vec<u64> = Vec::new();
    batch.push(10);
    batch.push(42);
    batch.push(42);
    batch.push(99);
    proof_decl! { let tracked fill_receipts; }
    let taken = {
        proof_with! { Tracked(&mut p_view) => Tracked(fill_receipts) }
        producer.fill(&mut batch)
    };
    proof! {
        assert(taken == 4);
        assert(batch@.len() == 0);
        assert(producer.spsc_ticket() == 7);
        assert(fill_receipts.contains_key(0) && fill_receipts[0].ticket() == 3 && fill_receipts[0].item() == 10u64);
        assert(fill_receipts.contains_key(1) && fill_receipts[1].ticket() == 4 && fill_receipts[1].item() == 42u64);
        assert(fill_receipts.contains_key(2) && fill_receipts[2].ticket() == 5 && fill_receipts[2].item() == 42u64);
        assert(fill_receipts.contains_key(3) && fill_receipts[3].ticket() == 6 && fill_receipts[3].item() == 99u64);
        assert(fill_receipts[3].registry() == queue.spsc_registry());
    }
}

#[verus_verify]
fn pooled_growing_spsc_handles_fill_and_offer() {
    proof! { SpscQueue::<u64>::small_pool_limit_supported(4); }
    proof_decl! {
        let tracked mut p_view;
        let tracked _c_view;
        let tracked _birth;
    }
    let (queue, mut producer, _consumer) = {
        proof_with! { => (Tracked(p_view), Tracked(_c_view), Tracked(_birth)) }
        SpscQueue::<u64>::with_pool_and_handles(4, 4)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(producer.spsc_attached_at(p_view@));
        assert(producer.spsc_ticket() == 0);
    }

    let mut items: Vec<u64> = Vec::new();
    items.push(1);
    items.push(1);
    items.push(2);
    items.push(3);
    items.push(5);
    proof_decl! { let tracked batch_receipts; }
    let taken = {
        proof_with! { Tracked(&mut p_view) => Tracked(batch_receipts) }
        producer.fill(&mut items)
    };
    proof_decl! { let tracked tail_receipt; }
    let offered = {
        proof_with! { Tracked(&mut p_view) => Tracked(tail_receipt) }
        producer.offer(8)
    };
    proof! {
        assert(taken == 5 && items@.len() == 0);
        assert(offered == Ok(()));
        assert(batch_receipts.contains_key(0) && batch_receipts[0].ticket() == 0 && batch_receipts[0].item() == 1u64);
        assert(batch_receipts.contains_key(1) && batch_receipts[1].ticket() == 1 && batch_receipts[1].item() == 1u64);
        assert(batch_receipts.contains_key(4) && batch_receipts[4].ticket() == 4 && batch_receipts[4].item() == 5u64);
        let ghost last = tail_receipt.unwrap();
        assert(last.registry() == queue.spsc_registry() && last.ticket() == 5 && last.item() == 8u64);
        assert(producer.spsc_ticket() == 6);
    }
}

#[verus_verify]
fn growing_spsc_checkout_release_and_recheckout_resumes_cleanly() {
    proof_decl! { let tracked _birth; }
    let queue = {
        proof_with! { => Tracked(_birth) }
        SpscQueue::<u64>::new(2)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        let tracked mut view = ViewSeen::new();
    }
    let first = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    if first.is_some() {
        let mut producer = first.unwrap();
        proof_decl! {
            producer.attach_spsc_from_queue(&queue, view@);
            let ghost t0 = producer.spsc_ticket();
            let tracked r0;
        }
        let res0 = {
            proof_with! { Tracked(&mut view) => Tracked(r0) }
            producer.offer(100)
        };
        let mut batch: Vec<u64> = Vec::new();
        batch.push(200);
        batch.push(200);
        proof_decl! { let tracked r_batch; }
        let taken = {
            proof_with! { Tracked(&mut view) => Tracked(r_batch) }
            producer.fill(&mut batch)
        };
        proof! {
            assert(res0 == Ok(()) && r0.unwrap().ticket() == t0 && r0.unwrap().item() == 100u64);
            assert(taken == 2 && batch@.len() == 0);
            assert(r_batch.contains_key(0) && r_batch[0].ticket() == t0 + 1 && r_batch[0].item() == 200u64);
            assert(r_batch.contains_key(1) && r_batch[1].ticket() == t0 + 2 && r_batch[1].item() == 200u64);
            assert(producer.spsc_ticket() == t0 + 3);
            assert(producer.droppable(view@));
        }
        // Release the producer handle (as Drop does) and re-acquire it from the same queue.
        proof_decl! { let ghost _rel_store; let tracked _rel_receipt; }
        {
            proof_with! { Tracked(&mut view) => (Ghost(_rel_store), Tracked(_rel_receipt)) }
            producer.release_claim();
        }
    }

    let second = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    if second.is_some() {
        let mut producer = second.unwrap();
        proof_decl! {
            producer.attach_spsc_from_queue(&queue, view@);
            let ghost t_next = producer.spsc_ticket();
            let tracked r_next;
        }
        let res = {
            proof_with! { Tracked(&mut view) => Tracked(r_next) }
            producer.offer(300)
        };
        let mut more: Vec<u64> = Vec::new();
        more.push(400);
        more.push(500);
        proof_decl! { let tracked more_receipts; }
        let taken2 = {
            proof_with! { Tracked(&mut view) => Tracked(more_receipts) }
            producer.fill(&mut more)
        };
        proof! {
            assert(res == Ok(()) && r_next.unwrap().ticket() == t_next && r_next.unwrap().item() == 300u64);
            assert(taken2 == 2 && more@.len() == 0);
            assert(more_receipts.contains_key(0) && more_receipts[0].ticket() == t_next + 1 && more_receipts[0].item() == 400u64);
            assert(more_receipts.contains_key(1) && more_receipts[1].ticket() == t_next + 2 && more_receipts[1].item() == 500u64);
            assert(more_receipts[1].registry() == queue.spsc_registry());
        }
    }
}

#[verus_verify]
fn bounded_spsc_handles_preserve_order_refusal_and_suffix(a: u64, b: u64, c: u64, d: u64) {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut p_view;
        let tracked _c_view;
        let tracked _start;
    }
    let (queue, mut producer, _consumer) = {
        proof_with! { => (Tracked(p_view), Tracked(_c_view), Tracked(_start)) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(producer.spsc_attached_at(p_view@));
        assert(producer.requested_bounded_capacity() == Some(3u64));
        assert(producer.spsc_ticket() == 0);
    }

    proof_decl! { let tracked r0; }
    let res0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(a)
    };
    proof! {
        match res0 {
            Ok(()) => {
                assert(r0.unwrap().registry() == queue.spsc_registry());
                assert(r0.unwrap().ticket() == 0 && r0.unwrap().item() == a);
                assert(producer.spsc_ticket() == 1);
            }
            Err(back) => {
                assert(back == a && r0.is_none() && producer.spsc_ticket() == 0);
            }
        }
    }

    let mut vec: Vec<u64> = Vec::new();
    vec.push(a);
    vec.push(b);
    vec.push(c);
    vec.push(d);
    proof_decl! {
        let ghost before_fill_ticket = producer.spsc_ticket();
        let ghost original = vec@;
        let tracked fill_receipts;
    }
    let taken = {
        proof_with! { Tracked(&mut p_view) => Tracked(fill_receipts) }
        producer.fill(&mut vec)
    };
    proof! {
        assert(taken <= 4);
        assert(vec@ == original.skip(taken as int));
        assert(producer.spsc_ticket() == before_fill_ticket + taken as int);
        assert forall |i: int| 0 <= i < taken as int implies {
            &&& #[trigger] fill_receipts.contains_key(i)
            &&& fill_receipts[i].registry() == queue.spsc_registry()
            &&& fill_receipts[i].ticket() == before_fill_ticket + i
            &&& fill_receipts[i].item() == original[i]
        } by {};
    }
}

#[verus_verify]
fn bounded_spsc_free_checkout_offers_fills_and_releases(item: u64, extra: u64) {
    proof! { assert(2 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        SpscQueue::<u64>::bounded(2)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        let tracked mut view = queue.bounded_producer_checkout_view(2, &start);
    }
    let taken_handle = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    if taken_handle.is_some() {
        let mut producer = taken_handle.unwrap();
        proof_decl! {
            producer.attach_spsc_from_queue(&queue, view@);
            let ghost base = producer.spsc_ticket();
            let tracked r_offer;
        }
        let res = {
            proof_with! { Tracked(&mut view) => Tracked(r_offer) }
            producer.offer(item)
        };
        proof! {
            match res {
                Ok(()) => assert(r_offer.unwrap().item() == item && producer.spsc_ticket() == base + 1),
                Err(back) => assert(back == item && producer.spsc_ticket() == base),
            }
        }
        let mut rest: Vec<u64> = Vec::new();
        rest.push(extra);
        proof_decl! {
            let ghost orig_rest = rest@;
            let tracked r_fill;
        }
        let moved = {
            proof_with! { Tracked(&mut view) => Tracked(r_fill) }
            producer.fill(&mut rest)
        };
        proof! {
            assert(moved <= 1);
            assert(rest@ == orig_rest.skip(moved as int));
            if moved == 1 {
                assert(r_fill.contains_key(0) && r_fill[0].item() == extra);
            }
            assert(producer.droppable(view@));
        }
        proof_decl! { let ghost _store; let tracked _receipt; }
        {
            proof_with! { Tracked(&mut view) => (Ghost(_store), Tracked(_receipt)) }
            producer.release_claim();
        }
    }
}

#[verus_verify]
fn pointer_spsc_growing_and_bounded_offer_and_fill<T: CompactPointer>(
    a: T,
    b: T,
    c: T,
    d: T,
    e: T,
) {
    // Growing PointerSpscQueue with chunk_size 2 (forces growth across offer + fill).
    proof_decl! {
        let tracked mut gp_view;
        let tracked _gc_view;
        let tracked _gbirth;
    }
    let (gqueue, mut gprod, _gcons) = {
        proof_with! { => (Tracked(gp_view), Tracked(_gc_view), Tracked(_gbirth)) }
        PointerSpscQueue::<T>::new_with_handles(2)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(gprod.spsc_attached_at(gp_view@));
        assert(gprod.spsc_ticket() == 0);
    }
    proof_decl! { let tracked gr0; }
    let gres0 = {
        proof_with! { Tracked(&mut gp_view) => Tracked(gr0) }
        gprod.offer(a)
    };
    let mut gvec: Vec<T> = Vec::new();
    gvec.push(b);
    gvec.push(c);
    proof_decl! { let tracked gr_fill; }
    let gtaken = {
        proof_with! { Tracked(&mut gp_view) => Tracked(gr_fill) }
        gprod.fill(&mut gvec)
    };
    proof! {
        assert(gres0 == Ok(()) && gr0.unwrap().ticket() == 0 && gr0.unwrap().item() == a);
        assert(gtaken == 2 && gvec@.len() == 0);
        assert(gr_fill.contains_key(0) && gr_fill[0].ticket() == 1 && gr_fill[0].item() == b);
        assert(gr_fill.contains_key(1) && gr_fill[1].ticket() == 2 && gr_fill[1].item() == c);
        assert(gr_fill[1].registry() == gqueue.spsc_registry());
        assert(gprod.spsc_ticket() == 3);
    }

    // Bounded PointerSpscQueue exercises offer + fill with exact refusal/suffix preservation.
    proof! { assert(2 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut bp_view;
        let tracked _bc_view;
        let tracked _bstart;
    }
    let (bqueue, mut bprod, _bcons) = {
        proof_with! { => (Tracked(bp_view), Tracked(_bc_view), Tracked(_bstart)) }
        PointerSpscQueue::<T>::bounded_with_handles(2)
    };
    proof! {
        assert(bprod.spsc_attached_at(bp_view@));
        assert(bprod.spsc_ticket() == 0);
    }
    proof_decl! { let tracked br0; }
    let bres0 = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br0) }
        bprod.offer(d)
    };
    let mut bvec: Vec<T> = Vec::new();
    bvec.push(e);
    proof_decl! {
        let ghost borig = bvec@;
        let tracked br_fill;
    }
    let btaken = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br_fill) }
        bprod.fill(&mut bvec)
    };
    proof! {
        if bres0.is_ok() {
            assert(br0.unwrap().item() == d && br0.unwrap().ticket() == 0);
        } else {
            assert(bres0 == Err(d) && br0.is_none());
        }
        assert(btaken <= 1);
        assert(bvec@ == borig.skip(btaken as int));
        if btaken == 1 {
            assert(br_fill.contains_key(0) && br_fill[0].registry() == bqueue.spsc_registry());
            assert(br_fill[0].item() == e);
        }
    }
}

#[verus_verify]
fn consumer_peek_release_recheckout_and_poll_across_all_four_variants<T: CompactPointer>(
    x: T,
    y: T,
) {
    proof! { single_requires_exclusive_ownership(); }
    // 1. Growing TaggedSlot: offer -> peek -> release_claim -> try_consumer -> poll.
    proof_decl! {
        let tracked mut gp_view;
        let tracked mut gc_view;
        let tracked _gbirth;
    }
    let (gqueue, mut gprod, mut gcons) = {
        proof_with! { => (Tracked(gp_view), Tracked(gc_view), Tracked(_gbirth)) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! { let tracked gr0; }
    let _ = {
        proof_with! { Tracked(&mut gp_view) => Tracked(gr0) }
        gprod.offer(55)
    };
    {
        proof_decl! { let tracked _pk; }
        let _ = {
            proof_with! { Tracked(&mut gc_view) => Tracked(_pk) }
            gcons.peek()
        };
    }
    proof_decl! { let ghost _rel_s; let tracked _rel_r; }
    {
        proof_with! { Tracked(&mut gc_view), Tracked(&mut None) => (Ghost(_rel_s), Tracked(_rel_r)) }
        gcons.release_claim();
    }
    let re_g = {
        proof_with! { Tracked(&mut gc_view), Tracked(None), Tracked(&mut None) => _ }
        gqueue.try_consumer()
    };
    if re_g.is_some() {
        let mut c2 = re_g.unwrap();
        proof! { c2.attach_spsc_from_queue(&gqueue, gc_view@); }
        proof_decl! { let tracked _d; }
        let _ = {
            proof_with! { Tracked(&mut gc_view) => Tracked(_d) }
            c2.poll()
        };
        proof! { assert(c2.droppable(gc_view@)); }
    }

    // 2. Growing PointerSlot: offer -> peek -> release_claim -> try_consumer -> poll.
    proof_decl! {
        let tracked mut pp_view;
        let tracked mut pc_view;
        let tracked _pbirth;
    }
    let (pqueue, mut pprod, mut pcons) = {
        proof_with! { => (Tracked(pp_view), Tracked(pc_view), Tracked(_pbirth)) }
        PointerSpscQueue::<T>::new_with_handles(2)
    };
    proof_decl! { let tracked pr0; }
    let _ = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr0) }
        pprod.offer(x)
    };
    {
        proof_decl! { let tracked _pk; }
        let _ = {
            proof_with! { Tracked(&mut pc_view) => Tracked(_pk) }
            pcons.peek()
        };
    }
    proof_decl! { let ghost _rel_s; let tracked _rel_r; }
    {
        proof_with! { Tracked(&mut pc_view), Tracked(&mut None) => (Ghost(_rel_s), Tracked(_rel_r)) }
        pcons.release_claim();
    }
    let re_p = {
        proof_with! { Tracked(&mut pc_view), Tracked(None), Tracked(&mut None) => _ }
        pqueue.try_consumer()
    };
    if re_p.is_some() {
        let mut c2 = re_p.unwrap();
        proof! { c2.attach_spsc_from_queue(&pqueue, pc_view@); }
        proof_decl! { let tracked _d; }
        let _ = {
            proof_with! { Tracked(&mut pc_view) => Tracked(_d) }
            c2.poll()
        };
        proof! { assert(c2.droppable(pc_view@)); }
    }

    // 3. Bounded TaggedSlot: offer -> peek -> release_claim -> try_consumer -> poll.
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut bp_view;
        let tracked mut bc_view;
        let tracked _bstart;
    }
    let (bqueue, mut bprod, mut bcons) = {
        proof_with! { => (Tracked(bp_view), Tracked(bc_view), Tracked(_bstart)) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof_decl! { let tracked br0; }
    let _ = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br0) }
        bprod.offer(88)
    };
    {
        proof_decl! { let tracked _pk; }
        let _ = {
            proof_with! { Tracked(&mut bc_view) => Tracked(_pk) }
            bcons.peek()
        };
    }
    proof_decl! { let ghost _rel_s; let tracked _rel_r; }
    {
        proof_with! { Tracked(&mut bc_view), Tracked(&mut None) => (Ghost(_rel_s), Tracked(_rel_r)) }
        bcons.release_claim();
    }
    let re_b = {
        proof_with! { Tracked(&mut bc_view), Tracked(None), Tracked(&mut None) => _ }
        bqueue.try_consumer()
    };
    if re_b.is_some() {
        let mut c2 = re_b.unwrap();
        proof! { c2.attach_spsc_from_queue(&bqueue, bc_view@); }
        proof_decl! { let tracked _d; }
        let _ = {
            proof_with! { Tracked(&mut bc_view) => Tracked(_d) }
            c2.poll()
        };
        proof! { assert(c2.droppable(bc_view@)); }
    }

    // 4. Bounded PointerSlot: offer -> peek -> release_claim -> try_consumer -> poll.
    proof_decl! {
        let tracked mut bpp_view;
        let tracked mut bpc_view;
        let tracked _bpstart;
    }
    let (bpqueue, mut bpprod, mut bpcons) = {
        proof_with! { => (Tracked(bpp_view), Tracked(bpc_view), Tracked(_bpstart)) }
        PointerSpscQueue::<T>::bounded_with_handles(3)
    };
    proof_decl! { let tracked bpr0; }
    let _ = {
        proof_with! { Tracked(&mut bpp_view) => Tracked(bpr0) }
        bpprod.offer(y)
    };
    {
        proof_decl! { let tracked _pk; }
        let _ = {
            proof_with! { Tracked(&mut bpc_view) => Tracked(_pk) }
            bpcons.peek()
        };
    }
    proof_decl! { let ghost _rel_s; let tracked _rel_r; }
    {
        proof_with! { Tracked(&mut bpc_view), Tracked(&mut None) => (Ghost(_rel_s), Tracked(_rel_r)) }
        bpcons.release_claim();
    }
    let re_bp = {
        proof_with! { Tracked(&mut bpc_view), Tracked(None), Tracked(&mut None) => _ }
        bpqueue.try_consumer()
    };
    if re_bp.is_some() {
        let mut c2 = re_bp.unwrap();
        proof! { c2.attach_spsc_from_queue(&bpqueue, bpc_view@); }
        proof_decl! { let tracked _d; }
        let _ = {
            proof_with! { Tracked(&mut bpc_view) => Tracked(_d) }
            c2.poll()
        };
        proof! { assert(c2.droppable(bpc_view@)); }
    }
}
