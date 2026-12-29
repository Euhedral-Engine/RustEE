// verus: proven
//! Constructor-rooted single-producer clients across growing, bounded, pooled, checkout, and compact queues.

use super::queue::role_types::single_requires_exclusive_ownership;
use super::queue_utils::MAX_SIZE;
use super::{CompactPointer, PointerSpscQueue, Producer, Single, SpscQueue, TaggedSlot};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify]
fn growing_spsc_handles_offer_and_fill_across_chunk_growth() {
    proof_decl! {
        let tracked mut p_view;
        let tracked _c_view;
        let tracked _birth;
    }
    let (queue, mut producer, _consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(_c_view), Tracked(_birth), _) }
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
    proof_decl! {
        let ghost input = batch;
        let tracked fill_receipts;
    }
    let taken = {
        proof_with! { Tracked(&mut p_view) => Tracked(fill_receipts) }
        producer.fill(&mut batch)
    };
    proof! {
        assert(taken == 4);
        assert(batch@.len() == 0);
        assert(Producer::<u64, Single, TaggedSlot<u64>>::preserves_capacity(input, batch));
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
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(_c_view), Tracked(_birth), _) }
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
        proof_with! { Ghost(false) => (Tracked(_birth), _) }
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
    proof_decl! { let tracked prior; let ghost prior_tail; let tracked handoff; }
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
        proof_decl! { let tracked mut r_batch; }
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
            prior_tail = producer.spsc_ticket();
            prior = Some(r_batch.tracked_remove(1));
        }
        // Release the producer handle (as Drop does) and re-acquire it from the same queue.
        proof_decl! { let ghost _rel_store; let tracked _rel_receipt; }
        {
            proof_with! { Tracked(&mut view) => (Ghost(_rel_store), Tracked(_rel_receipt)) }
            producer.release_claim();
        }
        proof! {
            assert(_rel_receipt.writer_end() == Some(prior_tail));
            handoff = Some(_rel_receipt);
        }
    } else {
        proof! { prior = None; prior_tail = 0int; handoff = None; }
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
            let ghost direct = match &handoff {
                Some(release) => producer.acquired_writer_from(release),
                None => false,
            };
            if let Some(release) = &handoff {
                producer.writer_handoff(release);
                assert(direct ==> t_next == prior_tail);
            }
            if let Some(last) = &prior {
                last.before_writer(&producer, create_open_invariant_credit(), view@);
                assert(last.item() == 200u64 && last.ticket() == prior_tail - 1);
                assert(t_next >= prior_tail);
            }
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
            assert(prior.is_some() ==> r_next.unwrap().ticket() >= prior_tail);
            assert(direct ==> r_next.unwrap().ticket() == prior_tail);
            assert(direct ==> more_receipts[1].ticket() == prior_tail + 2);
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
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(_c_view), Tracked(_start), _) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(producer.spsc_attached_at(p_view@));
        assert(producer.requested_bounded_capacity() == Some(3u64));
        assert(producer.spsc_ticket() == 0);
    }

    proof_decl! {
        let tracked r0;
        let ghost fresh = producer;
    }
    let res0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(a)
    };
    proof! {
        assert(res0.is_ok() && producer.full_observation().is_none());
        assert(r0.unwrap().registry() == queue.spsc_registry());
        assert(r0.unwrap().ticket() == 0 && r0.unwrap().item() == a);
        assert(producer.spsc_ticket() == 1);
        producer.same_handle_preserves_producer(&fresh, &queue);
        producer.bounded_writer_storage(&fresh, p_view@);
        assert(producer.same_bounded_storage(&fresh));
    }

    let mut vec: Vec<u64> = Vec::new();
    vec.push(a);
    vec.push(b);
    vec.push(c);
    vec.push(d);
    proof_decl! {
        let ghost before_fill_ticket = producer.spsc_ticket();
        let ghost first = producer;
        let ghost before_fill = p_view@;
        let ghost original = vec@;
        let ghost input = vec;
        let tracked fill_receipts;
    }
    let taken = {
        proof_with! { Tracked(&mut p_view) => Tracked(fill_receipts) }
        producer.fill(&mut vec)
    };
    proof! {
        producer.same_handle_preserves_producer(&first, &queue);
        producer.bounded_writer_storage(&first, p_view@);
        assert(producer.same_bounded_storage(&first));
        queue.bounded_spsc_window(&producer, &consumer, p_view@, _c_view@, create_open_invariant_credit());
        assert(taken == 2);
        assert(producer.full_observation() == Some((6int, 0int)));
        assert(producer.observed_full(before_fill, p_view@));
        assert(vec@ == original.skip(taken as int));
        assert(Producer::<u64, Single, TaggedSlot<u64>>::preserves_capacity(input, vec));
        assert(producer.spsc_ticket() == before_fill_ticket + taken as int);
        assert forall |i: int| 0 <= i < taken as int implies {
            &&& #[trigger] fill_receipts.contains_key(i)
            &&& fill_receipts[i].registry() == queue.spsc_registry()
            &&& fill_receipts[i].ticket() == before_fill_ticket + i
            &&& fill_receipts[i].item() == original[i]
        } by {};
    }

    proof_decl! {
        let ghost filled = producer;
        let ghost before = p_view@;
        let tracked refused;
    }
    let result = {
        proof_with! { Tracked(&mut p_view) => Tracked(refused) }
        producer.offer(d)
    };
    proof! {
        producer.same_handle_preserves_producer(&filled, &queue);
        producer.bounded_writer_storage(&filled, p_view@);
        assert(producer.same_bounded_storage(&filled));
        queue.bounded_spsc_window(&producer, &consumer, p_view@, _c_view@, create_open_invariant_credit());
        assert(result == Err(d) && refused.is_none());
        assert(producer.full_observation() == Some((6int, 0int)));
        assert(producer.observed_full(before, p_view@));
        assert(producer.spsc_ticket() == 3 && producer.requested_bounded_capacity() == Some(3u64));
    }
    let mut empty = Vec::<u64>::new();
    let zero = {
        proof_with! { Tracked(&mut p_view) => _ }
        producer.fill(&mut empty)
    };
    proof! {
        assert(zero == 0 && producer.full_observation().is_none());
        assert(producer.spsc_ticket() == 3);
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
        proof_with! { Ghost(false) => (Tracked(gp_view), Tracked(_gc_view), Tracked(_gbirth), _) }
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
        proof_with! { Ghost(false) => (Tracked(bp_view), Tracked(_bc_view), Tracked(_bstart), _) }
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
    // 1. Growing TaggedSlot: offer -> peek -> release_claim -> try_consumer -> poll == Some(55).
    proof_decl! {
        let tracked mut gp_view;
        let tracked mut gc_view;
        let tracked _gbirth;
    }
    let (mut gqueue, mut gprod, mut gcons) = {
        proof_with! { Ghost(false) => (Tracked(gp_view), Tracked(gc_view), Tracked(_gbirth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! { let ghost ginit_cons = gcons; let tracked gr0; }
    let gok0 = {
        proof_with! { Tracked(&mut gp_view) => Tracked(gr0) }
        gprod.offer(55)
    };
    proof_decl! {
        assert(gok0.is_ok());
        let tracked ge0 = gr0.tracked_unwrap();
        let ghost gpre_c = gc_view@;
        let ghost gpre_p = gp_view@;
        let tracked mut gc_view = gc_view.join(gp_view);
        ThreadView::join_contains(gpre_c, gpre_p);
        gcons.spsc_attached_later(gpre_c, gc_view@);
        ThreadView::contains_trans(gc_view@, gpre_p, ge0.published_view());
        let ghost gjoined = gc_view@;
    }
    {
        proof_decl! { let tracked _pk; let tracked gemp; }
        let gpk = {
            proof_with! { Tracked(&mut gc_view), Tracked(None) => (Tracked(_pk), Tracked(gemp), _) }
            gcons.peek()
        };
        proof! {
            if gpk.is_none() {
                gemp.tracked_unwrap().excludes_visible(&ge0, gjoined);
                assert(false);
            }
            assert(gcons.spsc_held_peek() && gcons.spsc_ticket() == 0);
        }
    }
    proof_decl! {
        gcons.same_handle_preserves_consumer(&ginit_cons, &gqueue);
        let ghost grel_view = gc_view@;
        let ghost gorig_cons = gcons;
        let tracked gpass = gqueue.take_consumer_checkout(grel_view);
        gqueue.consumer_checkout_for(&gcons, gpass);
        let tracked mut gexcl = Some(gpass);
        let ghost _rel_s;
        let tracked grel_r;
    }
    {
        proof_with! { Tracked(&mut gc_view), Tracked(&mut gexcl) => (Ghost(_rel_s), Tracked(grel_r)) }
        gcons.release_claim();
    }
    proof_decl! {
        gorig_cons.release_matches_queue(&gqueue, &grel_r);
        gqueue.consumer_flag_ready_later(grel_view, gc_view@);
        let ghost gres_pass = gexcl.unwrap();
        gqueue.consumer_checkout_for(&gorig_cons, gres_pass);
        gqueue.prove_reserved_checkout(gres_pass, gc_view@);
    }
    let re_g = {
        proof_with! { Tracked(&mut gc_view), Tracked(None), Tracked(&mut gexcl) => _ }
        gqueue.try_consumer()
    };
    proof! { assert(re_g.is_some()); }
    let mut c2 = re_g.unwrap();
    proof! {
        let tracked gret = gexcl.tracked_take();
        c2.received_spsc_release(&gqueue, &grel_r, gres_pass, gret, gc_view@);
        c2.attach_spsc_from_queue(&gqueue, gc_view@);
        gqueue.return_consumer_checkout(gret);
    }
    proof_decl! { let tracked gd; let tracked _gd_emp; }
    let gpolled = {
        proof_with! { Tracked(&mut gc_view), Tracked(None) => (Tracked(gd), Tracked(_gd_emp), _, _, _) }
        c2.poll()
    };
    proof! {
        assert(gpolled.is_some());
        gd.tracked_unwrap().agrees_with(&ge0);
        assert(gpolled == Some(55u64));
        assert(c2.droppable(gc_view@));
    }

    // 2. Growing PointerSlot: offer -> peek -> release_claim -> try_consumer -> poll == Some(x).
    proof_decl! {
        let tracked mut pp_view;
        let tracked mut pc_view;
        let tracked _pbirth;
    }
    let (mut pqueue, mut pprod, mut pcons) = {
        proof_with! { Ghost(false) => (Tracked(pp_view), Tracked(pc_view), Tracked(_pbirth), _) }
        PointerSpscQueue::<T>::new_with_handles(2)
    };
    proof_decl! { let ghost pinit_cons = pcons; let tracked pr0; }
    let pok0 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr0) }
        pprod.offer(x)
    };
    proof_decl! {
        assert(pok0.is_ok());
        let tracked pe0 = pr0.tracked_unwrap();
        let ghost ppre_c = pc_view@;
        let ghost ppre_p = pp_view@;
        let tracked mut pc_view = pc_view.join(pp_view);
        ThreadView::join_contains(ppre_c, ppre_p);
        pcons.spsc_attached_later(ppre_c, pc_view@);
        ThreadView::contains_trans(pc_view@, ppre_p, pe0.published_view());
        let ghost pjoined = pc_view@;
    }
    {
        proof_decl! { let tracked _pk; let tracked pemp; }
        let ppk = {
            proof_with! { Tracked(&mut pc_view), Tracked(None) => (Tracked(_pk), Tracked(pemp), _) }
            pcons.peek()
        };
        proof! {
            if ppk.is_none() {
                pemp.tracked_unwrap().excludes_visible(&pe0, pjoined);
                assert(false);
            }
            assert(pcons.spsc_held_peek() && pcons.spsc_ticket() == 0);
        }
    }
    proof_decl! {
        pcons.same_handle_preserves_consumer(&pinit_cons, &pqueue);
        let ghost prel_view = pc_view@;
        let ghost porig_cons = pcons;
        let tracked ppass = pqueue.take_consumer_checkout(prel_view);
        pqueue.consumer_checkout_for(&pcons, ppass);
        let tracked mut pexcl = Some(ppass);
        let ghost _rel_s;
        let tracked prel_r;
    }
    {
        proof_with! { Tracked(&mut pc_view), Tracked(&mut pexcl) => (Ghost(_rel_s), Tracked(prel_r)) }
        pcons.release_claim();
    }
    proof_decl! {
        porig_cons.release_matches_queue(&pqueue, &prel_r);
        pqueue.consumer_flag_ready_later(prel_view, pc_view@);
        let ghost pres_pass = pexcl.unwrap();
        pqueue.consumer_checkout_for(&porig_cons, pres_pass);
        pqueue.prove_reserved_checkout(pres_pass, pc_view@);
    }
    let re_p = {
        proof_with! { Tracked(&mut pc_view), Tracked(None), Tracked(&mut pexcl) => _ }
        pqueue.try_consumer()
    };
    proof! { assert(re_p.is_some()); }
    let mut c2 = re_p.unwrap();
    proof! {
        let tracked pret = pexcl.tracked_take();
        c2.received_spsc_release(&pqueue, &prel_r, pres_pass, pret, pc_view@);
        c2.attach_spsc_from_queue(&pqueue, pc_view@);
        pqueue.return_consumer_checkout(pret);
    }
    proof_decl! { let tracked pd; let tracked _pd_emp; }
    let ppolled = {
        proof_with! { Tracked(&mut pc_view), Tracked(None) => (Tracked(pd), Tracked(_pd_emp), _, _, _) }
        c2.poll()
    };
    proof! {
        assert(ppolled.is_some());
        pd.tracked_unwrap().agrees_with(&pe0);
        assert(ppolled == Some(x));
        assert(c2.droppable(pc_view@));
    }

    // 3. Bounded TaggedSlot: offer -> peek -> release_claim -> try_consumer -> poll == Some(88).
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut bp_view;
        let tracked mut bc_view;
        let tracked _bstart;
    }
    let (mut bqueue, mut bprod, mut bcons) = {
        proof_with! { Ghost(false) => (Tracked(bp_view), Tracked(bc_view), Tracked(_bstart), _) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof_decl! { let ghost binit_cons = bcons; let tracked br0; }
    let bok0 = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br0) }
        bprod.offer(88)
    };
    proof_decl! {
        let ghost bpre_c = bc_view@;
        let ghost bpre_p = bp_view@;
        let tracked mut bc_view = bc_view.join(bp_view);
        ThreadView::join_contains(bpre_c, bpre_p);
        bcons.spsc_attached_later(bpre_c, bc_view@);
    }
    if bok0.is_ok() {
        proof_decl! {
            let tracked be0 = br0.tracked_unwrap();
            ThreadView::contains_trans(bc_view@, bpre_p, be0.published_view());
            let ghost bjoined = bc_view@;
        }
        {
            proof_decl! { let tracked _pk; let tracked bemp; }
            let bpk = {
                proof_with! { Tracked(&mut bc_view), Tracked(None) => (Tracked(_pk), Tracked(bemp), _) }
                bcons.peek()
            };
            proof! {
                if bpk.is_none() {
                    bemp.tracked_unwrap().excludes_visible(&be0, bjoined);
                    assert(false);
                }
                assert(bcons.spsc_held_peek() && bcons.spsc_ticket() == 0);
            }
        }
        proof_decl! {
            bcons.same_handle_preserves_consumer(&binit_cons, &bqueue);
            let ghost brel_view = bc_view@;
            let ghost borig_cons = bcons;
            let tracked bpass = bqueue.take_consumer_checkout(brel_view);
            bqueue.consumer_checkout_for(&bcons, bpass);
            let tracked mut bexcl = Some(bpass);
            let ghost _rel_s;
            let tracked brel_r;
        }
        {
            proof_with! { Tracked(&mut bc_view), Tracked(&mut bexcl) => (Ghost(_rel_s), Tracked(brel_r)) }
            bcons.release_claim();
        }
        proof_decl! {
            borig_cons.release_matches_queue(&bqueue, &brel_r);
            bqueue.consumer_flag_ready_later(brel_view, bc_view@);
            let ghost bres_pass = bexcl.unwrap();
            bqueue.consumer_checkout_for(&borig_cons, bres_pass);
            bqueue.prove_reserved_checkout(bres_pass, bc_view@);
        }
        let re_b = {
            proof_with! { Tracked(&mut bc_view), Tracked(None), Tracked(&mut bexcl) => _ }
            bqueue.try_consumer()
        };
        proof! { assert(re_b.is_some()); }
        let mut c2 = re_b.unwrap();
        proof! {
            let tracked bret = bexcl.tracked_take();
            c2.received_spsc_release(&bqueue, &brel_r, bres_pass, bret, bc_view@);
            c2.attach_spsc_from_queue(&bqueue, bc_view@);
            bqueue.return_consumer_checkout(bret);
        }
        proof_decl! { let tracked bd; let tracked _bd_emp; }
        let bpolled = {
            proof_with! { Tracked(&mut bc_view), Tracked(None) => (Tracked(bd), Tracked(_bd_emp), _, _, _) }
            c2.poll()
        };
        proof! {
            assert(bpolled.is_some());
            bd.tracked_unwrap().agrees_with(&be0);
            assert(bpolled == Some(88u64));
            assert(c2.droppable(bc_view@));
        }
    }

    // 4. Bounded PointerSlot: offer -> peek -> release_claim -> try_consumer -> poll == Some(y).
    proof_decl! {
        let tracked mut bpp_view;
        let tracked mut bpc_view;
        let tracked _bpstart;
    }
    let (mut bpqueue, mut bpprod, mut bpcons) = {
        proof_with! { Ghost(false) => (Tracked(bpp_view), Tracked(bpc_view), Tracked(_bpstart), _) }
        PointerSpscQueue::<T>::bounded_with_handles(3)
    };
    proof_decl! { let ghost bpinit_cons = bpcons; let tracked bpr0; }
    let bpok0 = {
        proof_with! { Tracked(&mut bpp_view) => Tracked(bpr0) }
        bpprod.offer(y)
    };
    proof_decl! {
        let ghost bppre_c = bpc_view@;
        let ghost bppre_p = bpp_view@;
        let tracked mut bpc_view = bpc_view.join(bpp_view);
        ThreadView::join_contains(bppre_c, bppre_p);
        bpcons.spsc_attached_later(bppre_c, bpc_view@);
    }
    if bpok0.is_ok() {
        proof_decl! {
            let tracked bpe0 = bpr0.tracked_unwrap();
            ThreadView::contains_trans(bpc_view@, bppre_p, bpe0.published_view());
            let ghost bpjoined = bpc_view@;
        }
        {
            proof_decl! { let tracked _pk; let tracked bpemp; }
            let bppk = {
                proof_with! { Tracked(&mut bpc_view), Tracked(None) => (Tracked(_pk), Tracked(bpemp), _) }
                bpcons.peek()
            };
            proof! {
                if bppk.is_none() {
                    bpemp.tracked_unwrap().excludes_visible(&bpe0, bpjoined);
                    assert(false);
                }
                assert(bpcons.spsc_held_peek() && bpcons.spsc_ticket() == 0);
            }
        }
        proof_decl! {
            bpcons.same_handle_preserves_consumer(&bpinit_cons, &bpqueue);
            let ghost bprel_view = bpc_view@;
            let ghost bporig_cons = bpcons;
            let tracked bppass = bpqueue.take_consumer_checkout(bprel_view);
            bpqueue.consumer_checkout_for(&bpcons, bppass);
            let tracked mut bpexcl = Some(bppass);
            let ghost _rel_s;
            let tracked bprel_r;
        }
        {
            proof_with! { Tracked(&mut bpc_view), Tracked(&mut bpexcl) => (Ghost(_rel_s), Tracked(bprel_r)) }
            bpcons.release_claim();
        }
        proof_decl! {
            bporig_cons.release_matches_queue(&bpqueue, &bprel_r);
            bpqueue.consumer_flag_ready_later(bprel_view, bpc_view@);
            let ghost bpres_pass = bpexcl.unwrap();
            bpqueue.consumer_checkout_for(&bporig_cons, bpres_pass);
            bpqueue.prove_reserved_checkout(bpres_pass, bpc_view@);
        }
        let re_bp = {
            proof_with! { Tracked(&mut bpc_view), Tracked(None), Tracked(&mut bpexcl) => _ }
            bpqueue.try_consumer()
        };
        proof! { assert(re_bp.is_some()); }
        let mut c2 = re_bp.unwrap();
        proof! {
            let tracked bpret = bpexcl.tracked_take();
            c2.received_spsc_release(&bpqueue, &bprel_r, bpres_pass, bpret, bpc_view@);
            c2.attach_spsc_from_queue(&bpqueue, bpc_view@);
            bpqueue.return_consumer_checkout(bpret);
        }
        proof_decl! { let tracked bpd; let tracked _bpd_emp; }
        let bppolled = {
            proof_with! { Tracked(&mut bpc_view), Tracked(None) => (Tracked(bpd), Tracked(_bpd_emp), _, _, _) }
            c2.poll()
        };
        proof! {
            assert(bppolled.is_some());
            bpd.tracked_unwrap().agrees_with(&bpe0);
            assert(bppolled == Some(y));
            assert(c2.droppable(bpc_view@));
        }
    }
}

/// Replacing the writer drops its local receipt map. The source slot still
/// identifies the second of two equal occurrences after successive refusals.
/// A direct successor's first offer follows them both.
#[verus_verify(spinoff_prover)]
fn an_equal_valued_front_survives_writer_replacement_and_repeated_refusal(value: u64, later: u64) {
    proof_decl! {
        single_requires_exclusive_ownership();
        let tracked mut writer_view;
        let tracked reader_view;
    }
    let (queue, mut writer, mut source) = {
        proof_with! { Ghost(false) => (Tracked(writer_view), Tracked(reader_view), _, _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    let mut values = Vec::new();
    values.push(value);
    values.push(value);
    proof_decl! { let tracked offers; }
    let offered = {
        proof_with! { Tracked(&mut writer_view) => Tracked(offers) }
        writer.fill(&mut values)
    };
    proof_decl! {
        assert(offered == 2);
        let ghost published = writer_view@;
        let tracked release;
    }
    {
        proof_with! { Tracked(&mut writer_view) => (_, Tracked(release)) }
        writer.release_claim();
    }
    proof_decl! { let ghost released = writer_view@; }
    let replacement = {
        proof_with! { Tracked(&mut writer_view), Tracked(None) }
        queue.try_producer()
    };
    proof_decl! { let ghost direct; let tracked appended; let ghost acquired = writer_view@; }
    if replacement.is_some() {
        let mut next = replacement.unwrap();
        proof_decl! {
            assert(release.writer_end() == Some(2int));
            next.writer_handoff(&release);
            direct = next.acquired_writer_from(&release);
            assert(direct ==> next.spsc_ticket() == 2);
            let tracked publication;
            next.attach_spsc_from_queue(&queue, writer_view@);
            assert(next.spsc_registry() == source.spsc_registry());
            assert(next.enqueued_ticket(1).is_none());
            offers.tracked_borrow(1).before_writer(&next, create_open_invariant_credit(), writer_view@);
            assert(next.spsc_ticket() >= 2);
        }
        let accepted = {
            proof_with! { Tracked(&mut writer_view) => Tracked(publication) }
            next.offer(later)
        };
        proof! {
            assert(accepted == Ok(()));
            assert(publication.unwrap().ticket() >= 2);
            assert(direct ==> publication.unwrap().ticket() == 2);
            appended = publication;
        }
    } else {
        proof! {
            direct = false;
            appended = None;
            ThreadView::contains_refl(acquired);
        }
    }
    let mut sink = crate::spsc_consumer_client::RefusingSink::<u64> {
        max_accept: 1,
        accepted: Vec::new(),
        refusals: 0,
    };
    proof_decl! {
        if let Some(ticket) = &appended {
            assert(writer_view@.contains(ticket.published_view()));
        }
        let ghost sent = writer_view@;
        ThreadView::contains_trans(sent, acquired, released);
        ThreadView::join_contains(reader_view@, writer_view@);
        let tracked mut view = reader_view.join(writer_view);
        source.spsc_attached_later(reader_view@, view@);
        ThreadView::contains_trans(view@, writer_view@, released);
        ThreadView::contains_trans(view@, released, published);
        ThreadView::contains_trans(view@, published, offers[0].published_view());
        ThreadView::contains_trans(view@, published, offers[1].published_view());
        let ghost entry = view@;
        let ghost initial = sink;
        let tracked claims;
        let ghost trace;
        let tracked empty;
        let tracked retained;
    }
    let first = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None)
        => (Tracked(claims), Ghost(trace), Tracked(empty), _, _, _, _, Tracked(retained)) }
        source.drain_to(&mut sink, u64::MAX)
    };
    proof_decl! {
        let ghost items = Seq::new(first as nat, |i: int| claims[i].item());
        crate::spsc_consumer_client::refusing_sink_transfer_summary(initial, sink, items, trace);
        if first == 0 {
            assert(trace.refused.is_none());
            empty.tracked_borrow().excludes_visible(offers.tracked_borrow(0), entry);
            assert(false);
        }
        assert(first == 1);
        if trace.refused.is_none() {
            empty.tracked_borrow().excludes_visible(offers.tracked_borrow(1), entry);
            assert(false);
        }
        claims.tracked_borrow(0).agrees_with(offers.tracked_borrow(0));
        assert(claims[0].ticket() == 0);
        assert(source.spsc_front_ready());
        let tracked front = retained.tracked_unwrap();
        front.agrees_with(offers.tracked_borrow(1));
        assert(front.ticket() == 1 && front.item() == value);
        assert(trace.refused.unwrap().1.contains(front.published_view()));
        let ghost full = sink;
        let ghost first_return = view@;
        let tracked next_claims;
        let ghost next_trace;
        let ghost inspected;
        let tracked again;
    }
    let second = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None)
        => (Tracked(next_claims), Ghost(next_trace), Ghost(inspected), _, _, _, _, _, Tracked(again)) }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    };
    proof_decl! {
        let ghost items = Seq::new(second as nat, |i: int| next_claims[i].item());
        crate::spsc_consumer_client::refusing_sink_transfer_summary(full, sink, items, next_trace);
        assert(second == 0 && sink.refusals == 2);
        assert(source.spsc_front_ready() && source.spsc_ticket() == 1);
        assert(inspected.inspected.len() == 1);
        let tracked deq;
        let ghost retry = view@;
    }
    let popped = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(deq), _, _, _, _) }
        source.poll()
    };
    proof! {
        let tracked claim = deq.tracked_unwrap();
        assert(claim.ticket() == 1 && source.spsc_ticket() == 2);
        front.agrees_with_dequeue(&claim);
        again.tracked_borrow().agrees_with_dequeue(&claim);
        assert(popped == Some(value));
        assert(inspected.inspected[0].1 == value);
        assert(next_trace.refused.unwrap().0 == value);
        assert(next_trace.refused.unwrap().1.contains(front.published_view()));
    }
    proof_decl! {
        let ghost before = view@;
        ThreadView::contains_trans(before, retry, first_return);
        ThreadView::contains_trans(before, first_return, entry);
        ThreadView::contains_trans(before, entry, sent);
        let tracked third;
        let tracked stopped;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(third), Tracked(stopped), _, _, _) }
        source.poll()
    };
    proof! {
        if direct {
            let tracked ticket = appended.tracked_unwrap();
            ThreadView::contains_trans(before, sent, ticket.published_view());
            if item.is_none() {
                stopped.tracked_unwrap().excludes_visible(&ticket, before);
                assert(false);
            }
            let tracked last = third.tracked_unwrap();
            last.agrees_with(&ticket);
            assert(item == Some(later));
            assert(last.ticket() == 2 && source.spsc_ticket() == 3);
        }
    }
}
