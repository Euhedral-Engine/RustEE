// verus: proven
//! External-module constructor-rooted client exercising the public single-consumer contracts.
//!
//! Imported at crate root outside `crate::queues` so every specification, receipt, sink, and
//! handle lemma verified here relies solely on `crate::queues::*` public exports.

use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{
    CompactPointer, PlainQueue, PointerSpscQueue, QueuedBatch, Single, SpscQueue,
    plain_queue_transfer_appends, producer_transfer_advances, vec_deque_transfer_appends,
    vec_transfer_appends,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::collections::VecDeque;
use vstd::prelude::*;

#[verus_verify]
fn growing_spsc_tagged_poll_peek_drain_clear_and_batch() {
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (queue, mut producer, mut consumer) = {
        proof_with! { => (Tracked(p_view), Tracked(c_view), Tracked(_birth)) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        Single::requires_exclusive_ownership();
        let ghost orig_producer = producer;
        let ghost orig_consumer = consumer;
    }

    // Offer 4 items (crossing chunk_size == 2 with a duplicate value).
    proof_decl! { let tracked r0; }
    let ok0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(10)
    };
    proof_decl! { let ghost p1 = producer; let tracked r1; }
    let ok1 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(20)
    };
    proof_decl! {
        producer.same_handle_trans(&p1, &orig_producer);
        let ghost p2 = producer;
        let tracked r2;
    }
    let ok2 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(20)
    };
    proof_decl! {
        producer.same_handle_trans(&p2, &orig_producer);
        let ghost p3 = producer;
        let tracked r3;
    }
    let ok3 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r3) }
        producer.offer(30)
    };
    proof_decl! {
        assert(ok0 == Ok(()) && ok1 == Ok(()) && ok2 == Ok(()) && ok3 == Ok(()));
        let tracked e0 = r0.tracked_unwrap();
        let tracked e1 = r1.tracked_unwrap();
        let tracked e2 = r2.tracked_unwrap();
        let tracked e3 = r3.tracked_unwrap();
        producer.same_handle_trans(&p3, &orig_producer);
        producer.same_handle_preserves_producer(&orig_producer, &queue);
        assert(queue.producer_here(&producer));
        let ghost before_q_size = p_view@;
    }

    // Exercise size_long and is_empty on Queue, Producer, and Consumer.
    let q_sz = {
        proof_with! { Tracked(&mut p_view) }
        queue.size_long()
    };
    proof_decl! { let ghost mid_q_size = p_view@; }
    let _q_empty = {
        proof_with! { Tracked(&mut p_view) }
        queue.is_empty()
    };
    proof! {
        ThreadView::contains_trans(p_view@, mid_q_size, before_q_size);
        producer.spsc_attached_later(before_q_size, p_view@);
    }
    let p_sz = {
        proof_with! { Tracked(&mut p_view) }
        producer.size_long()
    };
    let _p_empty = {
        proof_with! { Tracked(&mut p_view) }
        producer.is_empty()
    };
    let c_sz = {
        proof_with! { Tracked(&mut c_view) }
        consumer.size_long()
    };
    let _c_empty = {
        proof_with! { Tracked(&mut c_view) }
        consumer.is_empty()
    };
    proof! {
        assert(q_sz < (1u64 << 63) && p_sz < (1u64 << 63) && c_sz < (1u64 << 63));
    }

    // Peek twice (idempotent) then poll: tie both peek and poll to SpscEnqueue e0.
    {
        proof_decl! { let tracked pk0; }
        let peeked = {
            proof_with! { Tracked(&mut c_view) => Tracked(pk0) }
            consumer.peek()
        };
        if let Some(val_ref) = peeked {
            let observed = *val_ref;
            proof! {
                let tracked pk = pk0.tracked_unwrap();
                pk.agrees_with(&e0);
                assert(observed == 10u64);
            }
        }
    }
    proof_decl! { let ghost c1 = consumer; }
    {
        proof_decl! { let tracked pk1; }
        let peeked2 = {
            proof_with! { Tracked(&mut c_view) => Tracked(pk1) }
            consumer.peek()
        };
        if let Some(val_ref) = peeked2 {
            let observed = *val_ref;
            proof! {
                let tracked pk = pk1.tracked_unwrap();
                pk.agrees_with(&e0);
                assert(observed == 10u64);
                assert(consumer.spsc_held_peek());
            }
        }
    }
    proof_decl! {
        consumer.same_handle_trans(&c1, &orig_consumer);
        let ghost c2 = consumer;
    }
    {
        proof_decl! { let tracked d0; }
        let popped = {
            proof_with! { Tracked(&mut c_view) => Tracked(d0) }
            consumer.poll()
        };
        if let Some(val) = popped {
            proof! {
                let tracked deq = d0.tracked_unwrap();
                deq.agrees_with(&e0);
                assert(val == 10u64);
                assert(consumer.spsc_ticket() == 1);
                assert(!consumer.spsc_held_peek());
            }
        }
    }
    proof_decl! {
        consumer.same_handle_trans(&c2, &orig_consumer);
        let ghost c3 = consumer;
    }

    // QueuedBatch::of + QueuedBatch::next.
    let mut batch = {
        proof_with! { Tracked(&mut c_view) }
        QueuedBatch::of(&consumer)
    };
    proof_decl! {
        let tracked b_deq;
        let ghost before_batch_ticket = consumer.spsc_ticket();
    }
    let b_item = {
        proof_with! { Tracked(&mut c_view) => Tracked(b_deq) }
        batch.next(&mut consumer)
    };
    proof! {
        consumer.same_handle_trans(&c3, &orig_consumer);
        if let Some(v) = b_item {
            let tracked deq = b_deq.tracked_unwrap();
            if before_batch_ticket == 0 {
                deq.agrees_with(&e0);
                assert(v == 10u64);
            } else if before_batch_ticket == 1 {
                deq.agrees_with(&e1);
                assert(v == 20u64);
            }
        }
    }

    // drain_while with non-trivial stop predicate, drain, drain_all, and clear.
    proof_decl! { let ghost c4 = consumer; let tracked dw_receipts; }
    let dw_count = {
        proof_with! { Tracked(&mut c_view) => Tracked(dw_receipts) }
        consumer.drain_while(|_| {}, |x| *x == 30, 4)
    };
    proof_decl! {
        consumer.same_handle_trans(&c4, &orig_consumer);
        let ghost c5 = consumer;
        let tracked d_receipts;
    }
    let d_count = {
        proof_with! { Tracked(&mut c_view) => Tracked(d_receipts) }
        consumer.drain(|_| {}, 2)
    };
    proof_decl! {
        consumer.same_handle_trans(&c5, &orig_consumer);
        let ghost c6 = consumer;
        let tracked da_receipts;
    }
    let _da_count = {
        proof_with! { Tracked(&mut c_view) => Tracked(da_receipts) }
        consumer.drain_all(|_| {})
    };
    proof_decl! {
        consumer.same_handle_trans(&c6, &orig_consumer);
        let ghost c7 = consumer;
        let ghost _cl_count;
        let tracked _cl_receipts;
    }
    {
        proof_with! { Tracked(&mut c_view) => (Ghost(_cl_count), Tracked(_cl_receipts)) }
        consumer.clear();
    }
    proof! {
        assert(dw_count <= 4 && d_count <= 2);
        consumer.same_handle_trans(&c7, &orig_consumer);
        consumer.same_handle_preserves_consumer(&orig_consumer, &queue);
        assert(queue.consumer_here(&consumer));
        assert(consumer.droppable(c_view@));
        ThreadView::contains_refl(c_view@);
        consumer.droppable_later(c_view@, c_view@);
        assert(e2.ticket() == 2 && e3.ticket() == 3);
    }
}

#[verus_verify]
fn bounded_and_pooled_spsc_tagged_and_pointer_consumer<T: CompactPointer>(a: T, b: T, c: T) {
    // 1. Bounded TaggedSlot via bounded_with_handles: peek -> poll agrees with offer.
    proof! {
        Single::requires_exclusive_ownership();
        assert(3 < MAX_SIZE) by (compute);
    }
    proof_decl! {
        let tracked mut bp_view;
        let tracked mut bc_view;
        let tracked _bstart;
    }
    let (bqueue, mut bprod, mut bcons) = {
        proof_with! { => (Tracked(bp_view), Tracked(bc_view), Tracked(_bstart)) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof_decl! { let ghost orig_bcons = bcons; let tracked br0; }
    let bres0 = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br0) }
        bprod.offer(77)
    };
    if bres0.is_ok() {
        proof_decl! { let tracked be0 = br0.tracked_unwrap(); }
        {
            proof_decl! { let tracked bpk; }
            let peeked = {
                proof_with! { Tracked(&mut bc_view) => Tracked(bpk) }
                bcons.peek()
            };
            if let Some(r) = peeked {
                let v = *r;
                proof! {
                    let tracked pk = bpk.tracked_unwrap();
                    pk.agrees_with(&be0);
                    assert(v == 77u64);
                }
            }
        }
        proof_decl! { let ghost bcons1 = bcons; let tracked bdeq; }
        let polled = {
            proof_with! { Tracked(&mut bc_view) => Tracked(bdeq) }
            bcons.poll()
        };
        proof! { bcons.same_handle_trans(&bcons1, &orig_bcons); }
        if let Some(v) = polled {
            proof! {
                let tracked d = bdeq.tracked_unwrap();
                d.agrees_with(&be0);
                assert(v == 77u64);
            }
        }
    } else {
        proof! { bcons.same_handle_refl(); }
    }
    proof! {
        bcons.same_handle_preserves_consumer(&orig_bcons, &bqueue);
        assert(bcons.droppable(bc_view@) && bqueue.consumer_here(&bcons));
    }

    // 2. Growing PointerSpscQueue via with_pool_and_handles (chunk_size 2, crossing LINK).
    proof! { PointerSpscQueue::<T>::small_pool_limit_supported(2); }
    proof_decl! {
        let tracked mut pp_view;
        let tracked mut pc_view;
        let tracked _pbirth;
    }
    let (pqueue, mut pprod, mut pcons) = {
        proof_with! { => (Tracked(pp_view), Tracked(pc_view), Tracked(_pbirth)) }
        PointerSpscQueue::<T>::with_pool_and_handles(2, 2)
    };
    proof_decl! { let ghost orig_pcons = pcons; let tracked pr0; }
    let pok0 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr0) }
        pprod.offer(a)
    };
    proof_decl! { let tracked pr1; }
    let pok1 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr1) }
        pprod.offer(b)
    };
    proof_decl! { let tracked pr2; }
    let pok2 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr2) }
        pprod.offer(c)
    };
    proof_decl! {
        assert(pok0.is_ok() && pok1.is_ok() && pok2.is_ok());
        let tracked pe0 = pr0.tracked_unwrap();
        let tracked pe1 = pr1.tracked_unwrap();
        let tracked pe2 = pr2.tracked_unwrap();
    }
    {
        proof_decl! { let tracked ppk; }
        let peeked = {
            proof_with! { Tracked(&mut pc_view) => Tracked(ppk) }
            pcons.peek()
        };
        if let Some(r) = peeked {
            proof! {
                let tracked pk = ppk.tracked_unwrap();
                pk.agrees_with(&pe0);
                assert(*r == a);
            }
        }
    }
    proof_decl! { let ghost pcons1 = pcons; let tracked pdeq0; }
    let got0 = {
        proof_with! { Tracked(&mut pc_view) => Tracked(pdeq0) }
        pcons.poll()
    };
    proof! { pcons.same_handle_trans(&pcons1, &orig_pcons); }
    if got0.is_some() {
        let v0 = got0.unwrap();
        proof! {
            let tracked d = pdeq0.tracked_unwrap();
            d.agrees_with(&pe0);
            assert(v0 == a);
        }
    }
    let mut dst_vec: Vec<T> = Vec::new();
    proof_decl! {
        let ghost pcons2 = pcons;
        let ghost before_vec = dst_vec;
        let tracked pt_receipts;
    }
    let moved = {
        proof_with! { Tracked(&mut pc_view) => Tracked(pt_receipts) }
        pcons.drain_to(&mut dst_vec, 2)
    };
    proof! {
        pcons.same_handle_trans(&pcons2, &orig_pcons);
        pcons.same_handle_preserves_consumer(&orig_pcons, &pqueue);
        let ghost moved_items = Seq::new(moved as nat, |i: int| pt_receipts[i].item());
        vec_transfer_appends(before_vec, dst_vec, moved_items);
        assert(dst_vec@.len() == moved as int);
        assert(pqueue.consumer_here(&pcons) && pcons.droppable(pc_view@));
        assert(pe1.ticket() == 1 && pe2.ticket() == 2);
    }

    // 3. Checkout via Queue::new + try_consumer + attach_spsc_from_queue.
    proof_decl! { let tracked _gbirth; }
    let gqueue = {
        proof_with! { => Tracked(_gbirth) }
        SpscQueue::<u64>::new(2)
    };
    proof_decl! { let tracked mut v = ViewSeen::new(); }
    let checked = {
        proof_with! { Tracked(&mut v), Tracked(None), Tracked(&mut None) => _ }
        gqueue.try_consumer()
    };
    if checked.is_some() {
        let mut c_handle = checked.unwrap();
        proof! { c_handle.attach_spsc_from_queue(&gqueue, v@); }
        proof_decl! { let tracked _r; }
        let _ = {
            proof_with! { Tracked(&mut v) => Tracked(_r) }
            c_handle.poll()
        };
        proof! { assert(c_handle.droppable(v@)); }
    }
}

#[verus_verify]
fn drain_to_all_verified_sinks_and_refusal_rollback() {
    proof! { Single::requires_exclusive_ownership(); }
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { => (Tracked(p_view), Tracked(c_view), Tracked(_birth)) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! { let tracked r0; }
    let _ = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(100)
    };
    proof_decl! { let tracked r1; }
    let _ = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(200)
    };
    proof_decl! { let tracked r2; }
    let _ = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(300)
    };
    proof_decl! { let tracked r3; }
    let _ = {
        proof_with! { Tracked(&mut p_view) => Tracked(r3) }
        producer.offer(400)
    };
    proof_decl! { let tracked r4; }
    let _ = {
        proof_with! { Tracked(&mut p_view) => Tracked(r4) }
        producer.offer(500)
    };
    proof_decl! {
        let tracked e0 = r0.tracked_unwrap();
        let tracked e1 = r1.tracked_unwrap();
        let tracked e2 = r2.tracked_unwrap();
        let tracked e3 = r3.tracked_unwrap();
        let tracked e4 = r4.tracked_unwrap();
    }

    // 1. Transfer into Vec<u64>.
    let mut vec_sink: Vec<u64> = Vec::new();
    proof_decl! { let ghost init_vec = vec_sink; let tracked rec_vec; }
    let n_vec = {
        proof_with! { Tracked(&mut c_view) => Tracked(rec_vec) }
        consumer.drain_to(&mut vec_sink, 1)
    };
    proof! {
        let ghost items = Seq::new(n_vec as nat, |i: int| rec_vec[i].item());
        vec_transfer_appends(init_vec, vec_sink, items);
        if n_vec == 1 {
            let tracked d = rec_vec.tracked_borrow(0);
            d.agrees_with(&e0);
            assert(vec_sink@ == seq![100u64]);
        }
    }

    // 2. Transfer into VecDeque<u64>.
    let mut deque_sink: VecDeque<u64> = VecDeque::new();
    proof_decl! { let ghost init_deque = deque_sink; let tracked rec_deque; }
    let n_deque = {
        proof_with! { Tracked(&mut c_view) => Tracked(rec_deque) }
        consumer.drain_to_inspect(&mut deque_sink, |_x| {}, 1)
    };
    proof! {
        let ghost items = Seq::new(n_deque as nat, |i: int| rec_deque[i].item());
        vec_deque_transfer_appends(init_deque, deque_sink, items);
        assert(deque_sink@.len() == n_deque as int);
    }

    // 3. Transfer into PlainQueue<u64>.
    let mut plain_sink: PlainQueue<u64> = PlainQueue::new(4);
    proof_decl! { let ghost init_plain = plain_sink; let tracked rec_plain; }
    let n_plain = {
        proof_with! { Tracked(&mut c_view) => Tracked(rec_plain) }
        consumer.drain_to(&mut plain_sink, 1)
    };
    proof! {
        let ghost items = Seq::new(n_plain as nat, |i: int| rec_plain[i].item());
        plain_queue_transfer_appends(init_plain, plain_sink, items);
        assert(plain_sink.contents().len() == n_plain as int);
    }

    // 4. Transfer into another SpscQueue's Producer<u64, Single>.
    proof_decl! {
        let tracked mut dst_p_view;
        let tracked _dst_c_view;
        let tracked _dst_birth;
    }
    let (_dst_q, mut dst_prod, _dst_cons) = {
        proof_with! { => (Tracked(dst_p_view), Tracked(_dst_c_view), Tracked(_dst_birth)) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked mut joined_view = c_view.join(dst_p_view);
        ThreadView::join_contains(c_view@, dst_p_view@);
        consumer.spsc_attached_later(c_view@, joined_view@);
        dst_prod.spsc_attached_later(dst_p_view@, joined_view@);
        let ghost init_dst_prod = dst_prod;
        let tracked rec_prod;
    }
    let n_prod = {
        proof_with! { Tracked(&mut joined_view) => Tracked(rec_prod) }
        consumer.drain_to(&mut dst_prod, 1)
    };
    proof! {
        let ghost items = Seq::new(n_prod as nat, |i: int| rec_prod[i].item());
        producer_transfer_advances(init_dst_prod, dst_prod, items);
        assert(dst_prod.spsc_ticket() == n_prod as int);
        ThreadView::contains_refl(joined_view@);
        dst_prod.spsc_attached_later(joined_view@, joined_view@);
        assert(dst_prod.droppable(joined_view@));
    }

    // 5. Bounded capacity-1 Producer sink (fallible sink: refuses when full, preserving unconsumed head ticket).
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut bounded_p_view;
        let tracked _bounded_c_view;
        let tracked _bounded_birth;
    }
    let (_bounded_q, mut bounded_prod, _bounded_cons) = {
        proof_with! { => (Tracked(bounded_p_view), Tracked(_bounded_c_view), Tracked(_bounded_birth)) }
        SpscQueue::<u64>::bounded_with_handles(1)
    };
    proof_decl! {
        let tracked _fill_r;
    }
    let _ = {
        proof_with! { Tracked(&mut bounded_p_view) => Tracked(_fill_r) }
        bounded_prod.offer(999)
    };
    proof_decl! {
        let tracked mut b_view = joined_view.join(bounded_p_view);
        ThreadView::join_contains(joined_view@, bounded_p_view@);
        consumer.spsc_attached_later(joined_view@, b_view@);
        bounded_prod.spsc_attached_later(bounded_p_view@, b_view@);
        let ghost init_bounded = bounded_prod;
        let ghost ticket_before_refusal = consumer.spsc_ticket();
        let tracked rec_ref;
    }
    let n_ref = {
        proof_with! { Tracked(&mut b_view) => Tracked(rec_ref) }
        consumer.drain_to(&mut bounded_prod, 4)
    };
    proof! {
        let ghost items = Seq::new(n_ref as nat, |i: int| rec_ref[i].item());
        producer_transfer_advances(init_bounded, bounded_prod, items);
        assert(bounded_prod.spsc_ticket() == init_bounded.spsc_ticket() + n_ref as int);
        assert(consumer.spsc_ticket() == ticket_before_refusal + n_ref as int);
        ThreadView::contains_refl(b_view@);
        bounded_prod.spsc_attached_later(b_view@, b_view@);
        assert(bounded_prod.droppable(b_view@));
    }

    // Subsequent poll reads the exact unconsumed ticket left at the head after bounded transfer/refusal!
    proof_decl! {
        let ghost expected_next_ticket = ticket_before_refusal + n_ref as int;
        let tracked after_ref_deq;
    }
    let popped = {
        proof_with! { Tracked(&mut b_view) => Tracked(after_ref_deq) }
        consumer.poll()
    };
    if let Some(v) = popped {
        proof! {
            let tracked d = after_ref_deq.tracked_unwrap();
            assert(d.ticket() == expected_next_ticket);
            if expected_next_ticket == 0 { d.agrees_with(&e0); assert(v == 100u64); }
            else if expected_next_ticket == 1 { d.agrees_with(&e1); assert(v == 200u64); }
            else if expected_next_ticket == 2 { d.agrees_with(&e2); assert(v == 300u64); }
            else if expected_next_ticket == 3 { d.agrees_with(&e3); assert(v == 400u64); }
            else if expected_next_ticket == 4 { d.agrees_with(&e4); assert(v == 500u64); }
        }
    }
}
