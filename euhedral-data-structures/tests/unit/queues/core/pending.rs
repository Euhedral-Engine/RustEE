// verus: proven
//! Hold the first producer's live reservation while another producer publishes.

use super::assembly::mp_reserve::Reservation;
use crate::queues::queue_utils::{INCREMENT, RESIZING, rounded_power_of_two};
use crate::queues::sp_access::verus::multi_producer::live::{LiveWitness, pending_position};
use crate::queues::{MpPublications, MpmcQueue, Multi};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify(spinoff_prover)]
fn an_unpublished_first_ticket_stops_reads_until_its_owner_publishes() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        let tracked start;
        let tracked idle;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(idle)) }
        MpmcQueue::<u64>::new(2)
    };
    let first = queue.producer();
    let peer = queue.producer();
    let consumer = queue.consumer();
    let core = first.mp_core();
    proof_decl! {
        queue.consumer_reservation(&consumer, idle.unwrap());
        let tracked (session, mut budget, obs, head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &first);
        session.bind_producer(&queue, &peer);
        session.bind_consumer(&queue, &consumer);
        session.expose_consumer_publications(&consumer);
        let tracked mut first_budget = budget.split_for(&session, 2);
        session.open_producer_call(&first, &obs, &first_budget, view@);
        let tracked shared = session.shared.borrow();
        let tracked ring = match &session.ring {
            Some(r) => Some(r.borrow()),
            None => None,
        };
        let tracked mut witness: LiveWitness<u64, crate::queues::TaggedSlot<u64>> = None;
        let tracked mut writer = view;
        let ghost entered = writer@;
        let tracked reservation;
        let tracked bound;
        let tracked tail_read;
    }
    // SAFETY: The multi-producer queue uses a shared reservation protocol.
    let claim = unsafe {
        proof_with! {
            Tracked(shared), Tracked(ring), Tracked(&obs.inner), Tracked(None), Tracked(None),
            Tracked(&mut first_budget.inner), Tracked(&mut witness), Tracked(&mut writer)
                => (Tracked(reservation), Tracked(bound), Tracked(tail_read), _)
        }
        core.mp_reserve::<true>(INCREMENT)
    };
    let (chunk, ticket) = match claim {
        Reservation::Reserved { chunk, tail, .. } => (chunk, tail),
        Reservation::Full => {
            proof! { assert(false); }
            return;
        }
    };
    proof_decl! {
        let tracked batch = reservation.tracked_unwrap();
        let ghost p = batch.0.interval().2 / 2;
        assert(batch.4.contains_key(p));
        pending_position(shared, create_open_invariant_credit(), batch.4.tracked_borrow(p), None);
        session.reservation_budget_bound(
            create_open_invariant_credit(), &head, &budget, tail_read.tracked_borrow(), entered,
        );
        assert(p == 0);
        let ghost reserved_at = writer@;
        let tracked second;
    }
    let accepted = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(second) }
        peer.offer(22u64)
    };
    proof_decl! {
        assert(accepted == Ok(()));
        assert(session.published_offer(&second, 22u64));
        ThreadView::contains_refl(view@);
        session.visible_offer(&consumer, &second, 22u64, view@);
        second.expose_visible(&consumer, view@);
        pending_position(
            shared, create_open_invariant_credit(), batch.4.tracked_borrow(0),
            Some(second.pub_receipt.tracked_borrow()),
        );
        session.consumer_head_ready_monotonic(&head, entered, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &second, 22u64, view@,
        );
        assert(second.slot_position() == 1);
        let ghost sent = view@;
        let tracked free = idle.tracked_borrow().borrow_view();
        ThreadView::join_contains(view@, free@);
        let tracked mut sample_view = view.join(free);
        session.consumer_head_ready_monotonic(&head, sent, sample_view@);
        let tracked size = session.reserved_size_after_offer(
            &consumer, idle.tracked_borrow(), &head, &budget, &second, 22u64, sample_view@,
        );
        assert(size.count() == 2);
        let ghost reading;
    }
    let reserved = {
        proof_with! { Tracked(&mut sample_view), Tracked(Some(&size)) => Ghost(reading) }
        consumer.size_long()
    };
    proof_decl! {
        assert(reserved == 2 && reading.count() == 2);
        assert(reading.head_word() == 0 && reading.tail_word() == 4);
        let ghost before_peek = view@;
        let tracked peek_idle;
        let tracked peek;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(idle), Tracked(Some(&second))
                => (_, Tracked(peek_idle), Tracked(peek))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    proof_decl! {
        if seen.is_some() {
            let tracked publication = peek.publication(&consumer, before_peek, view@);
            pending_position(shared, create_open_invariant_credit(), batch.4.tracked_borrow(0), Some(publication));
            assert(false);
        }
        assert(seen.is_none() && peek.unavailable() && peek.position() == Some(0int));
        assert(peek_idle.unwrap().published() == 0);
        session.visible_offer(&consumer, &second, 22u64, view@);
        let ghost before_poll = view@;
        let tracked poll_idle;
        let tracked poll;
    }
    let taken = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(peek_idle), Tracked(Some(&second))
                => (_, _, _, Tracked(poll_idle), Tracked(poll))
        }
        consumer.poll()
    };
    proof_decl! {
        if taken.is_some() {
            let tracked publication = poll.publication(&consumer, before_poll, view@);
            pending_position(shared, create_open_invariant_credit(), batch.4.tracked_borrow(0), Some(publication));
            assert(false);
        }
        assert(taken.is_none() && poll.unavailable() && poll.position() == Some(0int));
        assert(poll_idle.unwrap().published() == 0);
        let ghost before_drain = view@;
        let tracked drain_idle;
        let tracked empty;
        let tracked readings;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(poll_idle), Tracked(None)
                => (_, Tracked(readings), _, _, Tracked(drain_idle), Tracked(empty))
        }
        consumer.drain(|_x: u64| {}, 2)
    };
    proof_decl! {
        if count > 0 {
            let tracked d = readings.tracked_borrow(0);
            session.bind_dequeue(&consumer, d);
            session.expose_dequeued_publication(d);
            pending_position(shared, create_open_invariant_credit(), batch.4.tracked_borrow(0), Some(&d.receipt));
            assert(false);
        }
        assert(count == 0 && drain_idle.unwrap().published() == 0);
        assert(empty.unwrap().position() == Some(0int));
        ThreadView::contains_trans(view@, before_drain, before_poll);
        ThreadView::contains_trans(view@, before_poll, before_peek);
        let ghost after_drain = view@;
        let tracked event;
    }
    // SAFETY: This producer still owns the entire single-slot reservation.
    let posted = unsafe {
        proof_with! { Tracked(shared), Tracked(batch), Tracked(&mut writer) => Tracked(event) }
        core.mp_publish_offer(chunk, ticket, 11u64)
    };
    proof_decl! {
        assert(posted == Ok(()));
        ThreadView::contains_trans(writer@, reserved_at, entered);
        ThreadView::contains_trans(writer@, reserved_at, shared.constant().base);
        if obs.inner.anchor.is_some() {
            ThreadView::contains_trans(writer@, reserved_at, obs.inner.anchor.unwrap().1@.0.observation().seen);
        }
        let tracked earlier = session.close_offer_call(
            &obs, &first_budget, entered, writer@, Some(event), bound, tail_read, None, posted, 11u64,
        );
        assert(session.published_offer(&earlier, 11u64));
        assert(earlier.slot_position() == 0);
        ThreadView::join_contains(after_drain, writer@);
        view = view.join(writer);
        ThreadView::contains_trans(view@, after_drain, before_peek);
        session.visible_offer(&consumer, &earlier, 11u64, view@);
        session.visible_offer(&consumer, &second, 22u64, view@);
        let tracked mut pubs = MpPublications::empty();
        pubs.include(create_open_invariant_credit(), &consumer, &earlier, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &second, view@);
        let ghost visible = view@;
        let tracked receipts;
        let ghost delivered;
        let tracked next;
        let tracked miss;
    }
    let delivered_count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(drain_idle), Tracked(Some(pubs))
                => (_, Tracked(receipts), _, Ghost(delivered), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, 2)
    };
    proof! {
        if delivered_count < 2 {
            assert(pubs.visible(&consumer, delivered_count as int, visible));
            assert(false);
        }
        assert(delivered_count == 2 && next.unwrap().published() == 2 && miss.is_none());
        let tracked a = receipts.tracked_borrow(0);
        let tracked b = receipts.tracked_borrow(1);
        session.bind_dequeue(&consumer, a);
        session.bind_dequeue(&consumer, b);
        session.dequeued_matches_offer(create_open_invariant_credit(), a, &earlier, 11u64);
        session.dequeued_matches_offer(create_open_invariant_credit(), b, &second, 22u64);
        assert(delivered =~= seq![11u64, 22u64]);
    }
}
