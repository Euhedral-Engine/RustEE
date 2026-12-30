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
        let ghost predecessor = batch.4[0].2.1@.0;
        assert(batch.1@ == predecessor);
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
        assert(shared.constant().slots == 2 && shared.constant().words.window() == 2);
        assert(predecessor < second.generation());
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
        proof_with! { Tracked(shared), Tracked(batch), Tracked(first_budget.permits.split(2)), Tracked(&mut writer) => Tracked(event) }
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
        assert(earlier.generation() == predecessor);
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
        assert(a.position() == 0 && b.position() == 1);
        assert(a.generation() == predecessor && a.generation() < b.generation());
        assert(delivered =~= seq![11u64, 22u64]);
    }
}

/// The first producer in the successor pauses while a later item is
/// published. Following the link cannot consume either ticket early.
#[verus_verify(spinoff_prover)]
fn a_delayed_successor_preserves_the_head_across_a_link(drain_first: bool) {
    use crate::queues::sp_access::verus::multi_producer::live::authenticate_pub_unique;
    use crate::queues::{MpscQueue, Single};

    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        let tracked start;
        let tracked reader;
    }
    let (queue, first, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(reader), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    let peer = queue.producer();
    let core = first.mp_core();
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &first);
        session.bind_producer(&queue, &peer);
        session.bind_consumer(&queue, &consumer);
        let ghost base = view@;
        let tracked front;
    }
    let seeded = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(front)
        }
        peer.offer(7u64)
    };
    proof_decl! {
        assert(seeded == Ok(()));
        session.consumer_head_ready_monotonic(&head, base, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &front, 7u64, view@,
        );
        assert(front.slot_position() == 0);
        let ghost posted = view@;
        ThreadView::join_contains(reader@, posted);
        view = reader.join(view);
        consumer.mp_attached_later(reader@, view@);
        session.visible_offer(&consumer, &front, 7u64, view@);
        let ghost before = consumer;
        let ghost joined = view@;
    }
    {
        let initial = {
            proof_with! { Tracked(&mut view), Tracked(Some(&front)) => (_, _, _) }
            consumer.peek()
        };
        proof! {
            assert(initial.is_some() && *initial->Some_0 == 7u64);
            assert(consumer.mp_consumed() == 0);
        }
    }
    proof_decl! {
        session.bind_same_consumer(&before, &consumer);
        session.expose_consumer_publications(&consumer);
        ThreadView::contains_trans(view@, joined, posted);
        session.visible_offer(&consumer, &front, 7u64, view@);
        front.expose_visible(&consumer, view@);
        session.observer_ready_monotonic(&obs, posted, view@);
        session.consumer_head_ready_monotonic(&head, posted, view@);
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
        pending_position(
            shared, create_open_invariant_credit(), batch.4.tracked_borrow(p),
            Some(front.pub_receipt.tracked_borrow()),
        );
        session.reservation_budget_bound(
            create_open_invariant_credit(), &head, &budget, tail_read.tracked_borrow(), entered,
        );
        assert(p == 1);
        let ghost successor = batch.4[1].2.1@.0;
        assert(batch.1@ == successor);
        let ghost reserved_at = writer@;
        ThreadView::contains_trans(reserved_at, entered, posted);
        session.observer_ready_monotonic(&obs, entered, reserved_at);
        session.consumer_head_ready_monotonic(&head, entered, reserved_at);
        consumer.mp_attached_later(entered, reserved_at);
        view = writer;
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
            shared, create_open_invariant_credit(), batch.4.tracked_borrow(1),
            Some(second.pub_receipt.tracked_borrow()),
        );
        session.fifo_order_offer_offer(create_open_invariant_credit(), &front, 7u64, &second, 22u64);
        session.consumer_head_ready_monotonic(&head, reserved_at, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &second, 22u64, view@,
        );
        assert(second.slot_position() == 2);
        assert(shared.constant().slots == 2 && shared.constant().words.window() == 2);
        assert(successor < second.generation());
        let ghost sent = view@;
        consumer.mp_attached_later(reserved_at, sent);
        // The peer has already reserved and filled the position after this ticket.
        session.pending_chunk_order(
            create_open_invariant_credit(), &consumer, sent,
            &front, 7u64, batch.4.tracked_borrow(1),
        );
        assert(front.generation() < successor);
        ThreadView::contains_trans(sent, reserved_at, posted);
        session.visible_offer(&consumer, &front, 7u64, sent);
        let ghost held = consumer;
    }
    if drain_first {
        proof_decl! {
            let tracked prefix;
            let tracked released;
            let tracked stopped;
            let ghost visits;
        }
        let count = {
            proof_with! {
                Tracked(&mut view), Tracked(None)
                => (_, Ghost(visits), _, Tracked(prefix), Tracked(released), Tracked(stopped))
            }
            consumer.drain(|_x: u64| {}, 3)
        };
        proof! {
            session.bind_same_consumer(&held, &consumer);
            assert(count > 0);
            if count > 1 {
                let tracked skipped = prefix.tracked_borrow(1);
                session.bind_dequeue(&consumer, skipped);
                session.expose_dequeued_publication(skipped);
                pending_position(
                    shared, create_open_invariant_credit(), batch.4.tracked_borrow(1),
                    Some(&skipped.receipt),
                );
                assert(false);
            }
            let tracked delivered = prefix.tracked_borrow(0);
            session.bind_dequeue(&consumer, delivered);
            session.dequeued_matches_offer(create_open_invariant_credit(), delivered, &front, 7u64);
            assert(count == 1 && visits.deliveries.len() == 1);
            assert(visits.deliveries[0].1 == 7u64);
            assert(stopped.unwrap().position() == Some(1int));
            assert(released.unwrap().position() == 2);
        }
    } else {
        let seed = {
            proof_with! { Tracked(&mut view), Tracked(Some(&front)) => (_, _, _, _, _) }
            consumer.poll()
        };
        proof! { assert(seed == Some(7u64)); }
    }
    proof_decl! {
        assert(consumer.mp_consumed() == 1);
        session.bind_same_consumer(&held, &consumer);
        session.expose_consumer_publications(&consumer);
        session.visible_offer(&consumer, &second, 22u64, view@);
        let ghost before_peek = view@;
        let ghost at_link = consumer;
        let tracked peek;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(Some(&second)) => (_, _, Tracked(peek)) }
            consumer.peek()
        };
        proof! {
            if seen.is_some() {
                let tracked pub_at = peek.tracked_borrow().publication(&at_link, before_peek, view@);
                pending_position(
                    shared, create_open_invariant_credit(), batch.4.tracked_borrow(1), Some(pub_at),
                );
                assert(false);
            }
            assert(seen.is_none() && peek.unwrap().unavailable());
            assert(peek.unwrap().position() == Some(1int) && consumer.mp_consumed() == 1);
        }
    }
    proof_decl! {
        session.bind_same_consumer(&at_link, &consumer);
        session.expose_consumer_publications(&consumer);
        ThreadView::contains_trans(view@, before_peek, sent);
        session.visible_offer(&consumer, &second, 22u64, view@);
        let ghost before_poll = view@;
        let ghost at_gap = consumer;
        let tracked poll;
    }
    let taken = {
        proof_with! { Tracked(&mut view), Tracked(Some(&second)) => (_, _, _, _, Tracked(poll)) }
        consumer.poll()
    };
    proof_decl! {
        if taken.is_some() {
            let tracked pub_at = poll.tracked_borrow().publication(&at_gap, before_poll, view@);
            pending_position(
                shared, create_open_invariant_credit(), batch.4.tracked_borrow(1), Some(pub_at),
            );
            assert(false);
        }
        assert(taken.is_none() && poll.unwrap().unavailable());
        assert(poll.unwrap().position() == Some(1int) && consumer.mp_consumed() == 1);
        session.bind_same_consumer(&at_gap, &consumer);
        let ghost before_drain = view@;
        let ghost prior = consumer;
        let tracked empty;
        let tracked readings;
        let tracked released;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None)
            => (_, _, _, Tracked(readings), Tracked(released), Tracked(empty))
        }
        consumer.drain(|_x: u64| {}, 2)
    };
    proof_decl! {
        session.bind_same_consumer(&prior, &consumer);
        if count > 0 {
            let tracked d = readings.tracked_borrow(0);
            session.bind_dequeue(&consumer, d);
            session.expose_dequeued_publication(d);
            pending_position(shared, create_open_invariant_credit(), batch.4.tracked_borrow(1), Some(&d.receipt));
            assert(false);
        }
        assert(count == 0 && consumer.mp_consumed() == 1);
        assert(empty.unwrap().position() == Some(1int) && released.unwrap().position() == 2);
        ThreadView::contains_trans(view@, before_drain, before_poll);
        ThreadView::contains_trans(view@, before_poll, sent);
        let ghost after_drain = view@;
        let tracked event;
    }
    // SAFETY: This producer still owns the entire single-slot reservation.
    let posted = unsafe {
        proof_with! { Tracked(shared), Tracked(batch), Tracked(first_budget.permits.split(2)), Tracked(&mut writer) => Tracked(event) }
        core.mp_publish_offer(chunk, ticket, 11u64)
    };
    proof_decl! {
        assert(posted == Ok(()));
        ThreadView::contains_trans(writer@, reserved_at, entered);
        ThreadView::contains_trans(writer@, reserved_at, shared.constant().base);
        if obs.inner.anchor.is_some() {
            ThreadView::contains_trans(writer@, reserved_at, obs.inner.anchor.unwrap().1@.0.observation().seen);
        }
        assert(event.auth.0.1@.1 == successor);
        let tracked earlier = session.close_offer_call(
            &obs, &first_budget, entered, writer@, Some(event), bound, tail_read, None, posted, 11u64,
        );
        assert(session.published_offer(&earlier, 11u64));
        assert(earlier.slot_position() == 1 && earlier.generation() == successor);
        ThreadView::join_contains(after_drain, writer@);
        view = view.join(writer);
        ThreadView::contains_trans(view@, after_drain, sent);
        consumer.mp_attached_later(after_drain, view@);
        session.visible_offer(&consumer, &earlier, 11u64, view@);
        let ghost joined = view@;
        let ghost resumed = consumer;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(Some(&earlier)) => (_, _, _) }
            consumer.peek()
        };
        proof! {
            assert(seen.is_some() && *seen->Some_0 == 11u64);
            assert(consumer.mp_consumed() == 1);
        }
    }
    proof_decl! {
        session.bind_same_consumer(&resumed, &consumer);
        ThreadView::contains_trans(view@, joined, sent);
        ThreadView::contains_trans(view@, joined, writer@);
        session.visible_offer(&consumer, &earlier, 11u64, view@);
        session.visible_offer(&consumer, &second, 22u64, view@);
        session.expose_consumer_publications(&consumer);
        earlier.expose_visible(&consumer, view@);
        let tracked borrowed = consumer.borrow_mp_held_receipt(view@);
        authenticate_pub_unique(
            shared, create_open_invariant_credit(), borrowed, earlier.pub_receipt.tracked_borrow(),
        );
        assert(borrowed.1@.1 == successor && borrowed.1@.3 == 11u64);
        let tracked mut pubs = MpPublications::empty();
        pubs.include(create_open_invariant_credit(), &consumer, &earlier, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &second, view@);
        let ghost visible = view@;
        let ghost after_peek = consumer;
        let tracked receipts;
        let ghost trace;
        let tracked next;
        let tracked miss;
    }
    let delivered_count = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&pubs))
            => (_, Ghost(trace), _, Tracked(receipts), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, 2)
    };
    proof! {
        if delivered_count < 2 {
            assert(pubs.visible(&after_peek, 1 + delivered_count as int, visible));
            assert(false);
        }
        assert(delivered_count == 2 && consumer.mp_consumed() == 3);
        assert(next.unwrap().position() == 6 && miss.is_none());
        session.bind_same_consumer(&after_peek, &consumer);
        let tracked a = receipts.tracked_borrow(0);
        let tracked b = receipts.tracked_borrow(1);
        session.bind_dequeue(&consumer, a);
        session.bind_dequeue(&consumer, b);
        session.dequeued_matches_offer(create_open_invariant_credit(), a, &earlier, 11u64);
        session.dequeued_matches_offer(create_open_invariant_credit(), b, &second, 22u64);
        assert(a.position() == 1 && b.position() == 2);
        assert(a.generation() == successor && front.generation() < a.generation());
        assert(a.generation() < b.generation());
        assert(trace.deliveries[0].1 == 11u64 && trace.deliveries[1].1 == 22u64);
    }
}

/// Hold one input vector open across its reservations. A two-slot chunk
/// grants one value per reservation. For two or more inputs a peer wins
/// the second position with an offer or the next two with a fill.
/// The consumer releases that space before the first writer resumes.
#[verus_verify(spinoff_prover)]
#[verus_spec(taken =>
    ensures taken == old(items)@.len(), final(items)@.len() == 0,
)]
fn a_peer_can_offer_or_fill_between_the_first_two_parts_of_a_fill<T>(
    items: &mut Vec<T>,
    peer_item: T,
    mut follow: Option<T>,
) -> usize {
    use crate::queues::queue_utils::mp_fill_wanted;
    use crate::queues::vec_prefix::VecPrefixDrain;
    use crate::queues::{MP_TICKET_PERIOD, MpRead, MpscQueue, Single, TaggedSlot};

    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        let tracked start;
        let tracked reader;
        let ghost input = items@;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(reader), Tracked(start), _) }
        MpscQueue::<T>::new_with_handles(2)
    };
    let peer = queue.producer();
    let core = producer.mp_core();
    proof_decl! {
        let tracked (session, mut budget, mut obs, mut head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_producer(&queue, &peer);
        session.bind_consumer(&queue, &consumer);
        let ghost activated = view@;
        ThreadView::join_contains(reader@, activated);
        view = reader.join(view);
        consumer.mp_attached_later(reader@, view@);
        session.observer_ready_monotonic(&obs, activated, view@);
        session.consumer_head_ready_monotonic(&head, activated, view@);
        let ghost middle = peer_item;
        let ghost later = follow;
        let ghost width = if later.is_some() { 2int } else { 1int };
        let ghost order = if input.len() <= 1 { input } else if later.is_some() {
            input.insert(1, middle).insert(2, later.unwrap())
        } else { input.insert(1, middle) };
    }
    let length = items.len();
    let mut left = length;
    let mut extra = Some(peer_item);
    let mut drain = VecPrefixDrain::new(items);
    proof_decl! { let ghost restored = drain.restored(); }
    #[verus_spec(
        invariant
            drain.valid(), drain.incoming() == input, drain.restored() == restored,
            input.len() == length,
            left == drain.pending().len(), drain.cursor() + left == input.len(),
            extra.is_some() ==> extra == Some(middle) && drain.cursor() <= 1,
            extra.is_none() ==> input.len() > 1 && drain.cursor() >= 1,
            extra.is_some() ==> later == follow,
            width == if later.is_some() { 2int } else { 1int },
            order == if input.len() <= 1 { input } else if later.is_some() {
                input.insert(1, middle).insert(2, later.unwrap())
            } else { input.insert(1, middle) },
            *core == *producer.arc(),
            session.matches_producer(&producer), session.matches_producer(&peer),
            session.matches_consumer(&consumer), consumer.mp_attached_at(view@),
            consumer.mp_consumed() == drain.cursor() + (if extra.is_some() { 0int } else { width }),
            !session.is_bounded(), session.window() == 2,
            session.consumer_head_ready(&head, view@),
            session.observer_ready(&obs, view@), obs.is_sole(),
            obs.floor() == 2 * consumer.mp_consumed(), head.cycle_floor() == obs.floor(),
            session.owns_budget(&budget), budget.remaining() == MP_TICKET_PERIOD - 3,
        decreases 2 * left + (if extra.is_some() { 1int } else { 0int })
    )]
    while left > 0 {
        proof_decl! {
            let ghost begin = drain.cursor() as int;
            let ghost mut i = consumer.mp_consumed() as int;
            let ghost before = view@;
            let tracked front;
            assert(0 <= i < order.len());
        }
        if left < length && extra.is_some() {
            let value = extra.take().unwrap();
            if follow.is_some() {
                let second = follow.take().unwrap();
                let mut pair = Vec::new();
                pair.push(value);
                pair.push(second);
                proof_decl! {
                    assert(i == 1 && obs.floor() == 2);
                    assert(pair@[0] == middle && pair@[1] == second);
                    let ghost both = pair@;
                    let tracked filled;
                }
                let count = {
                    proof_with! {
                        Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view),
                        Tracked(None), Tracked(None) => Tracked(filled)
                    }
                    peer.fill(&mut pair)
                };
                proof_decl! {
                    assert(count == 2 && pair@.len() == 0);
                    consumer.mp_attached_later(before, view@);
                    session.consumer_head_ready_monotonic(&head, before, view@);
                    session.fill_position_budget_bound(
                        create_open_invariant_credit(), &head, &budget, &filled, 2, view@,
                    );
                    assert(1 <= filled.slot_position(0) < filled.slot_position(1) <= 2);
                    assert(filled.slot_position(0) == 1 && filled.slot_position(1) == 2);
                    assert(session.published_fill_at(&filled, 0, both[0]));
                    assert(session.published_fill_at(&filled, 1, both[1]));
                    let tracked first = session.project_fill(create_open_invariant_credit(), &filled, 0, middle);
                    session.fill_publication(&filled, 0, middle);
                    session.visible_fill(&consumer, &first, &filled, 0, middle, view@);
                    let ghost from = view@;
                    let ghost prior = consumer;
                    let tracked receipt;
                }
                let one = {
                    proof_with! {
                        Tracked(&mut view), Tracked(Some(&first)) => (_, _, Tracked(receipt), _, _)
                    }
                    consumer.poll()
                };
                proof! {
                    assert(one == Some(order[1]) && receipt.unwrap().position() == 1);
                    assert(consumer.mp_consumed() == 2);
                    i = i + 1;
                    session.bind_same_consumer(&prior, &consumer);
                    session.consumer_head_ready_monotonic(&head, from, view@);
                    session.observer_ready_monotonic(&obs, from, view@);
                    session.fill_publication(&filled, 1, second);
                    ThreadView::contains_trans(view@, from, filled.publication_at(1));
                    front = session.project_fill(create_open_invariant_credit(), &filled, 1, second);
                    session.visible_fill(&consumer, &front, &filled, 1, second, view@);
                    assert(front.slot_position() == 2 && front.item() == Some(order[2]));
                }
            } else {
                let accepted = {
                    proof_with! {
                        Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
                            => Tracked(front)
                    }
                    peer.offer(value)
                };
                proof! {
                    assert(accepted == Ok(()) && i == 1 && value == middle);
                    ThreadView::contains_refl(view@);
                    consumer.mp_attached_later(before, view@);
                    session.consumer_head_ready_monotonic(&head, before, view@);
                    session.offer_position_budget_bound(
                        create_open_invariant_credit(), &head, &budget, &front, middle, view@,
                    );
                    session.visible_offer(&consumer, &front, middle, view@);
                    assert(front.slot_position() == 1 && front.item() == Some(order[1]));
                }
            }
        } else {
            let rem = drain.remaining();
            let wanted = mp_fill_wanted(rem);
            proof_decl! {
                assert(INCREMENT == 2) by (compute);
                session.open_producer_call(&producer, &obs, &budget, before);
                let tracked shared = session.shared.borrow();
                let tracked ring = match &session.ring {
                    Some(r) => Some(r.borrow()),
                    None => None,
                };
                let tracked mut witness: LiveWitness<T, TaggedSlot<T>> = None;
                let tracked batch;
                let tracked end;
            }
            // SAFETY: The core belongs to the live multi-producer queue.
            let reservation = unsafe {
                proof_with! {
                    Tracked(shared), Tracked(ring), Tracked(&obs.inner), Tracked(None),
                    Tracked(None), Tracked(&mut budget.inner), Tracked(&mut witness), Tracked(&mut view)
                        => (Tracked(batch), _, Tracked(end), _)
                }
                core.mp_reserve::<false>(wanted)
            };
            let (chunk, tail, units) = match reservation {
                Reservation::Reserved { chunk, tail, count } => (chunk, tail, count),
                Reservation::Full => {
                    proof! { assert(false); }
                    return 0;
                }
            };
            let count = {
                proof_with! { Ghost(rem) }
                crate::queues::queue_utils::mp_fill_count(units)
            };
            proof_decl! {
                let tracked granted = batch.tracked_unwrap();
                let ghost position = granted.0.interval().2;
                assert(units == 2 && count == 1);
                let tracked payment = budget.permits.split(2);
                session.consumer_head_ready_monotonic(&head, before, view@);
                session.account_fill_part(
                    create_open_invariant_credit(), &head, &budget, end.tracked_borrow(),
                    &obs, view@, position, units as int,
                );
                assert(position == 2 * i);
                let ghost reserved = view@;
                let tracked mut publications;
            }
            // SAFETY: The winning interval fits the unconsumed input suffix.
            unsafe {
                proof_with! {
                    Tracked(shared), Tracked(granted), Tracked(payment), Tracked(&mut view) => Tracked(publications)
                }
                core.mp_publish_batch(chunk, tail, &mut drain, count);
            }
            proof! {
                ThreadView::contains_trans(view@, reserved, before);
                consumer.mp_attached_later(before, view@);
                session.consumer_head_ready_monotonic(&head, reserved, view@);
                session.observer_ready_monotonic(&obs, reserved, view@);
                session.expose_consumer_publications(&consumer);
                assert(publications.contains_key(begin));
                let tracked event = publications.tracked_remove(begin);
                front = MpRead::project_release(&consumer, view@, event.auth.0);
                assert(front.slot_position() == i && front.item() == Some(input[begin]));
                assert(input[begin] == order[i]);
                drain.locate_prefix();
            }
        }
        proof_decl! {
            assert(front.slot_position() == i && front.item() == Some(order[i]));
            assert(drain.cursor() + (if extra.is_some() { 0int } else { width }) == i + 1);
            let ghost at_front = view@;
            let ghost handle = consumer;
            let tracked taken;
            let tracked released;
        }
        let item = {
            proof_with! {
                Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(taken), Tracked(released), _)
            }
            consumer.poll()
        };
        proof! {
            assert(item == Some(order[i]));
            assert(taken.unwrap().position() == i && consumer.mp_consumed() == i + 1);
            let tracked advanced = released.tracked_unwrap();
            session.bind_same_consumer(&handle, &consumer);
            session.bind_head_observation(&consumer, &advanced);
            assert(advanced.position() == 2 * (i + 1));
            if i + 1 == 0x4000_0000_0000_0000int {
                advanced.identify_ticket(&consumer, i64::MIN);
                assert(advanced.ticket() == i64::MIN);
            }
            if 2 * (i + 1) == MP_TICKET_PERIOD {
                advanced.identify_ticket(&consumer, 0i64);
                assert(advanced.ticket() == 0);
            }
            session.observer_ready_monotonic(&obs, at_front, view@);
            session.consumer_head_ready_monotonic(&head, at_front, view@);
            let tracked next = session.clone_head_observation(
                create_open_invariant_credit(), &advanced, &obs, view@,
            );
            ThreadView::contains_refl(view@);
            obs = session.advance_observer(create_open_invariant_credit(), obs, next, view@);
            let tracked renewed = session.slide_cycle_floor_sole(
                create_open_invariant_credit(), &mut obs, &mut head, 2 * (i + 1), view@,
            );
            budget.join_for(&session, renewed);
        }
        left = drain.remaining();
    }
    let taken = drain.taken();
    proof! {
        assert(extra.is_none() == (input.len() > 1));
        assert(consumer.mp_consumed() == order.len());
        assert(head.cycle_floor() == 2 * order.len());
    }
    drain.close();
    taken
}
