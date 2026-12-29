// verus: proven
//! External-module constructor-rooted client exercising the public multi-consumer (`SpmcQueue`,
//! `MpmcQueue`, `PointerSpmcQueue`, `PointerMpmcQueue`) and live multi-producer single-consumer
//! (`MpscQueue`, `PointerMpscQueue`) contracts, plus verified `SinkPush` for `Producer<T, Multi, S>`.
//!
//! Imported at crate root outside `crate::queues` so every specification, receipt, observation,
//! sink, and handle lemma verified here relies solely on `crate::queues::*` public exports.

use crate::queues::queue_utils::{MAX_SIZE, rounded_power_of_two};
use crate::queues::{
    CompactPointer, MpPublications, MpmcQueue, MpscQueue, Multi, PointerMpmcQueue,
    PointerMpscQueue, PointerSpmcQueue, QueuedBatch, Single, SpmcQueue, SpscQueue,
    mp_producer_transfer_published_views, mp_producer_transfer_publishes,
    producer_transfer_published_views,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify(spinoff_prover)]
fn newly_issued_consumers_use_the_same_reservation_and_shared_pass() {
    proof_decl! {
        Multi::permits_shared_ownership();
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (_, Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let first = queue.consumer();
    let alias = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&first, initial.unwrap());
        queue.issued_consumer_permissions(&first, &alias);
        queue.issued_consumer_shared(&alias);
        assert(alias.reserved_consumption(initial.unwrap()));
        assert(!alias.permits_shared(None));
        let tracked sharing = alias.share_consumption(
            create_open_invariant_credit(), initial.tracked_unwrap(),
        );
        let tracked pass = sharing.borrow();
    }
    let later = queue.consumer();
    proof! {
        queue.issued_consumer_permissions(&first, &later);
        assert(first.permits_shared(Some(pass)));
        assert(later.permits_shared(Some(pass)));
    }
    let _cleared = {
        proof_with! { Tracked(Some(pass)), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        later.clear()
    };
}

#[verus_verify(spinoff_prover)]
fn bounded_handles_share_access_with_later_consumers() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(4 < MAX_SIZE) by (compute);
    }
    let (queue, _producer, first) = {
        proof_with! { Ghost(false) => (_, _, _, _) }
        MpmcQueue::<u64>::bounded_with_handles(4)
    };
    let later = queue.consumer();
    proof! {
        assert(queue.shared_consumption());
        assert(first.permits_shared(None));
        assert(later.permits_shared(None));
    }
    let _cleared = {
        proof_with! { Tracked(None), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        later.clear()
    };
}

/// Keeping every producer credit rules out a ready slot on a fresh queue.
#[verus_verify(spinoff_prover)]
fn a_fresh_idle_poll_observes_the_vacant_first_slot() {
    proof_decl! {
        Multi::permits_shared_ownership();
        let tracked start;
        let tracked idle;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(idle)) }
        MpmcQueue::<u64>::new(2)
    };
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, idle.unwrap());
        let tracked (session, budget, _obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_consumer(&queue, &consumer);
        let ghost start_peek = view@;
        let tracked peek_idle;
        let tracked peek_read;
        let ghost seen;
    }
    let first = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(idle), Tracked(None)
                => (Ghost(seen), Tracked(peek_idle), Tracked(peek_read))
        }
        consumer
            .peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } })
    };
    proof_decl! {
        if seen.is_some() {
            session.read_position_budget_bound(
                create_open_invariant_credit(), &consumer, &head, &budget, &peek_read, start_peek, view@,
            );
            assert(false);
        }
        assert(first.is_none() && seen.is_none());
        assert(peek_read.unavailable() && peek_read.position() == Some(0int));
        session.consumer_head_ready_monotonic(&head, start_peek, view@);
        let tracked idle = peek_idle;
        let ghost before = view@;
        let tracked observed;
        let tracked next;
        let tracked read;
    }
    let item = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(idle), Tracked(None)
                => (_, _, Tracked(observed), Tracked(next), Tracked(read))
        }
        consumer.poll()
    };
    proof! {
        if item.is_some() {
            let tracked release = observed.tracked_unwrap();
            session.bind_head_observation(&consumer, &release);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &release, before);
            assert(false);
        }
        assert(item.is_none());
        assert(next.unwrap().published() == 0);
        assert(read.issued_for(&consumer, before, view@));
        assert(read.position() == Some(0int));
        assert(!read.busy() && read.unavailable());
    }
}

/// An idle single consumer sees no item before the first reservation.
#[verus_verify(spinoff_prover)]
fn a_fresh_single_consumer_peeks_and_polls_the_same_vacant_slot() {
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked cv;
        let tracked start;
    }
    let (queue, _producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, budget, _observer, head, startup) = queue.start_live_mp_growing(0, start);
        session.bind_consumer(&queue, &consumer);
        ThreadView::join_contains(cv@, startup@);
        let tracked mut view = cv.join(startup);
        consumer.mp_attached_later(cv@, view@);
        session.consumer_head_ready_monotonic(&head, startup@, view@);
        let ghost first = consumer;
        let ghost before = view@;
        let tracked peek;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(None) => (_, _, Tracked(peek)) }
            consumer.peek()
        };
        proof! {
            if seen.is_some() {
                session.read_position_budget_bound(
                    create_open_invariant_credit(), &first, &head, &budget, peek.tracked_borrow(), before, view@,
                );
                assert(false);
            }
            assert(seen.is_none() && peek.unwrap().unavailable());
            assert(peek.unwrap().position() == Some(0int));
        }
    }
    proof_decl! {
        session.bind_same_consumer(&first, &consumer);
        session.consumer_head_ready_monotonic(&head, before, view@);
        let ghost after_peek = consumer;
        let ghost taken_at = view@;
        let tracked poll;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(None) => (_, _, _, _, Tracked(poll)) }
        consumer.poll()
    };
    proof! {
        if item.is_some() {
            session.read_position_budget_bound(
                create_open_invariant_credit(), &after_peek, &head, &budget, poll.tracked_borrow(), taken_at, view@,
            );
            assert(false);
        }
        assert(item.is_none() && poll.unwrap().unavailable());
        assert(poll.unwrap().position() == Some(0int));
        assert(consumer.mp_consumed() == 0);
    }
}

/// Only the remaining item needs sink credit. The subsequent empty transfer needs none.
#[verus_verify(spinoff_prover)]
fn a_partially_consumed_source_transfers_its_last_item_with_a_maximum_limit(a: u64, b: u64) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked mut pv;
        let tracked cv;
    }
    let (queue, mut writer, mut source) = {
        proof_with! { Ghost(false) => (Tracked(pv), Tracked(cv), _, _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let ghost birth = writer;
        let tracked first;
    }
    let sent_a = {
        proof_with! { Tracked(&mut pv) => Tracked(first) }
        writer.offer(a)
    };
    proof_decl! {
        assert(sent_a.is_ok());
        writer.same_handle_preserves_producer(&birth, &queue);
        let ghost once = writer;
        let ghost after_a = pv@;
        let tracked second;
    }
    let sent_b = {
        proof_with! { Tracked(&mut pv) => Tracked(second) }
        writer.offer(b)
    };
    proof_decl! {
        assert(sent_b.is_ok());
        writer.same_handle_preserves_producer(&once, &queue);
        let tracked item_a = first.tracked_unwrap();
        let tracked item_b = second.tracked_unwrap();
        let ghost before = source;
        let ghost after_b = pv@;
        ThreadView::contains_trans(after_b, after_a, item_a.published_view());
        ThreadView::join_contains(cv@, pv@);
        let tracked mut view = cv.join(pv);
        source.spsc_attached_later(cv@, view@);
        ThreadView::contains_trans(view@, after_b, item_a.published_view());
        ThreadView::contains_trans(view@, after_b, item_b.published_view());
        let ghost joined = view@;
        let tracked took;
        let tracked empty;
    }
    let got = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(took), Tracked(empty), _, _, _) }
        source.poll()
    };
    proof_decl! {
        if got.is_none() {
            empty.tracked_borrow().excludes_visible(&item_a, joined);
            assert(false);
        }
        took.tracked_borrow().agrees_with(&item_a);
        assert(got == Some(a));
        assert(source.spsc_ticket() == 1 && writer.spsc_ticket() == 2);
        source.same_handle_preserves_consumer(&before, &queue);
        ThreadView::contains_trans(view@, joined, item_b.published_view());
        let tracked start;
    }
    let (target, mut sink, _) = {
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, observer, _, startup) = target.start_live_mp_growing(0, start);
        session.bind_producer(&target, &sink);
        let ghost after_take = view@;
        ThreadView::join_contains(view@, startup@);
        let tracked mut view = view.join(startup);
        source.spsc_attached_later(after_take, view@);
        ThreadView::contains_trans(view@, after_take, item_b.published_view());
        session.observer_ready_monotonic(&observer, startup@, view@);
        let tracked one = budget.split_for(&session, 2);
        sink.shared_handle_has_no_mp_sink();
        sink.attach_mp_sink(session, observer, one, view@);
        let ghost initial = sink;
        let ghost rest = source;
        let ghost start_view = view@;
        let tracked bound = queue.spsc_transfer_bound(&writer, &source, after_b);
        assert(bound.available() == 1);
        let tracked claims;
        let ghost trace;
        let tracked stop;
    }
    let moved = {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)), Tracked(None)
        => (Tracked(claims), Ghost(trace), _, Tracked(stop), _, _, _, _, _) }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    };
    proof_decl! {
        if moved == 0 {
            assert(!initial.mp_sink_session().is_bounded());
            assert(trace.refused.is_none());
            stop.tracked_borrow().excludes_visible(&item_b, start_view);
            assert(false);
        }
        assert(moved == 1 && source.spsc_ticket() == 2);
        claims.tracked_borrow(0).agrees_with(&item_b);
        let ghost items = Seq::new(moved as nat, |i: int| claims[i].item());
        mp_producer_transfer_published_views(initial, sink, items, trace, view@);
        assert(sink.mp_sink_count() == 1 && sink.mp_sink_budget() == 0);
        assert(items[0] == b);
        let ghost last = (moved - 1) as int;
        let ghost target = sink.mp_sink_receipt_at(initial.mp_sink_count() as int + last).unwrap();
        assert(target.item() == Some(items[last]));
        assert(sink.mp_sink_receipt_at(0).unwrap().item() == Some(b));
        source.same_handle_preserves_consumer(&rest, &queue);
        let tracked at_end = queue.spsc_transfer_bound(&writer, &source, after_b);
        assert(at_end.available() == 0);
        let ghost again;
        let tracked missed;
    }
    let zero = {
        proof_with! { Tracked(&mut view), Tracked(Some(&at_end)), Tracked(None) => (_, Ghost(again), Tracked(missed), _, _, _, _, _) }
        source.drain_to(&mut sink, u64::MAX)
    };
    proof! {
        assert(zero == 0 && again.refused.is_none());
        assert(missed.is_some() && missed.unwrap().ticket() == 2);
        assert(sink.mp_sink_count() == 1 && sink.mp_sink_budget() == 0);
    }
}

/// Even without joining the producer view, an observed push starts after its own acquisition.
#[verus_verify(spinoff_prover)]
fn each_observed_transfer_carries_its_source_release(a: u64, b: u64, inspect: bool) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        assert(1 < MAX_SIZE) by (compute);
        let tracked mut pv;
        let tracked cv;
        let tracked sink_view;
        let tracked reader_view;
    }
    let (_queue, mut writer, mut source) = {
        proof_with! { Ghost(false) => (Tracked(pv), Tracked(cv), _, _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    let mut values = Vec::new();
    values.push(a);
    values.push(b);
    proof_decl! { let tracked offers; }
    let count = {
        proof_with! { Tracked(&mut pv) => Tracked(offers) }
        writer.fill(&mut values)
    };
    let (target, mut sink, reader) = {
        proof_with! { Ghost(false) => (Tracked(sink_view), Tracked(reader_view), _, _) }
        SpscQueue::<u64>::bounded_with_handles(1)
    };
    proof_decl! {
        assert(count == 2);
        ThreadView::join_contains(cv@, sink_view@);
        let tracked mut view = cv.join(sink_view);
        source.spsc_attached_later(cv@, view@);
        sink.spsc_attached_later(sink_view@, view@);
        let ghost initial = sink;
        let tracked claims;
        let ghost trace;
        let tracked retained;
    }
    let moved = if inspect {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None)
        => (Tracked(claims), Ghost(trace), _, _, _, _, _, _, Tracked(retained)) }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    } else {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None)
        => (Tracked(claims), Ghost(trace), _, _, _, _, _, Tracked(retained)) }
        source.drain_to(&mut sink, u64::MAX)
    };
    proof! {
        let ghost items = Seq::new(moved as nat, |i: int| claims[i].item());
        producer_transfer_published_views(initial, sink, items, trace, view@);
        sink.same_handle_preserves_producer(&initial, &target);
        target.bounded_spsc_window(&sink, &reader, view@, reader_view@, create_open_invariant_credit());
        if moved > 0 {
            claims.tracked_borrow(0).agrees_with(offers.tracked_borrow(0));
            assert(trace.step_views[0].0.contains(offers[0].published_view()));
            assert(sink.enqueued_ticket(0).unwrap().item() == a);
        }
        if trace.refused.is_some() {
            assert(moved == 1);
            retained.tracked_borrow().agrees_with(offers.tracked_borrow(1));
            assert(trace.refused.unwrap().0 == b);
            assert(trace.refused.unwrap().1.contains(offers[1].published_view()));
        }
    }
}

#[verus_verify(spinoff_prover)]
fn transfer_orders_publications_and_the_final_refusal(a: u64, b: u64, single_sink: bool) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked mut pv;
        let tracked cv;
    }
    let (queue, mut writer, mut source) = {
        proof_with! { Ghost(false) => (Tracked(pv), Tracked(cv), _, _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    let mut values = Vec::new();
    values.push(a);
    values.push(b);
    proof_decl! {
        let ghost birth = writer;
        let tracked offers;
    }
    let count = {
        proof_with! { Tracked(&mut pv) => Tracked(offers) }
        writer.fill(&mut values)
    };
    proof_decl! {
        assert(count == 2);
        writer.same_handle_preserves_producer(&birth, &queue);
        let tracked item_a = offers.tracked_borrow(0);
        let tracked item_b = offers.tracked_borrow(1);
        let ghost after_b = pv@;
        ThreadView::join_contains(cv@, pv@);
        let tracked mut view = cv.join(pv);
        source.spsc_attached_later(cv@, view@);
        ThreadView::contains_trans(view@, after_b, item_a.published_view());
        ThreadView::contains_trans(view@, after_b, item_b.published_view());
        let ghost after_fill = view@;
        let tracked bound = queue.spsc_transfer_bound(&writer, &source, after_b);
        assert(bound.available() == 2);
    }
    if single_sink {
        proof_decl! {
            assert(1 < MAX_SIZE) by (compute);
            let tracked sink_view;
            let tracked claims;
            let ghost trace;
            let tracked stop;
            let tracked retained;
            let tracked reader_view;
        }
        let (target, mut sink, reader) = {
            proof_with! { Ghost(false) => (Tracked(sink_view), Tracked(reader_view), _, _) }
            SpscQueue::<u64>::bounded_with_handles(1)
        };
        proof_decl! {
            ThreadView::join_contains(view@, sink_view@);
            view = view.join(sink_view);
            source.spsc_attached_later(after_fill, view@);
            sink.spsc_attached_later(sink_view@, view@);
            ThreadView::contains_trans(view@, after_fill, item_a.published_view());
            ThreadView::contains_trans(view@, after_fill, item_b.published_view());
            let ghost initial = sink;
            let ghost start_view = view@;
        }
        let moved = {
            proof_with! { Tracked(&mut view), Tracked(None), Tracked(None)
            => (Tracked(claims), Ghost(trace), Tracked(stop), _, _, _, _, Tracked(retained)) }
            source.drain_to(&mut sink, u64::MAX)
        };
        proof! {
            let ghost items = Seq::new(moved as nat, |i: int| claims[i].item());
            producer_transfer_published_views(initial, sink, items, trace, view@);
            sink.same_handle_preserves_producer(&initial, &target);
            target.bounded_spsc_window(&sink, &reader, view@, reader_view@, create_open_invariant_credit());
            if moved == 0 {
                assert(trace.refused.is_none());
                stop.tracked_borrow().excludes_visible(item_a, start_view);
                assert(false);
            }
            assert(moved == 1 && source.spsc_ticket() == 1);
            if trace.refused.is_none() {
                stop.tracked_borrow().excludes_visible(item_b, start_view);
                assert(false);
            }
            claims.tracked_borrow(0).agrees_with(item_a);
            assert(sink.enqueued_ticket(0).unwrap().item() == a);
            assert(source.spsc_front_ready());
            retained.tracked_borrow().agrees_with(item_b);
            assert(trace.refused.unwrap().0 == b);
            assert(trace.refused.unwrap().1.contains(item_b.published_view()));
            assert(trace.refused.unwrap().1.contains(trace.step_views[0].1));
            assert(sink.observed_full(trace.refused.unwrap().1, trace.refused.unwrap().2));
            assert(sink.full_observation() == Some((2int, 0int)));
        }
        return;
    }
    proof_decl! {
        let tracked start;
        let tracked claims;
        let ghost trace;
        let tracked stop;
    }
    let (target, mut sink, _) = {
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    let peer = target.producer();
    proof_decl! {
        let tracked (session, mut budget, observer, _, startup) = target.start_live_mp_growing(0, start);
        session.bind_producer(&target, &sink);
        session.bind_producer(&target, &peer);
        ThreadView::join_contains(view@, startup@);
        let tracked mut view = view.join(startup);
        source.spsc_attached_later(after_fill, view@);
        ThreadView::contains_trans(view@, after_fill, item_a.published_view());
        ThreadView::contains_trans(view@, after_fill, item_b.published_view());
        session.observer_ready_monotonic(&observer, startup@, view@);
        let tracked (observer, other) = session.enter_peer_observer(create_open_invariant_credit(), observer, view@);
        let tracked credits = budget.split_for(&session, 4);
        assert(budget.remaining() >= 2);
        sink.shared_handle_has_no_mp_sink();
        sink.attach_mp_sink(session, observer, credits, view@);
        assert(sink.mp_sink_session().matches_producer(&peer));
        assert(sink.mp_sink_session().observer_ready(&other, view@));
        assert(sink.mp_sink_session().owns_budget(&budget));
        let ghost initial = sink;
        let ghost start_view = view@;
    }
    let moved = {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)), Tracked(None)
        => (Tracked(claims), Ghost(trace), _, Tracked(stop), _, _, _, _, _) }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    };
    proof_decl! {
        let ghost items = Seq::new(moved as nat, |i: int| claims[i].item());
        mp_producer_transfer_published_views(initial, sink, items, trace, view@);
        assert(trace.refused.is_none());
        if moved == 0 {
            stop.tracked_borrow().excludes_visible(item_a, start_view);
            assert(false);
        }
        if moved == 1 {
            stop.tracked_borrow().excludes_visible(item_b, start_view);
            assert(false);
        }
        assert(moved == 2 && source.spsc_ticket() == 2);
        claims.tracked_borrow(0).agrees_with(item_a);
        claims.tracked_borrow(1).agrees_with(item_b);
        assert(sink.mp_sink_count() == 2 && sink.mp_sink_budget() == 0);
        assert(items[0] == a && items[1] == b);
        let tracked r0 = sink.borrow_mp_sink_receipt(0);
        let tracked r1 = sink.borrow_mp_sink_receipt(1);
        assert(r0.item() == Some(a) && r1.item() == Some(b));
        assert(initial.mp_sink_session().published_offer(r0, a));
        assert(initial.mp_sink_session().published_offer(r1, b));
        assert(r0.started_at().contains(start_view));
        assert(r1.started_at().contains(r0.completed_at()));
        sink.mp_sink_order(create_open_invariant_credit(), 0, 1, view@);
        assert(r0.slot_position() < r1.slot_position());
    }
}

/// A producer can still spend separate credits while the transfer holds its upper bound.
#[verus_verify(spinoff_prover)]
fn a_transfer_accounts_for_an_outstanding_producer_share(inspect: bool) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
        let tracked target_start;
    }
    let (queue, writer, mut source) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    let (target, mut sink, _) = {
        proof_with! { Ghost(false) => (_, _, Tracked(target_start), _) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, observer, head, startup) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &writer);
        session.bind_consumer(&queue, &source);
        let tracked mut share = budget.split_for(&session, 2);
        let tracked bound = session.mp_transfer_bound(&source, &head, &budget, startup@);
        assert(bound.available() == 1);
        let tracked mut view = startup;
        let tracked first;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&observer), Tracked(&mut share), Tracked(&mut view) => Tracked(first) }
        writer.offer(55u64)
    };
    proof_decl! {
        assert(sent.is_ok() && share.remaining() == 0);
        session.consumer_head_ready_monotonic(&head, first.started_at(), view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &first, 55u64, view@);
        assert(first.slot_position() == 0);
        ThreadView::join_contains(cv@, view@);
        view = cv.join(view);
        source.mp_attached_later(cv@, view@);
        session.visible_offer(&source, &first, 55u64, view@);
        let tracked (destination, credits, obs, _, init) = target.start_live_mp_growing(0, target_start);
        destination.bind_producer(&target, &sink);
        let ghost after_offer = view@;
        ThreadView::join_contains(view@, init@);
        view = view.join(init);
        source.mp_attached_later(after_offer, view@);
        destination.observer_ready_monotonic(&obs, init@, view@);
        sink.shared_handle_has_no_mp_sink();
        sink.attach_mp_sink(destination, obs, credits, view@);
        let ghost initial = sink;
        let ghost held = source;
        assert(!source.mp_held_peek());
        ThreadView::contains_trans(view@, after_offer, first.completed_at());
        session.visible_offer(&source, &first, 55u64, view@);
        let tracked mut prefix = MpPublications::empty();
        prefix.include(create_open_invariant_credit(), &source, &first, view@);
        assert(prefix.visible(&source, 0, view@));
        let tracked miss;
        let ghost entrance = view@;
        let ghost trace;
        let tracked rcpts;
    }
    let moved = if inspect {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)), Tracked(Some(&prefix))
        => (_, Ghost(trace), _, _, Tracked(rcpts), _, _, Tracked(miss), _) }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    } else {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)), Tracked(Some(&prefix))
        => (_, Ghost(trace), _, Tracked(rcpts), _, _, Tracked(miss), _) }
        source.drain_to(&mut sink, u64::MAX)
    };
    proof! {
        let ghost items = Seq::new(moved as nat, |i: int| rcpts[i].item());
        mp_producer_transfer_published_views(initial, sink, items, trace, view@);
        assert(trace.refused.is_none());
        if moved == 0 {
            assert(!prefix.visible(&held, 0, entrance));
            assert(false);
        }
        assert(moved == 1 && source.mp_consumed() == 1);
        session.bind_same_consumer(&held, &source);
        let tracked taken = rcpts.tracked_borrow(0);
        session.bind_dequeue(&source, taken);
        session.dequeued_matches_offer(create_open_invariant_credit(), taken, &first, 55u64);
        assert(miss.unwrap().unavailable() && miss.unwrap().position() == Some(1int));
        assert(miss.unwrap().issued_for(&held, entrance, view@));
        assert(sink.mp_sink_count() == 1);
        assert(sink.mp_sink_receipt_at(0).unwrap().item() == Some(55u64));
    }
}

#[verus_verify(spinoff_prover)]
fn a_fresh_bounded_sink_accepts_the_held_front() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
        let tracked target_start;
    }
    let (queue, writer, mut source) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof! { assert(1 < MAX_SIZE) by (compute); }
    let (target, mut sink, reader) = {
        proof_with! { Ghost(false) => (_, _, Tracked(target_start), _) }
        MpscQueue::<u64>::bounded_with_handles(1)
    };
    proof_decl! {
        let tracked (session, mut budget, observer, head, startup) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &writer);
        session.bind_consumer(&queue, &source);
        let tracked mut share = budget.split_for(&session, 2);
        let tracked bound = session.mp_transfer_bound(&source, &head, &budget, startup@);
        assert(bound.available() == 1);
        let tracked mut view = startup;
        let tracked first;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&observer), Tracked(&mut share), Tracked(&mut view) => Tracked(first) }
        writer.offer(55u64)
    };
    proof_decl! {
        assert(sent.is_ok() && share.remaining() == 0);
        session.consumer_head_ready_monotonic(&head, first.started_at(), view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &first, 55u64, view@);
        assert(first.slot_position() == 0);
        ThreadView::join_contains(cv@, view@);
        view = cv.join(view);
        source.mp_attached_later(cv@, view@);
        session.visible_offer(&source, &first, 55u64, view@);
        let ghost before = source;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(Some(&first)) => (_, _, _) }
            source.peek()
        };
        proof! { assert(seen.is_some() && *seen->Some_0 == 55u64); }
    }
    proof_decl! {
        session.bind_same_consumer(&before, &source);
        assert(source.mp_held_peek() && source.mp_consumed() == 0);
        bound.after_mp_peek(&before, &source, view@);
        let tracked (destination, credits, obs, floor, init) = target.start_live_mp_bounded_with_handles(1, target_start, &reader);
        destination.bind_producer(&target, &sink);
        let ghost after_peek = view@;
        ThreadView::join_contains(view@, init@);
        view = view.join(init);
        source.mp_attached_later(after_peek, view@);
        destination.observer_ready_monotonic(&obs, init@, view@);
        destination.consumer_head_ready_monotonic(&floor, init@, view@);
        let ghost entry = view@;
        sink.shared_handle_has_no_mp_sink();
        sink.attach_mp_sink(destination, obs, credits, view@);
        let ghost initial = sink;
        let ghost held = source;
        let ghost trace;
        let tracked rcpts;
    }
    let moved = {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)), Tracked(None) => (_, Ghost(trace), _, Tracked(rcpts), _, _, _, _) }
        source.drain_to(&mut sink, u64::MAX)
    };
    proof! {
        let ghost items = Seq::new(moved as nat, |i: int| rcpts[i].item());
        mp_producer_transfer_published_views(initial, sink, items, trace, view@);
        if trace.refused.is_some() {
            assert(moved == 0);
            sink.mp_sink_session().consumer_head_ready_monotonic(&floor, entry, view@);
            sink.mp_sink_refusal_bound(create_open_invariant_credit(), &floor, view@);
            let ghost sample = sink.mp_sink_refusal().unwrap().full_observation().unwrap();
            assert(sample.0 <= 0 && sample.1 >= 0 && sample.0 - sample.1 == 2);
            assert(false);
        }
        assert(trace.refused.is_none());
        assert(moved == 1 && source.mp_consumed() == 1);
        session.bind_same_consumer(&held, &source);
        let tracked taken = rcpts.tracked_borrow(0);
        session.bind_dequeue(&source, taken);
        session.dequeued_matches_offer(create_open_invariant_credit(), taken, &first, 55u64);
        assert(sink.mp_sink_count() == 1);
        assert(sink.mp_sink_receipt_at(0).unwrap().item() == Some(55u64));
    }
}

/// Either the destination starts full or its first push fills it.
/// In both cases the second of two equal source items stays at position one.
#[verus_verify(spinoff_prover)]
fn a_full_destination_returns_the_refused_occurrence_to_the_source(partial: bool) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(2 < MAX_SIZE) by (compute);
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked source_start;
        let tracked source_cv;
        let tracked target_start;
        let tracked target_cv;
    }
    let (queue, producer, mut source) = {
        proof_with! { Ghost(false) => (_, Tracked(source_cv), Tracked(source_start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    let capacity = if partial { 2 } else { 1 };
    let (target, mut sink, mut reader) = {
        proof_with! { Ghost(false) => (_, Tracked(target_cv), Tracked(target_start), _) }
        MpscQueue::<u64>::bounded_with_handles(capacity)
    };
    proof_decl! {
        let tracked (dest, mut credits, observer, floor, mut view) =
            target.start_live_mp_bounded_with_handles(capacity as u64, target_start, &reader);
        dest.bind_producer(&target, &sink);
        dest.bind_consumer(&target, &reader);
        let ghost initial = view@;
        let tracked mut occupied;
    }
    let filled = {
        proof_with! { Tracked(&dest), Tracked(&observer), Tracked(&mut credits), Tracked(&mut view) => Tracked(occupied) }
        sink.offer(99u64)
    };
    proof_decl! {
        dest.consumer_head_ready_monotonic(&floor, initial, view@);
        if filled.is_err() {
            dest.offer_refusal_bound(create_open_invariant_credit(), &floor, &credits, &occupied, &observer, view@);
            assert(false);
        }
        dest.offer_position_budget_bound(create_open_invariant_credit(), &floor, &credits, &occupied, 99u64, view@);
        assert(occupied.slot_position() == 0);
        ThreadView::join_contains(target_cv@, view@);
        view = target_cv.join(view);
        reader.mp_attached_later(target_cv@, view@);
        dest.visible_offer(&reader, &occupied, 99u64, view@);
        let ghost before_reader = reader;
        let ghost observed = view@;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(Some(&occupied)) => (_, _, _) }
            reader.peek()
        };
        proof! { assert(seen.is_some() && *seen->Some_0 == 99u64); }
    }
    proof_decl! {
        dest.bind_same_consumer(&before_reader, &reader);
        assert(reader.mp_held_item().is_some() && reader.mp_consumed() == 0);
        let ghost held = view@;
        ThreadView::contains_trans(held, observed, occupied.completed_at());
        dest.observer_ready_monotonic(&observer, occupied.completed_at(), held);
        let tracked (session, mut budget, obs, head, mut src) = queue.start_live_mp_growing(0, source_start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &source);
        let ghost fresh = src@;
        let tracked first;
        let tracked second;
    }
    let a = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut src) => Tracked(first) }
        producer.offer(7u64)
    };
    let b = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut src) => Tracked(second) }
        producer.offer(7u64)
    };
    proof_decl! {
        assert(a.is_ok() && b.is_ok());
        ThreadView::contains_refl(first.completed_at());
        session.fifo_order_offer_offer(create_open_invariant_credit(), &first, 7u64, &second, 7u64);
        ThreadView::contains_trans(src@, first.completed_at(), fresh);
        session.consumer_head_ready_monotonic(&head, fresh, src@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &second, 7u64, src@);
        assert(first.slot_position() == 0 && second.slot_position() == 1);
        ThreadView::join_contains(source_cv@, src@);
        src = source_cv.join(src);
        source.mp_attached_later(source_cv@, src@);
        ThreadView::contains_trans(src@, second.completed_at(), first.completed_at());
        session.visible_offer(&source, &first, 7u64, src@);
        let ghost both = src@;
        let ghost original = source;
    }
    if !partial {
        proof_decl! { let tracked deq; }
        let removed = {
            proof_with! { Tracked(&mut src), Tracked(Some(&first)) => (_, _, Tracked(deq), _, _) }
            source.poll()
        };
        proof_decl! {
            assert(removed == Some(7u64) && deq.unwrap().position() == 0);
            session.bind_same_consumer(&original, &source);
            ThreadView::contains_trans(src@, both, second.completed_at());
            session.visible_offer(&source, &second, 7u64, src@);
            let ghost after = source;
            let ghost before_peek = src@;
        }
        let seen = {
            proof_with! { Tracked(&mut src), Tracked(Some(&second)) => (_, _, _) }
            source.peek()
        };
        proof! { assert(seen.is_some() && *seen->Some_0 == 7u64); }
        proof! {
            session.bind_same_consumer(&after, &source);
            assert(source.mp_consumed() == 1 && source.mp_held_peek());
            ThreadView::contains_trans(src@, before_peek, second.completed_at());
        }
    }
    proof_decl! {
        let tracked bound = session.mp_transfer_bound(&source, &head, &budget, second.completed_at());
        assert(bound.available() == capacity);
        ThreadView::join_contains(view@, src@);
        view = view.join(src);
        source.mp_attached_later(src@, view@);
        dest.observer_ready_monotonic(&observer, held, view@);
        sink.shared_handle_has_no_mp_sink();
        ThreadView::contains_trans(view@, held, occupied.completed_at());
        dest.consumer_head_ready_monotonic(&floor, occupied.completed_at(), view@);
        let tracked available = if partial { credits } else { credits.split_for(&dest, 2) };
        sink.attach_mp_sink(dest, observer, available, view@);
        let tracked mut prefix = MpPublications::empty();
        if partial {
            ThreadView::contains_trans(view@, src@, first.completed_at());
            session.visible_offer(&source, &first, 7u64, view@);
            prefix.include(create_open_invariant_credit(), &source, &first, view@);
        }
        ThreadView::contains_trans(view@, src@, second.completed_at());
        session.visible_offer(&source, &second, 7u64, view@);
        prefix.include(create_open_invariant_credit(), &source, &second, view@);
        let ghost original_sink = sink;
        let ghost before = source;
        let ghost start = view@;
        let tracked deqs;
        let ghost trace;
        let ghost inspections;
        let tracked rollback;
    }
    let moved = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&bound)), Tracked(Some(&prefix))
                => (_, Ghost(trace), Ghost(inspections), _, Tracked(deqs), _, Tracked(rollback), _, _)
        }
        source.drain_to_inspect(&mut sink, |_x: &u64| {}, u64::MAX)
    };
    proof_decl! {
        let ghost items = Seq::new(moved as nat, |i: int| deqs[i].item());
        mp_producer_transfer_published_views(original_sink, sink, items, trace, view@);
        if moved >= capacity as u64 {
            assert(moved == capacity as u64);
            if partial {
                sink.mp_sink_order(create_open_invariant_credit(), 0, 1, view@);
            }
            let tracked (destination, _, _, receipts) = sink.detach_mp_sink();
            let tracked candidate = receipts.tracked_borrow(0);
            destination.distinct_offer_positions(create_open_invariant_credit(), &mut occupied, 99u64, candidate, items[0]);
            let ghost last = moved - 1;
            destination.offer_behind_held_head(
                create_open_invariant_credit(), &reader, held, receipts.tracked_borrow(last), items[last],
            );
            assert(false);
        }
        assert(trace.refused.is_some());
        if partial {
            sink.mp_sink_session().consumer_head_ready_monotonic(&floor, start, view@);
            sink.mp_sink_refusal_bound(create_open_invariant_credit(), &floor, view@);
            assert(moved == 1);
            session.bind_same_consumer(&before, &source);
            let tracked accepted = deqs.tracked_borrow(0);
            session.bind_dequeue(&source, accepted);
            session.dequeued_matches_offer(create_open_invariant_credit(), accepted, &first, 7u64);
            let ghost prior = sink.mp_sink_receipt_at(0).unwrap();
            assert(sink.mp_sink_refusal().unwrap().started_at().contains(prior.completed_at()));
            assert(prior.item() == Some(7u64));
            assert(sink.mp_sink_refusal().unwrap().full_observation() == Some((4int, 0int)));
        } else {
            assert(moved == 0 && sink.mp_sink_budget() == 2);
        }
        let ghost refused = sink.mp_sink_refusal().unwrap();
        assert(!refused.accepted());
        assert(refused.started_at() == trace.refused.unwrap().1);
        assert(refused.started_at().contains(start));
        assert(refused.completed_at() == trace.refused.unwrap().2);
        assert(sink.mp_sink_session().refused_offer(&refused, &sink.mp_sink_observer()));
        assert(refused.full_observation().is_some());
        assert(sink.mp_sink_count() == moved);
        assert(source.mp_consumed() == 1 && inspections.inspected.len() == capacity);
        let tracked hit = rollback.tracked_unwrap();
        assert(hit.position() == Some(1int));
        session.acquired_offer(create_open_invariant_credit(), &before, &hit, &second, 7u64, start, view@);
        assert(hit.item() == Some(7u64) && trace.refused.unwrap().0 == 7u64);
        assert(inspections.inspected[0].1 == 7u64);
        hit.same_consumer(&before, &source, start, view@);
        let tracked front = hit.project(create_open_invariant_credit(), &source, start, view@);
        assert(trace.refused.unwrap().1.contains(front.completed_at()));
        session.bind_same_consumer(&before, &source);
        let tracked final_deq;
    }
    let retained = {
        proof_with! { Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(final_deq), _, _) }
        source.poll()
    };
    proof! {
        assert(retained == Some(7u64) && final_deq.unwrap().position() == 1);
        assert(source.mp_consumed() == 2);
    }
}

/// A publication after the size sample cannot extend the current visit.
/// The following visit can consume it even after the first visit stops.
#[verus_verify(spinoff_prover)]
fn a_sampled_visit_spends_only_its_original_budget() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let tracked first;
        let tracked second;
    }
    let a = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(first) }
        producer.offer(11)
    };
    let b = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(second) }
        producer.offer(22)
    };
    proof_decl! {
        assert(a.is_ok() && b.is_ok());
        ThreadView::contains_refl(first.completed_at());
        session.fifo_order_offer_offer(create_open_invariant_credit(), &first, 11u64, &second, 22u64);
        ThreadView::contains_trans(view@, first.completed_at(), fresh);
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &second, 22u64, view@);
        assert(first.slot_position() == 0 && second.slot_position() == 1);
        let ghost published = view@;
        ThreadView::join_contains(cv@, published);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        session.consumer_head_ready_monotonic(&head, published, view@);
        let ghost before = view@;
        let tracked available = session.size_after_offer(&consumer, &head, &budget, &second, 22u64, view@);
        let ghost sample;
    }
    let mut visit = {
        proof_with! { Tracked(&mut view), Tracked(Some(&available)) => Ghost(sample) }
        QueuedBatch::of(&consumer)
    };
    proof_decl! {
        assert(consumer.sampled_size(sample, before, view@));
        assert(sample.positions(available) && sample.in_range(available.count()));
        assert(visit.remaining() == 2);
        ThreadView::contains_trans(view@, before, published);
        ThreadView::contains_trans(view@, published, first.completed_at());
        session.visible_offer(&consumer, &first, 11u64, view@);
        let ghost begun = view@;
        let ghost c0 = consumer;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(Some(&first)) => (_, _, _, _) }
        visit.next(&mut consumer)
    };
    proof_decl! {
        assert(item == Some(11u64) && visit.remaining() == 1);
        session.bind_same_consumer(&c0, &consumer);
        ThreadView::contains_trans(view@, begun, published);
        session.observer_ready_monotonic(&obs, published, view@);
        session.consumer_head_ready_monotonic(&head, published, view@);
        let ghost in_visit = view@;
        let tracked third;
    }
    let c = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(third) }
        producer.offer(33)
    };
    proof_decl! {
        assert(c.is_ok());
        session.fifo_order_offer_offer(create_open_invariant_credit(), &second, 22u64, &third, 33u64);
        session.consumer_head_ready_monotonic(&head, in_visit, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &third, 33u64, view@);
        assert(third.slot_position() == 2);
        consumer.mp_attached_later(in_visit, view@);
        ThreadView::contains_trans(view@, in_visit, published);
        session.visible_offer(&consumer, &second, 22u64, view@);
        let ghost appended = view@;
        let ghost c1 = consumer;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(Some(&second)) => (_, _, _, _) }
        visit.next(&mut consumer)
    };
    proof_decl! {
        assert(item == Some(22u64) && visit.remaining() == 0);
        session.bind_same_consumer(&c1, &consumer);
        session.visible_offer(&consumer, &third, 33u64, view@);
        let ghost exhausted = view@;
        let ghost c2 = consumer;
    }
    let stopped = {
        proof_with! { Tracked(&mut view), Tracked(Some(&third)) => (_, _, _, _) }
        visit.next(&mut consumer)
    };
    proof_decl! {
        assert(stopped.is_none() && consumer.mp_consumed() == 2);
        session.bind_same_consumer(&c2, &consumer);
        ThreadView::contains_trans(view@, exhausted, appended);
        session.consumer_head_ready_monotonic(&head, appended, view@);
        let ghost again = view@;
        let tracked last = session.size_after_offer(&consumer, &head, &budget, &third, 33u64, view@);
    }
    let mut following = {
        proof_with! { Tracked(&mut view), Tracked(Some(&last)) => _ }
        QueuedBatch::of(&consumer)
    };
    proof_decl! {
        assert(following.remaining() == 1);
        ThreadView::contains_trans(view@, again, appended);
        session.visible_offer(&consumer, &third, 33u64, view@);
        let ghost c3 = consumer;
        let ghost resumed = view@;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(Some(&third)) => (_, _, _, _) }
        following.next(&mut consumer)
    };
    proof_decl! {
        assert(item == Some(33u64) && following.remaining() == 0);
        session.bind_same_consumer(&c3, &consumer);
        ThreadView::contains_trans(view@, resumed, appended);
        session.consumer_head_ready_monotonic(&head, appended, view@);
        let ghost drained = view@;
        let tracked empty = session.size_after_offer(&consumer, &head, &budget, &third, 33u64, view@);
    }
    let mut zero = {
        proof_with! { Tracked(&mut view), Tracked(Some(&empty)) => _ }
        QueuedBatch::of(&consumer)
    };
    proof_decl! {
        assert(zero.remaining() == 0);
        ThreadView::contains_trans(view@, drained, appended);
        session.observer_ready_monotonic(&obs, appended, view@);
        let ghost before_late = view@;
        let tracked late;
    }
    let d = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(late) }
        producer.offer(44)
    };
    proof_decl! {
        assert(d.is_ok());
        consumer.mp_attached_later(before_late, view@);
        ThreadView::contains_refl(view@);
        session.visible_offer(&consumer, &late, 44u64, view@);
    }
    let still_empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&late)) => (_, _, _, _) }
        zero.next(&mut consumer)
    };
    proof! {
        assert(still_empty.is_none() && consumer.mp_consumed() == 3 && zero.remaining() == 0);
    }
}

#[verus_verify(spinoff_prover)]
fn bounded_size_counts_a_publication_before_the_first_consumer_operation() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(1 < MAX_SIZE) by (compute);
        let tracked cv;
        let tracked start;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::bounded_with_handles(1)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) =
            queue.start_live_mp_bounded_with_handles(1, start, &consumer);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost initial = view@;
        let tracked fresh = session.initial_size(&queue, &head, &budget, initial);
        let ghost first;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&fresh)) => Ghost(first) }
        queue.is_empty()
    };
    proof_decl! {
        assert(empty && first.count() == 0);
        session.observer_ready_monotonic(&obs, initial, view@);
        session.consumer_head_ready_monotonic(&head, initial, view@);
        let ghost before = view@;
        let tracked offer;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(offer) }
        producer.offer(13)
    };
    proof_decl! {
        session.consumer_head_ready_monotonic(&head, before, view@);
        if sent.is_err() {
            session.offer_refusal_bound(create_open_invariant_credit(), &head, &budget, &offer, &obs, view@);
            assert(false);
        }
        assert(sent.is_ok());
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &offer, 13u64, view@);
        assert(offer.slot_position() == 0);
        let ghost published = view@;
        ThreadView::join_contains(cv@, view@);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        session.consumer_head_ready_monotonic(&head, published, view@);
        let ghost before_size = view@;
        let tracked available = session.size_after_offer(&consumer, &head, &budget, &offer, 13u64, view@);
        let ghost sample;
    }
    let measured = {
        proof_with! { Tracked(&mut view), Tracked(Some(&available)) => Ghost(sample) }
        consumer.size_long()
    };
    proof_decl! {
        assert(measured == 1 && sample.count() == 1);
        assert(sample.positions(available) && sample.in_range(available.count()));
        assert(available.head_ticket() == 0 && available.tail_ticket() == 1);
        assert(sample.is_bounded() && sample.window() == 2);
        assert(sample.head_word() == 0 && sample.tail_word() == 2);
        assert(consumer.sampled_size(sample, before_size, view@));
        ThreadView::contains_trans(view@, before_size, published);
        session.visible_offer(&consumer, &offer, 13u64, view@);
        let ghost original = consumer;
        let ghost visible = view@;
        let tracked observed;
    }
    let item = {
        proof_with! { Tracked(&mut view), Tracked(Some(&offer)) => (_, _, _, Tracked(observed), _) }
        consumer.poll()
    };
    proof_decl! {
        assert(item == Some(13u64));
        let tracked progress = observed.tracked_unwrap();
        session.bind_same_consumer(&original, &consumer);
        session.bind_head_observation(&consumer, &progress);
        ThreadView::contains_trans(view@, visible, published);
        session.consumer_head_ready_monotonic(&head, published, view@);
        ThreadView::contains_refl(view@);
        let tracked end = session.emptied_after_offer(&queue, &head, &budget, &offer, 13u64, &progress, view@);
        let ghost final_size;
    }
    let rest = {
        proof_with! { Tracked(&mut view), Tracked(Some(&end)) => Ghost(final_size) }
        queue.size_long()
    };
    proof! { assert(rest == 0 && final_size.count() == 0); }
}

/// A peer reserves one slot after the consumer is borrowed. A later
/// fill must leave that position to the peer and pay for its own slot.
#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() == 3)]
fn a_peer_reservation_reduces_the_bounded_prefix_without_spending_our_credits(
    batch: &mut Vec<u64>,
) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(2 < MAX_SIZE) by (compute);
        let tracked start;
        let tracked checkout;
        let ghost input = batch@;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(true) => (_, _, Tracked(start), Tracked(checkout)) }
        MpmcQueue::<u64>::bounded_with_handles(2)
    };
    let peer = producer.clone();
    proof_decl! {
        let tracked (session, mut budget, obs, head, startup) =
            queue.start_live_mp_bounded_with_handles(2, start, &consumer);
        session.bind_producer(&queue, &producer);
        session.bind_cloned_producer(&producer, &peer);
        let tracked right = checkout.tracked_borrow();
        let tracked free = right.borrow_view();
        ThreadView::join_contains(startup@, free@);
        let tracked mut view = startup.join(free);
        session.observer_ready_monotonic(&obs, startup@, view@);
        session.consumer_head_ready_monotonic(&head, startup@, view@);
        let ghost ready = view@;
        let tracked held = session.reserve_fill_head(&queue, &producer, &consumer, right, view@);
        assert(held.needed(obs.floor()) == 4);
        let tracked offered;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(offered) }
        peer.offer(11u64)
    };
    proof_decl! {
        session.consumer_head_ready_monotonic(&head, ready, view@);
        if sent.is_err() {
            session.offer_refusal_bound(create_open_invariant_credit(), &head, &budget, &offered, &obs, view@);
            assert(false);
        }
        assert(sent.is_ok());
        session.fill_window_later(&producer, &held, ready, view@);
        let tracked mut ours = budget.split_for(&session, 4);
        let ghost prior = view@;
        ThreadView::contains_refl(prior);
        let tracked fill;
    }
    let moved = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut ours), Tracked(&mut view), Tracked(Some(&held)), Tracked(None) => Tracked(fill) }
        producer.fill(batch)
    };
    proof! {
        session.consumer_head_ready_monotonic(&head, prior, view@);
        let ghost leftover = ours.remaining();
        budget.join_for(&session, ours);
        if moved < 3 {
            session.fill_refusal_bound(create_open_invariant_credit(), &head, &budget, &fill, &obs, view@);
            assert(moved > 0);
        }
        session.fifo_order_offer_fill(create_open_invariant_credit(), &offered, 11u64, &fill, moved as nat);
        assert(fill.slot_position(0) > offered.slot_position());
        if moved > 1 {
            assert(fill.slot_position(0) < fill.slot_position(moved as int - 1));
            assert(false);
        }
        assert(moved == 1 && fill.slot_position(0) == 1);
        assert(leftover == 2 && batch@ == input.skip(1));
        assert(fill.full_observation().is_some());
    }
}

/// A held front leaves exactly one slot for a fill, even when the ring has padding.
#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() == 3)]
fn a_bounded_queue_preserves_the_unaccepted_suffix_and_delivers_each_publication(
    batch: &mut Vec<u64>,
    discard: bool,
) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(2 < MAX_SIZE) by (compute);
        let tracked cv;
        let tracked start;
        let ghost input = batch@;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, mut head, startup) =
            queue.start_live_mp_bounded_with_handles(2, start, &consumer);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        assert(session.uses_fixed_storage());
        let tracked mut view = startup;
        let ghost initial = view@;
        let tracked zero;
    }
    let mut empty = Vec::<u64>::new();
    let none = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view), Tracked(None), Tracked(None) => Tracked(zero) }
        producer.fill(&mut empty)
    };
    proof_decl! {
        assert(none == 0 && zero.full_observation().is_none());
        session.consumer_head_ready_monotonic(&head, initial, view@);
        let ghost fresh = view@;
        let tracked offer;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(offer) }
        producer.offer(11u64)
    };
    proof_decl! {
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        if sent.is_err() {
            session.offer_refusal_bound(create_open_invariant_credit(), &head, &budget, &offer, &obs, view@);
            assert(false);
        }
        assert(sent.is_ok());
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &offer, 11u64, view@);
        assert(offer.slot_position() == 0);
        session.bounded_offer_storage(create_open_invariant_credit(), &offer, 11u64);
        assert(session.uses_fixed_storage() && offer.generation() == session.initial_generation());
        let ghost published = view@;
        ThreadView::join_contains(cv@, view@);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        session.visible_offer(&consumer, &offer, 11u64, view@);
        let ghost first = consumer;
        let ghost before = view@;
    }
    {
        let peeked = {
            proof_with! { Tracked(&mut view), Tracked(Some(&offer)) => (_, _, _) }
            consumer.peek()
        };
        proof! {
            assert(peeked.is_some() && *peeked->Some_0 == 11u64);
            assert(consumer.mp_held_item() == Some(11u64) && consumer.mp_consumed() == 0);
        }
    }
    proof_decl! {
        session.bind_same_consumer(&first, &consumer);
        ThreadView::contains_trans(view@, before, published);
        session.consumer_head_ready_monotonic(&head, published, view@);
        session.observer_ready_monotonic(&obs, published, view@);
        let ghost held = view@;
        consumer.same_handle_preserves_consumer(&first, &queue);
        let tracked entire = session.hold_fill_head(&queue, &producer, &consumer, view@);
        let tracked room = session.fill_after_offer(&producer, entire, &offer, 11u64, view@);
        assert(room.needed(obs.floor()) == 2);
        let tracked mut part = budget.split_for(&session, 2);
        let tracked fill;
    }
    let moved = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut part), Tracked(&mut view), Tracked(Some(&room)), Tracked(None) => Tracked(fill) }
        producer.fill(batch)
    };
    proof_decl! {
        budget.join_for(&session, part);
        session.consumer_head_ready_monotonic(&head, held, view@);
        if moved < 3 {
            session.fill_refusal_bound(create_open_invariant_credit(), &head, &budget, &fill, &obs, view@);
            assert(moved > 0);
        }
        assert(moved > 0);
        session.fill_behind_held_head(create_open_invariant_credit(), &consumer, held, &fill, moved as nat);
        let ghost last = moved - 1;
        session.fifo_order_offer_fill(create_open_invariant_credit(), &offer, 11u64, &fill, moved as nat);
        assert(fill.slot_position(0) > offer.slot_position());
        if moved > 1 {
            assert(fill.slot_position(0) < fill.slot_position(last));
            assert(false);
        }
        assert(moved == 1 && fill.slot_position(0) == 1);
        assert(batch@ == input.skip(1));
        assert(fill.full_observation() == Some((4int, 0int)));
        session.fill_publication(&fill, 0, input[0]);
        session.bounded_fill_storage(create_open_invariant_credit(), &fill, 0, input[0]);
        assert(fill.generation_at(0) == offer.generation());
        assert(fill.publication_at(0).contains(held));
        let ghost filled = view@;
        session.fill_window_later(&producer, &room, held, view@);
        ThreadView::contains_refl(filled);
        let tracked full = session.fill_after_fill(&producer, room, &fill, 1, view@);
        assert(full.needed(obs.floor()) == 0);
        let tracked mut no_room = budget.split_for(&session, 0);
        let tracked stop;
    }
    let blocked = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut no_room), Tracked(&mut view), Tracked(Some(&full)), Tracked(None) => Tracked(stop) }
        producer.fill(batch)
    };
    proof_decl! {
        assert(blocked == 0 && stop.full_observation().is_some());
        assert(batch@ == input.skip(1) && no_room.remaining() == 0);
        budget.join_for(&session, no_room);
        ThreadView::contains_trans(view@, filled, held);
        session.consumer_head_ready_monotonic(&head, filled, view@);
        ThreadView::contains_trans(view@, filled, fill.publication_at(0));
        let ghost filled = view@;
        let tracked mut grant = if discard {
            budget.split_for(&session, 2)
        } else {
            session.use_per_reservation_limits(create_open_invariant_credit(), &mut head, view@);
            session.prepare_offer(create_open_invariant_credit(), &head)
        };
        let tracked refused;
    }
    let back = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut grant), Tracked(&mut view) => Tracked(refused) }
        producer.offer(33u64)
    };
    proof_decl! {
        if back.is_ok() {
            session.offer_behind_held_head(create_open_invariant_credit(), &consumer, held, &refused, 33u64);
            ThreadView::contains_refl(filled);
            session.fifo_order_fill_offer(create_open_invariant_credit(), &fill, moved as nat, &refused, 33u64);
            assert(false);
        }
        assert(back == Err(33u64));
        assert(session.uses_fixed_storage());
        let ghost (tail, observed_head) = refused.full_observation().unwrap();
        assert(tail - observed_head == 4 && grant.remaining() == 2);
        if discard {
            budget.join_for(&session, grant);
            session.consumer_head_ready_monotonic(&head, filled, view@);
            session.offer_refusal_bound(create_open_invariant_credit(), &head, &budget, &refused, &obs, view@);
        } else {
            assert(session.per_reservation(&head));
            session.offer_refusal_behind_held_head(
                create_open_invariant_credit(), &consumer, held, &refused, &obs,
            );
        }
        assert(refused.full_observation() == Some((4int, 0int)));
        ThreadView::contains_trans(view@, filled, held);
        ThreadView::contains_trans(view@, held, published);
        consumer.mp_attached_later(held, view@);
        session.visible_offer(&consumer, &offer, 11u64, view@);
        let ghost full = consumer;
        let ghost before_take = view@;
        let tracked dequeue;
    }
    if discard {
        proof_decl! {
            ThreadView::contains_trans(view@, filled, fill.publication_at(0));
            let tracked mut known = MpPublications::empty();
            known.include(create_open_invariant_credit(), &consumer, &offer, view@);
            known.include_fill(create_open_invariant_credit(), &session, &consumer, &fill, 0, input[0], view@);
            assert(known.visible(&consumer, 0, view@) && known.visible(&consumer, 1, view@));
            let tracked cleared;
        }
        {
            proof_with! { Tracked(&mut view), Tracked(Some(&known)) => Tracked(cleared) }
            consumer.clear();
        }
        proof! {
            session.bind_same_consumer(&full, &consumer);
            let tracked release = cleared.head.tracked_borrow();
            session.bind_head_observation(&consumer, release);
            session.head_position_budget_bound(
                create_open_invariant_credit(), &head, &budget, release, before_take,
            );
            assert(cleared.count == 2 && consumer.mp_consumed() == 2);
            assert(!consumer.mp_held_peek() && consumer.mp_held_item().is_none());
            assert(cleared.vacant.unwrap().unavailable() && cleared.vacant.unwrap().position() == Some(2int));
            assert(release.position() == 4 && release.prior_position() == Some(0int));
            let tracked first = cleared.multi.tracked_borrow(0);
            let tracked second = cleared.multi.tracked_borrow(1);
            session.bind_dequeue(&consumer, first);
            session.bind_dequeue(&consumer, second);
            session.dequeued_matches_offer(create_open_invariant_credit(), first, &offer, 11u64);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), second, &fill, 0, input[0]);
            assert(first.generation() == session.initial_generation());
            assert(second.generation() == session.initial_generation());
            assert(first.position() == 0 && first.item() == 11u64);
            assert(second.position() == 1 && second.item() == input[0]);
            assert(view@.contains(first.published_view()) && view@.contains(second.published_view()));
        }
        return;
    }
    let polled = {
        proof_with! { Tracked(&mut view), Tracked(Some(&offer)) => (_, _, Tracked(dequeue), _, _) }
        consumer.poll()
    };
    proof_decl! {
        assert(polled == Some(11u64) && dequeue.unwrap().position() == 0);
        assert(consumer.mp_consumed() == 1);
        session.bind_same_consumer(&full, &consumer);
        ThreadView::contains_trans(view@, before_take, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(0));
        let tracked mut pubs = MpPublications::empty();
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &fill, 0, input[0], view@);
        let ghost one_left = consumer;
        let ghost trace;
        let tracked receipts;
        let tracked miss;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&pubs)) => (_, Ghost(trace), _, Tracked(receipts), _, Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, 1)
    };
    proof! {
        assert(count == 1 && miss.is_none() && consumer.mp_consumed() == 2);
        session.bind_same_consumer(&one_left, &consumer);
        let tracked last = receipts.tracked_borrow(0);
        session.bind_dequeue(&consumer, last);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), last, &fill, 0, input[0]);
        assert(last.generation() == session.initial_generation());
        assert(last.position() == 1 && trace.deliveries[0].1 == input[0]);
        assert(view@.contains(last.published_view()) && last.published_view() == fill.publication_at(0));
    }
}

#[verus_verify(spinoff_prover)]
fn a_predicate_cannot_stop_on_an_empty_queue() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, budget, _obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost before = view@;
        let ghost stopped;
        let tracked miss;
        let tracked hit;
        let tracked next;
        let tracked deqs;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(None)
                => (_, Tracked(deqs), _, _, Ghost(stopped), Tracked(next), Tracked(miss), Tracked(hit))
        }
        consumer.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |_x: &u64| -> (stop: bool) ensures stop { true } },
            1,
        )
    };
    proof! {
        if count > 0 {
            assert(deqs[0].position() == 0);
            assert(false);
        }
        if stopped.is_some() {
            session.read_position_budget_bound(
                create_open_invariant_credit(), &consumer, &head, &budget, hit.tracked_borrow(), before, view@,
            );
            assert(false);
        }
        assert(count == 0 && stopped.is_none() && hit.is_none());
        assert(next.unwrap().published() == 0 && miss.unwrap().position() == Some(0int));
    }
}

#[verus_verify(spinoff_prover)]
fn a_consumer_reuses_the_release_acquired_by_peek_without_the_offer() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, _head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => _ }
        producer.offer(29u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost before = view@;
        let tracked after;
        let tracked peek;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(None)
                => (_, Tracked(after), Tracked(peek))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    if seen.is_some() {
        proof_decl! {
            let tracked front = peek.project(create_open_invariant_credit(), &consumer, before, view@);
            assert(front.slot_position() == after.unwrap().published());
            let tracked mut pubs = MpPublications::empty();
            pubs.include(create_open_invariant_credit(), &consumer, &front, view@);
            assert(pubs.visible(&consumer, front.slot_position(), view@));
            assert(pubs.item(front.slot_position()) == seen);
            let tracked deq;
            let tracked next;
        }
        let taken = {
            proof_with! {
                Tracked(&mut view), Tracked(None), Tracked(after), Tracked(Some(&front))
                    => (_, Tracked(deq), _, Tracked(next), _)
            }
            consumer.poll()
        };
        proof! {
            assert(taken == seen && taken.is_some());
            assert(deq.unwrap().position() == front.slot_position());
            assert(next.unwrap().published() == front.slot_position() + 1);
        }
    }
}

/// One publication remains at the front across peek and is removed exactly once.
#[verus_verify(spinoff_prover)]
fn a_peek_and_two_polls_deliver_a_single_publication_once() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let tracked receipt;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(receipt) }
        producer.offer(11u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &receipt, 11u64, view@);
        assert(receipt.slot_position() == 0);
        ThreadView::contains_refl(view@);
        session.visible_offer(&consumer, &receipt, 11u64, view@);
        let ghost published = view@;
        let tracked after_peek;
        let tracked read;
    }
    let first = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(&receipt))
                => (_, Tracked(after_peek), Tracked(read))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    proof_decl! {
        assert(first == Some(11u64) && after_peek.unwrap().published() == 0);
        session.visible_offer(&consumer, &receipt, 11u64, view@);
        session.acquired_offer(
            create_open_invariant_credit(), &consumer, &read, &receipt, 11u64, published, view@,
        );
        assert(view@.contains(receipt.completed_at()) && view@.contains(receipt.started_at()));
        let tracked from_peek = read.project(create_open_invariant_credit(), &consumer, published, view@);
        assert(from_peek.slot_position() == 0 && from_peek.item() == Some(11u64));
        let ghost peeked = view@;
        let tracked after_take;
        let tracked observed_head;
        let tracked removed;
    }
    let taken = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(after_peek), Tracked(Some(&from_peek))
                => (_, Tracked(removed), Tracked(observed_head), Tracked(after_take), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(taken == Some(11u64) && removed.unwrap().position() == 0);
        assert(after_take.unwrap().published() == 1);
        let tracked deq = removed.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq, &receipt, 11u64);
        assert(view@.contains(deq.published_view()) && deq.published_view() == receipt.completed_at());
        ThreadView::contains_trans(view@, peeked, published);
        session.consumer_head_ready_monotonic(&head, published, view@);
        let ghost at_end = view@;
        let tracked progress = observed_head.tracked_unwrap();
        session.bind_head_observation(&consumer, &progress);
        let tracked zero = session.emptied_after_offer(&queue, &head, &budget, &receipt, 11u64, &progress, view@);
        let ghost observed;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&zero)) => Ghost(observed) }
        queue.is_empty()
    };
    proof_decl! {
        assert(empty && observed.count() == 0);
        assert(observed.head_word() == 2 && observed.tail_word() == 2);
        session.consumer_head_ready_monotonic(&head, at_end, view@);
        let ghost emptied = view@;
        let tracked observation;
        let tracked final_idle;
        let tracked last;
    }
    let again = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(after_take), Tracked(None)
                => (_, _, Tracked(observation), Tracked(final_idle), Tracked(last))
        }
        consumer.poll()
    };
    proof! {
        if again.is_some() {
            let tracked head_read = observation.tracked_unwrap();
            session.bind_head_observation(&consumer, &head_read);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &head_read, emptied);
            assert(false);
        }
        assert(again.is_none() && final_idle.unwrap().published() == 1);
        assert(last.unavailable() && last.position() == Some(1int));
    }
}

/// A single fixed publication survives any number of later reservations.
/// The producer has no prepaid units and retains no bound on peer traffic.
#[verus_verify(spinoff_prover)]
fn a_growing_fill_reserves_each_prefix_and_preserves_the_previous_front(batch: &mut Vec<u64>) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, mut head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        assert(session.window() == 2);
        let ghost initial = view@;
        let tracked front;
    }
    let sent = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(front)
        }
        producer.offer(7u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        session.consumer_head_ready_monotonic(&head, initial, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &front, 7u64, view@);
        assert(front.slot_position() == 0);
        session.use_per_reservation_limits(create_open_invariant_credit(), &mut head, view@);
        assert(!session.consumer_head_ready(&head, view@));
        let tracked mut empty = budget.split_for(&session, 0);
        let ghost input = batch@;
        ThreadView::contains_refl(view@);
        let tracked fill;
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut empty), Tracked(&mut view),
            Tracked(None), Tracked(Some(&head)) => Tracked(fill)
        }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == input.len() && batch@.len() == 0);
        assert(empty.remaining() == 0 && fill.full_observation().is_none());
        if moved > 0 {
            session.fifo_order_offer_fill(create_open_invariant_credit(), &front, 7u64, &fill, moved as nat);
            assert(fill.slot_position(0) > front.slot_position());
        }
        assert forall |i: int| 0 <= i < moved implies
            #[trigger] session.published_fill_at(&fill, i, input[i]) && fill.slot_position(i) > 0 by {
            if i > 0 {
                assert(fill.slot_position(0) < fill.slot_position(i));
            }
        };
        let ghost filled = view@;
        ThreadView::join_contains(cv@, filled);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        ThreadView::contains_trans(view@, filled, front.completed_at());
        session.visible_offer(&consumer, &front, 7u64, view@);
        let tracked removed;
    }
    let first = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(removed), _, _)
        }
        consumer.poll()
    };
    proof! {
        assert(first == Some(7u64) && removed.unwrap().position() == 0);
        assert(consumer.mp_consumed() == 1);
    }
}

/// The public call has no length precondition even for zero-sized items.
/// Its result describes normal return under the per-observation limits.
/// Reaching that return may require the consumer to make progress.
#[verus_verify(spinoff_prover)]
fn a_growing_fill_has_no_prepaid_length_limit_for_zero_sized_items(batch: &mut Vec<()>) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let ghost input = batch@;
    }
    let queue = {
        proof_with! { Ghost(false) => (Tracked(start), _) }
        MpmcQueue::<()>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        assert(queue.shared_consumption());
        let tracked (session, mut budget, obs, mut head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        session.use_per_reservation_limits(create_open_invariant_credit(), &mut head, view@);
        let tracked mut empty = budget.split_for(&session, 0);
        let tracked fill;
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut empty), Tracked(&mut view),
            Tracked(None), Tracked(Some(&head)) => Tracked(fill)
        }
        producer.fill(batch)
    };
    proof! {
        assert(moved == input.len() && batch@.len() == 0);
        assert(fill.count() == moved && empty.remaining() == 0);
        if moved > 1 {
            assert(fill.slot_position(0) < fill.slot_position(moved - 1));
            assert(session.published_fill_at(&fill, moved - 1, input[moved - 1]));
            assert(input[moved - 1] == ());
            assert(session.published_fill_at(&fill, moved - 1, ()));
        }
    }
}

/// The proof retains no borrow of the consumer and prepays no input.
#[verus_verify(spinoff_prover)]
fn a_bounded_fill_reports_the_observed_limit_and_the_exact_suffix(batch: &mut Vec<u64>) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(2 < MAX_SIZE) by (compute);
        let tracked start;
        let ghost input = batch@;
    }
    let (queue, producer, consumer) = {
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
        MpscQueue::<u64>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, mut head, mut view) =
            queue.start_live_mp_bounded_with_handles(2, start, &consumer);
        session.bind_producer(&queue, &producer);
        session.use_per_reservation_limits(create_open_invariant_credit(), &mut head, view@);
        let tracked mut empty = budget.split_for(&session, 0);
        let tracked fill;
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut empty), Tracked(&mut view),
            Tracked(None), Tracked(Some(&head)) => Tracked(fill)
        }
        producer.fill(batch)
    };
    proof! {
        assert(empty.remaining() == 0);
        assert(batch@ == input.skip(moved as int));
        assert forall |i: int| 0 <= i < moved implies
            #[trigger] session.published_fill_at(&fill, i, input[i]) by {};
        if moved < input.len() {
            let (tail, before) = fill.full_observation().unwrap();
            assert(tail - before == session.window());
        } else {
            assert(fill.full_observation().is_none());
        }
    }
}

#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() == 3)]
fn a_multi_consumer_peeks_then_polls_each_fill_position(batch: &mut Vec<u64>) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let ghost input = batch@;
        let tracked fill;
    }
    let moved = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view), Tracked(None), Tracked(None) => Tracked(fill) }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == 3 && batch@.len() == 0);
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.fill_position_budget_bound(create_open_invariant_credit(), &head, &budget, &fill, 3, view@);
        assert(fill.slot_position(2) <= 2);
        assert(0 <= fill.slot_position(0));
        assert(fill.slot_position(0) < fill.slot_position(1));
        assert(fill.slot_position(1) < fill.slot_position(2));
        assert(fill.slot_position(0) == 0 && fill.slot_position(1) == 1 && fill.slot_position(2) == 2);
        session.fill_publication(&fill, 0, input[0]);
        session.fill_publication(&fill, 1, input[1]);
        session.fill_publication(&fill, 2, input[2]);
        let ghost filled = view@;
        let tracked front = session.project_fill(create_open_invariant_credit(), &fill, 0, input[0]);
        assert(!session.published_offer(&front, input[0]));
        assert(!session.projects_fill(&front, &fill, 1, input[1]));
        session.visible_fill(&consumer, &front, &fill, 0, input[0], view@);
        let tracked peek;
        let tracked after_peek;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(&front))
                => (_, Tracked(after_peek), Tracked(peek))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    proof_decl! {
        assert(seen == Some(input[0]) && after_peek.unwrap().published() == 0);
        session.acquired_fill_at(
            create_open_invariant_credit(), &consumer, &peek, &fill, 0, input[0], filled, view@,
        );
        assert(view@.contains(fill.publication_at(0)) && view@.contains(fill.started_at()));
        session.visible_fill(&consumer, &front, &fill, 0, input[0], view@);
        let ghost prior0 = view@;
        let tracked taken0;
        let tracked next0;
    }
    let one = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(after_peek), Tracked(Some(&front))
                => (_, Tracked(taken0), _, Tracked(next0), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(next0.unwrap().published() == 1);
        assert(taken0.unwrap().position() == 0);
        let tracked deq = taken0.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 0, input[0]);
        assert(one == Some(input[0]) && deq.position() == 0);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(0));
        ThreadView::contains_trans(view@, prior0, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(1));
        let tracked second = session.project_fill(create_open_invariant_credit(), &fill, 1, input[1]);
        session.visible_fill(&consumer, &second, &fill, 1, input[1], view@);
        let ghost prior1 = view@;
        let tracked taken1;
        let tracked next1;
    }
    let two = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(next0), Tracked(Some(&second))
                => (_, Tracked(taken1), _, Tracked(next1), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(next1.unwrap().published() == 2);
        assert(taken1.unwrap().position() == 1);
        let tracked deq = taken1.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 1, input[1]);
        assert(two == Some(input[1]) && deq.position() == 1);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(1));
        ThreadView::contains_trans(view@, prior1, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(2));
        let tracked third = session.project_fill(create_open_invariant_credit(), &fill, 2, input[2]);
        session.visible_fill(&consumer, &third, &fill, 2, input[2], view@);
        let tracked taken2;
        let tracked next2;
        let ghost before_last = view@;
    }
    let three = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(next1), Tracked(Some(&third))
                => (_, Tracked(taken2), _, Tracked(next2), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(next2.unwrap().published() == 3);
        assert(taken2.unwrap().position() == 2);
        let tracked deq = taken2.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 2, input[2]);
        assert(three == Some(input[2]) && deq.position() == 2);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(2));
        ThreadView::contains_trans(view@, before_last, filled);
        let ghost taken = view@;
        let tracked free = next2.tracked_borrow().borrow_view();
        ThreadView::join_contains(taken, free@);
        view = view.join(free);
        let ghost drained = view@;
        ThreadView::contains_trans(drained, taken, filled);
        session.consumer_head_ready_monotonic(&head, filled, drained);
        let tracked at_end = session.reserved_size_after_fill(&consumer, next2.tracked_borrow(), &head, &budget, &fill, 3, drained);
        let ghost sample;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&at_end)) => Ghost(sample) }
        consumer.is_empty()
    };
    proof! {
        assert(empty && sample.count() == 0);
        assert(consumer.sampled_size(sample, drained, view@));
    }
}

#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() == 3)]
fn a_single_consumer_peeks_then_polls_each_fill_position(batch: &mut Vec<u64>) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let ghost input = batch@;
        let tracked fill;
    }
    let moved = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view), Tracked(None), Tracked(None) => Tracked(fill) }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == 3 && batch@.len() == 0);
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.fill_position_budget_bound(create_open_invariant_credit(), &head, &budget, &fill, 3, view@);
        assert(fill.slot_position(2) <= 2);
        assert(0 <= fill.slot_position(0));
        assert(fill.slot_position(0) < fill.slot_position(1));
        assert(fill.slot_position(1) < fill.slot_position(2));
        assert(fill.slot_position(0) == 0 && fill.slot_position(1) == 1 && fill.slot_position(2) == 2);
        session.fill_publication(&fill, 0, input[0]);
        session.fill_publication(&fill, 1, input[1]);
        session.fill_publication(&fill, 2, input[2]);
        let ghost filled = view@;
        ThreadView::join_contains(cv@, view@);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        ThreadView::contains_trans(view@, filled, fill.publication_at(0));
        let ghost before = view@;
        let ghost first = consumer;
        let tracked front = session.project_fill(create_open_invariant_credit(), &fill, 0, input[0]);
        assert(!session.published_offer(&front, input[0]));
        assert(!session.projects_fill(&front, &fill, 1, input[1]));
        session.visible_fill(&consumer, &front, &fill, 0, input[0], view@);
        let tracked peek;
    }
    {
        let seen = {
            proof_with! { Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(peek)) }
            consumer.peek()
        };
        proof! {
            assert(seen.is_some() && *seen->Some_0 == input[0] && consumer.mp_consumed() == 0);
            session.acquired_fill_at(
                create_open_invariant_credit(), &first, peek.tracked_borrow(), &fill, 0, input[0], before, view@,
            );
            assert(view@.contains(fill.publication_at(0)) && view@.contains(fill.started_at()));
        }
    }
    proof_decl! {
        session.bind_same_consumer(&first, &consumer);
        ThreadView::contains_trans(view@, before, filled);
        let tracked seen_front = peek.tracked_unwrap();
        seen_front.same_consumer(&first, &consumer, before, view@);
        let tracked from_peek = seen_front.project(create_open_invariant_credit(), &consumer, before, view@);
        assert(from_peek.slot_position() == 0 && from_peek.item() == Some(input[0]));
        ThreadView::contains_trans(view@, before, filled);
        session.consumer_head_ready_monotonic(&head, filled, view@);
        let ghost reading = view@;
        let tracked idle = session.size_after_fill(&consumer, &head, &budget, &fill, 3, reading);
        let ghost observation;
    }
    let count = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => Ghost(observation) }
        consumer.size_long()
    };
    proof_decl! {
        assert(count == 3 && observation.count() == 3);
        assert(consumer.sampled_size(observation, reading, view@));
        from_peek.visible_later(&consumer, reading, view@);
        ThreadView::contains_trans(view@, reading, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(0));
        session.visible_fill(&consumer, &front, &fill, 0, input[0], view@);
        let ghost prior0 = view@;
        let tracked taken0;
        let ghost old0 = consumer;
    }
    let one = {
        proof_with! { Tracked(&mut view), Tracked(Some(&from_peek)) => (_, _, Tracked(taken0), _, _) }
        consumer.poll()
    };
    proof_decl! {
        assert(consumer.mp_consumed() == 1 && taken0.unwrap().position() == 0);
        session.bind_same_consumer(&old0, &consumer);
        let tracked deq = taken0.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 0, input[0]);
        assert(one == Some(input[0]) && deq.position() == 0);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(0));
        ThreadView::contains_trans(view@, prior0, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(1));
        let tracked second = session.project_fill(create_open_invariant_credit(), &fill, 1, input[1]);
        session.visible_fill(&consumer, &second, &fill, 1, input[1], view@);
        let ghost prior1 = view@;
        let tracked taken1;
        let ghost old1 = consumer;
    }
    let two = {
        proof_with! { Tracked(&mut view), Tracked(Some(&second)) => (_, _, Tracked(taken1), _, _) }
        consumer.poll()
    };
    proof_decl! {
        assert(consumer.mp_consumed() == 2 && taken1.unwrap().position() == 1);
        session.bind_same_consumer(&old1, &consumer);
        let tracked deq = taken1.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 1, input[1]);
        assert(two == Some(input[1]) && deq.position() == 1);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(1));
        ThreadView::contains_trans(view@, prior1, filled);
        ThreadView::contains_trans(view@, filled, fill.publication_at(2));
        let tracked third = session.project_fill(create_open_invariant_credit(), &fill, 2, input[2]);
        session.visible_fill(&consumer, &third, &fill, 2, input[2], view@);
        let tracked taken2;
        let ghost before_last = view@;
        let ghost old2 = consumer;
    }
    let three = {
        proof_with! { Tracked(&mut view), Tracked(Some(&third)) => (_, _, Tracked(taken2), _, _) }
        consumer.poll()
    };
    proof_decl! {
        assert(consumer.mp_consumed() == 3 && taken2.unwrap().position() == 2);
        session.bind_same_consumer(&old2, &consumer);
        let tracked deq = taken2.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), &deq, &fill, 2, input[2]);
        assert(three == Some(input[2]) && deq.position() == 2);
        assert(view@.contains(deq.published_view()) && deq.published_view() == fill.publication_at(2));
        let ghost drained = view@;
        ThreadView::contains_trans(drained, before_last, filled);
        session.consumer_head_ready_monotonic(&head, filled, drained);
        let tracked at_end = session.size_after_fill(&consumer, &head, &budget, &fill, 3, drained);
        let ghost sample;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&at_end)) => Ghost(sample) }
        consumer.is_empty()
    };
    proof! {
        assert(empty && sample.count() == 0);
        assert(consumer.sampled_size(sample, drained, view@));
    }
}

/// A three-item fill crosses a link. Each dequeue authenticates its own release.
#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() == 3)]
fn a_drain_acquires_each_publication_from_a_fill(batch: &mut Vec<u64>) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let ghost input = batch@;
        let tracked fill;
    }
    let moved = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view), Tracked(None), Tracked(None) => Tracked(fill) }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == 3 && batch@.len() == 0);
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.fill_position_budget_bound(create_open_invariant_credit(), &head, &budget, &fill, 3, view@);
        assert(fill.slot_position(2) <= 2);
        assert(0 <= fill.slot_position(0));
        assert(fill.slot_position(0) < fill.slot_position(1));
        assert(fill.slot_position(1) < fill.slot_position(2));
        assert(fill.slot_position(0) == 0 && fill.slot_position(1) == 1 && fill.slot_position(2) == 2);
        let tracked mut pubs = MpPublications::empty();
        session.fill_publication(&fill, 0, input[0]);
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &fill, 0, input[0], view@);
        session.fill_publication(&fill, 1, input[1]);
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &fill, 1, input[1], view@);
        session.fill_publication(&fill, 2, input[2]);
        pubs.include_fill(create_open_invariant_credit(), &session, &consumer, &fill, 2, input[2], view@);
        let ghost visible = view@;
        let tracked deqs;
        let ghost items;
        let tracked next;
        let tracked miss;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(pubs))
                => (_, Tracked(deqs), _, Ghost(items), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, 3)
    };
    proof! {
        if count < 3 {
            assert(pubs.visible(&consumer, count as int, visible));
            assert(false);
        }
        assert(count == 3 && next.unwrap().published() == 3 && miss.is_none());
        let tracked deq0 = deqs.tracked_borrow(0);
        session.bind_dequeue(&consumer, deq0);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq0, &fill, 0, input[0]);
        assert(items[0] == input[0] && view@.contains(fill.publication_at(0)));
        let tracked deq1 = deqs.tracked_borrow(1);
        session.bind_dequeue(&consumer, deq1);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq1, &fill, 1, input[1]);
        assert(items[1] == input[1] && view@.contains(fill.publication_at(1)));
        let tracked deq2 = deqs.tracked_borrow(2);
        session.bind_dequeue(&consumer, deq2);
        session.dequeued_matches_fill_at(create_open_invariant_credit(), deq2, &fill, 2, input[2]);
        assert(items[2] == input[2] && view@.contains(fill.publication_at(2)));
        assert(items =~= input);
    }
}

verus! {

/// Each reservation needs a different position in the available range.
proof fn count_positions(positions: Seq<int>, n: nat, available: Set<int>)
    requires
        n <= positions.len(),
        forall |i: int| 0 <= i < n ==> available.contains(#[trigger] positions[i]),
        forall |i: int, j: int| 0 <= i < j < n ==>
            #[trigger] positions[i] != #[trigger] positions[j],
    ensures n <= available.len(),
    decreases n
{
    if n > 0 {
        let last = positions[n - 1];
        let rest = available.remove(last);
        assert(available.contains(last));
        assert forall |i: int| 0 <= i < n - 1 implies rest.contains(#[trigger] positions[i]) by {
            assert(positions[i] != positions[n - 1]);
        }
        count_positions(positions, (n - 1) as nat, rest);
    }
}

/// Distinct positions that fit inside their own prefix leave no gap.
proof fn every_position_is_filled(positions: Seq<int>)
    requires
        forall |i: int| 0 <= i < positions.len() ==>
            0 <= #[trigger] positions[i] < positions.len(),
        forall |i: int, j: int| 0 <= i < j < positions.len() ==>
            #[trigger] positions[i] != #[trigger] positions[j],
    ensures
        forall |p: int| 0 <= p < positions.len() ==> #[trigger] positions.contains(p),
{
    broadcast use vstd::set_lib::range_set_properties;
    let all = Set::<int>::range(0, positions.len() as int);
    assert(all.len() == positions.len());
    assert forall |p: int| 0 <= p < positions.len() implies #[trigger] positions.contains(p) by {
        if !positions.contains(p) {
            assert(all.contains(p));
            let rest = all.remove(p);
            assert forall |i: int| 0 <= i < positions.len() implies
                rest.contains(#[trigger] positions[i]) by {
                assert(positions[i] != p);
            }
            count_positions(positions, positions.len(), rest);
            assert(false);
        }
    }
}

/// Removing the peer position leaves an increasing sequence. A batch
/// with n positions inside the first n + 1 tickets must fill every gap.
proof fn reservation_spacing(positions: Seq<int>, lo: int, hi: int)
    requires
        0 <= lo <= hi < positions.len(),
        forall |i: int, j: int| 0 <= i < j < positions.len() ==>
            #[trigger] positions[i] < #[trigger] positions[j],
    ensures
        positions[lo] + (hi - lo) <= positions[hi],
    decreases hi - lo
{
    if lo < hi {
        reservation_spacing(positions, lo, hi - 1);
        assert(positions[hi - 1] < positions[hi]);
    }
}

proof fn merge_peer_position(
    fill: &crate::queues::MpFillReceipt<u64, crate::queues::TaggedSlot<u64>>,
    n: nat, peer: int,
)
    requires
        0 <= peer,
        peer <= n && (n > 0 ==> fill.slot_position(n - 1) <= n),
        forall |i: int| 0 <= i < n ==> (0 <= #[trigger] fill.slot_position(i) && fill.slot_position(i) != peer),
        forall |i: int, j: int| 0 <= i < j < n ==>
            #[trigger] fill.slot_position(i) < #[trigger] fill.slot_position(j),
    ensures
        forall |i: int| 0 <= i < n ==> {
            &&& i <= #[trigger] fill.slot_position(i)
            &&& (fill.slot_position(i) == if i < peer { i } else { i + 1 })
        },
{
    let positions = Seq::new(n, |i: int| {
        let p = fill.slot_position(i);
        if p < peer { p } else { p - 1 }
    });
    assert forall |i: int, j: int| 0 <= i < j < n implies
        #[trigger] positions[i] < #[trigger] positions[j] by {
        assert(fill.slot_position(i) < fill.slot_position(j));
    }
    if n > 0 {
        assert(0 <= positions[0]);
        assert(positions[n - 1] < n);
    }
    assert forall |i: int| 0 <= i < n implies {
        &&& i <= #[trigger] fill.slot_position(i)
        &&& (fill.slot_position(i) == if i < peer { i } else { i + 1 })
    } by {
        reservation_spacing(positions, 0, i);
        reservation_spacing(positions, i, n - 1);
        assert(positions[i] == i);
    }
}

/// If every input was delivered at its winning position, the delivered
/// sequence is exactly the input with the peer inserted at its position.
proof fn delivery_with_peer(
    fill: &crate::queues::MpFillReceipt<u64, crate::queues::TaggedSlot<u64>>,
    input: Seq<u64>, items: Seq<u64>, peer: int, peer_item: u64,
)
    requires
        0 <= peer <= input.len(), items.len() == input.len() + 1,
        items[peer] == peer_item,
        forall |i: int| 0 <= i < input.len() ==>
            #[trigger] fill.slot_position(i) == if i < peer { i } else { i + 1 },
        forall |i: int| 0 <= i < input.len() && #[trigger] fill.slot_position(i) < items.len() ==>
            items[fill.slot_position(i)] == input[i],
    ensures
        items == input.insert(peer, peer_item),
        forall |a: int, b: int| 0 <= a < b < input.len() ==> {
            &&& 0 <= #[trigger] fill.slot_position(a) < #[trigger] fill.slot_position(b) < items.len()
            &&& items[fill.slot_position(a)] == input[a]
            &&& items[fill.slot_position(b)] == input[b]
        },
{
    assert forall |p: int| 0 <= p < items.len() implies
        #[trigger] items[p] == input.insert(peer, peer_item)[p] by {
        if p != peer {
            let k = if p < peer { p } else { p - 1 };
            assert(0 <= k < input.len());
            assert(fill.slot_position(k) == p);
            assert(items[p] == input[k]);
        }
    }
    assert(items =~= input.insert(peer, peer_item));
    assert forall |a: int, b: int| 0 <= a < b < input.len() implies {
        &&& 0 <= #[trigger] fill.slot_position(a) < #[trigger] fill.slot_position(b) < items.len()
        &&& items[fill.slot_position(a)] == input[a]
        &&& items[fill.slot_position(b)] == input[b]
    } by {};
}

} // verus!

/// A peer offers before a fill, after it, or without a handoff between
/// the two producers. Once the consumer acquires both publications it
/// drains exactly the input with the peer at its winning position.
#[verus_verify(spinoff_prover)]
fn a_drain_places_a_peer_at_its_winning_position_in_a_fill(
    batch: &mut Vec<u64>,
    peer_item: u64,
    peer_first: Option<bool>,
) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let other = queue.producer();
    let consumer = queue.consumer();
    let bytes = core::mem::size_of_val(batch.as_slice());
    proof_decl! {
        assert(bytes == 8 * batch@.len());
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_producer(&queue, &other);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let ghost input = batch@;
        let tracked mut peer_view = view;
        let tracked mut peer_credit = budget.split_for(&session, 2);
        assert(2 * input.len() <= budget.remaining());
        let tracked fill;
        let tracked mut offer;
    }
    let (moved, accepted) = if peer_first == Some(true) {
        let accepted = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut peer_credit), Tracked(&mut peer_view)
                    => Tracked(offer)
            }
            other.offer(peer_item)
        };
        proof! {
            view = peer_view;
            ThreadView::contains_refl(view@);
        }
        let moved = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view),
                Tracked(None), Tracked(None) => Tracked(fill)
            }
            producer.fill(batch)
        };
        proof! { ThreadView::contains_trans(view@, peer_view@, fresh); }
        (moved, accepted)
    } else {
        let moved = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view),
                Tracked(None), Tracked(None) => Tracked(fill)
            }
            producer.fill(batch)
        };
        proof! {
            if peer_first == Some(false) {
                peer_view = view;
                ThreadView::contains_refl(view@);
            }
        }
        let accepted = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut peer_credit), Tracked(&mut peer_view)
                    => Tracked(offer)
            }
            other.offer(peer_item)
        };
        (moved, accepted)
    };
    proof_decl! {
        assert(moved == input.len() && batch@.len() == 0 && accepted == Ok(()));
        assert(moved < u64::MAX);
        session.offer_outside_fill(create_open_invariant_credit(), &mut offer, peer_item, &fill, input);
        let ghost peer = offer.slot_position();
        let ghost filled = view@;
        ThreadView::join_contains(filled, peer_view@);
        view = view.join(peer_view);
        ThreadView::contains_trans(view@, filled, fresh);
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &offer, peer_item, view@,
        );
        assert(peer <= moved);
        if moved > 0 {
            session.fill_position_budget_bound(
                create_open_invariant_credit(), &head, &budget, &fill, moved as nat, view@,
            );
            assert(fill.slot_position(moved as int - 1) <= moved);
        }
        merge_peer_position(&fill, moved as nat, peer);
        if moved > 0 {
            if peer_first == Some(true) {
                session.fifo_order_offer_fill(
                    create_open_invariant_credit(), &offer, peer_item, &fill, moved as nat,
                );
                assert(peer < fill.slot_position(0));
            }
            if peer_first == Some(false) {
                session.fifo_order_fill_offer(
                    create_open_invariant_credit(), &fill, moved as nat, &offer, peer_item,
                );
                assert(fill.slot_position(moved - 1) < peer);
            }
        }
        assert(peer_first == Some(true) ==> peer == 0);
        assert(peer_first == Some(false) ==> peer == input.len());
        let tracked mut pubs = MpPublications::empty();
        let ghost visible = view@;
        session.visible_offer(&consumer, &offer, peer_item, visible);
        pubs.include(create_open_invariant_credit(), &consumer, &offer, visible);
    }
    let mut i = 0usize;
    #[verus_spec(
        invariant
            i <= moved,
            view@ == visible,
            visible.contains(fill.completed_at()),
            pubs.visible(&consumer, peer, visible),
            session.matches_consumer(&consumer),
            moved == input.len(),
            forall |k: int| 0 <= k < moved ==>
                #[trigger] session.published_fill_at(&fill, k, input[k]),
            forall |k: int| 0 <= k < i ==>
                #[trigger] pubs.visible(&consumer, fill.slot_position(k), visible),
        decreases moved - i
    )]
    while i < moved {
        proof! {
            let ghost before = pubs;
            session.fill_publication(&fill, i as int, input[i as int]);
            ThreadView::contains_trans(visible, fill.completed_at(), fill.publication_at(i as int));
            pubs.include_fill(
                create_open_invariant_credit(), &session, &consumer,
                &fill, i as int, input[i as int], visible,
            );
            assert forall |k: int| 0 <= k <= i implies
                #[trigger] pubs.visible(&consumer, fill.slot_position(k), visible) by {
                if k < i {
                    assert(before.visible(&consumer, fill.slot_position(k), visible));
                } else {
                    assert(k == i);
                }
            }
        }
        i += 1;
    }
    let limit = moved as u64 + 1;
    proof_decl! {
        let tracked deqs;
        let ghost items;
        let tracked next;
        let tracked miss;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(pubs))
                => (_, Tracked(deqs), _, Ghost(items), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, limit)
    };
    proof! {
        assert(next.unwrap().published() == count);
        if count < limit {
            assert(miss.unwrap().position() == Some(count as int));
            assert(!pubs.visible(&consumer, count as int, visible));
            assert(count != peer);
            assert forall |k: int| 0 <= k < moved implies
                #[trigger] fill.slot_position(k) != count as int by {
                assert(pubs.visible(&consumer, fill.slot_position(k), visible));
            }
            {
                let k = if count < peer { count as int } else { count - 1 };
                assert(0 <= k < moved);
                assert(fill.slot_position(k) == count);
                assert(false);
            }
        }
        assert(count == limit && miss.is_none());
        if peer < count {
            let tracked received = deqs.tracked_borrow(peer);
            session.bind_dequeue(&consumer, received);
            session.dequeued_matches_offer(create_open_invariant_credit(), received, &offer, peer_item);
            assert(items[peer] == peer_item && view@.contains(offer.completed_at()));
        }
    }
    let mut j = 0usize;
    #[verus_spec(
        invariant
            j <= moved,
            moved == input.len(),
            items.len() == count,
            session.matches_consumer(&consumer),
            forall |k: int| 0 <= k < moved ==>
                #[trigger] session.published_fill_at(&fill, k, input[k]),
            forall |k: int| 0 <= k < moved ==> k <= #[trigger] fill.slot_position(k),
            forall |p: int| #[trigger] deqs.contains_key(p) <==> 0 <= p < count,
            forall |p: int| 0 <= p < count ==> {
                let d = #[trigger] deqs[p];
                &&& d.matches_consumer(&consumer)
                &&& d.position() == p
                &&& d.item() == items[p]
                &&& view@.contains(d.published_view())
            },
            forall |k: int| 0 <= k < j && #[trigger] fill.slot_position(k) < count ==> {
                &&& items[fill.slot_position(k)] == input[k]
                &&& view@.contains(fill.publication_at(k))
            },
        decreases moved - j
    )]
    while j < moved {
        proof! {
            let k = j as int;
            let pos = fill.slot_position(k);
            if pos < count {
                let tracked deq = deqs.tracked_borrow(pos);
                session.bind_dequeue(&consumer, deq);
                session.dequeued_matches_fill_at(
                    create_open_invariant_credit(), deq, &fill, k, input[k],
                );
                assert(items[pos] == input[k] && view@.contains(fill.publication_at(k)));
            }
        }
        j += 1;
    }
    proof! {
        assert(count == moved + 1 && items[peer] == peer_item);
        delivery_with_peer(&fill, input, items, peer, peer_item);
        assert(items == input.insert(peer, peer_item));
    }
}

/// Both producers may reserve several times, with no handoff between
/// them. The consumer acquires their publications before draining.
#[verus_verify(spinoff_prover)]
fn two_fills_drain_in_the_order_their_reservations_won(left: &mut Vec<u64>, right: &mut Vec<u64>) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    };
    let first = queue.producer();
    let second = queue.producer();
    let consumer = queue.consumer();
    let left_bytes = core::mem::size_of_val(left.as_slice());
    let right_bytes = core::mem::size_of_val(right.as_slice());
    proof_decl! {
        let ghost a = left@;
        let ghost b = right@;
        assert(left_bytes == 8 * a.len() && right_bytes == 8 * b.len());
        queue.consumer_reservation(&consumer, initial.unwrap());
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &first);
        session.bind_producer(&queue, &second);
        session.bind_consumer(&queue, &consumer);
        let ghost fresh = view@;
        let tracked mut other = view;
        let tracked mut share = budget.split_for(&session, 2 * b.len());
        assert(2 * a.len() <= budget.remaining());
        let tracked mut l;
        let tracked r;
    }
    let m = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view),
            Tracked(None), Tracked(None) => Tracked(l)
        }
        first.fill(left)
    };
    let n = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut share), Tracked(&mut other),
            Tracked(None), Tracked(None) => Tracked(r)
        }
        second.fill(right)
    };
    proof! {
        assert(m == a.len() && n == b.len());
        assert(left@.len() == 0 && right@.len() == 0);
    }
    let total = m + n;
    proof_decl! {
        session.disjoint_fills(create_open_invariant_credit(), &mut l, a, &r, b);
        let ghost before = view@;
        ThreadView::join_contains(before, other@);
        view = view.join(other);
        let ghost visible = view@;
        ThreadView::contains_trans(visible, before, fresh);
        session.consumer_head_ready_monotonic(&head, fresh, visible);
        if m > 0 {
            session.fill_position_budget_bound(
                create_open_invariant_credit(), &head, &budget, &l, m as nat, visible,
            );
            assert(l.slot_position(m - 1) < total);
        }
        if n > 0 {
            session.fill_position_budget_bound(
                create_open_invariant_credit(), &head, &budget, &r, n as nat, visible,
            );
            assert(r.slot_position(n - 1) < total);
        }
        let ghost positions = Seq::new(total as nat, |k: int|
            if k < m { l.slot_position(k) } else { r.slot_position(k - m) });
        let ghost inputs = a + b;
        assert forall |k: int| 0 <= k < total implies 0 <= #[trigger] positions[k] < total by {
            if k < m {
                if k < m - 1 { assert(l.slot_position(k) < l.slot_position(m - 1)); }
            } else {
                if k - m < n - 1 { assert(r.slot_position(k - m) < r.slot_position(n - 1)); }
            }
        }
        assert forall |i: int, j: int| 0 <= i < j < total implies
            #[trigger] positions[i] != #[trigger] positions[j] by {
            if j < m {
                assert(l.slot_position(i) < l.slot_position(j));
            } else if i < m {
                assert(l.slot_position(i) != r.slot_position(j - m));
            } else {
                assert(r.slot_position(i - m) < r.slot_position(j - m));
            }
        }
        every_position_is_filled(positions);
        let tracked mut pubs = MpPublications::empty();
    }
    let mut i = 0usize;
    #[verus_spec(
        invariant
            i <= total,
            total == m + n,
            m == a.len(), n == b.len(),
            positions.len() == total,
            session.matches_consumer(&consumer),
            forall |k: int| 0 <= k < m ==>
                #[trigger] session.published_fill_at(&l, k, a[k]),
            forall |k: int| 0 <= k < n ==>
                #[trigger] session.published_fill_at(&r, k, b[k]),
            forall |k: int| 0 <= k < total ==>
                #[trigger] positions[k] == (if k < m { l.slot_position(k) } else { r.slot_position(k - m) }),
            view@ == visible,
            visible.contains(l.completed_at()) && visible.contains(r.completed_at()),
            forall |k: int| 0 <= k < i ==>
                #[trigger] pubs.visible(&consumer, positions[k], visible),
        decreases total - i
    )]
    while i < total {
        proof! {
            let ghost old_pubs = pubs;
            if i < m {
                session.fill_publication(&l, i as int, a[i as int]);
                ThreadView::contains_trans(visible, l.completed_at(), l.publication_at(i as int));
                pubs.include_fill(
                    create_open_invariant_credit(), &session, &consumer,
                    &l, i as int, a[i as int], visible,
                );
            } else {
                let k = i - m;
                session.fill_publication(&r, k, b[k]);
                ThreadView::contains_trans(visible, r.completed_at(), r.publication_at(k));
                pubs.include_fill(
                    create_open_invariant_credit(), &session, &consumer,
                    &r, k, b[k], visible,
                );
            }
            assert forall |k: int| 0 <= k <= i implies
                #[trigger] pubs.visible(&consumer, positions[k], visible) by {
                if k < i {
                    assert(old_pubs.visible(&consumer, positions[k], visible));
                } else {
                    assert(k == i);
                }
            }
        }
        i += 1;
    }
    proof_decl! {
        let tracked deqs;
        let ghost items;
        let tracked next;
        let tracked miss;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial), Tracked(Some(pubs))
            => (_, Tracked(deqs), _, Ghost(items), Tracked(next), Tracked(miss))
        }
        consumer.drain(|_x: u64| {}, total as u64)
    };
    proof! {
        assert(next.unwrap().published() == count);
        if count < total {
            assert(miss.unwrap().position() == Some(count as int));
            assert(!pubs.visible(&consumer, count as int, visible));
            assert(positions.contains(count as int));
            let k = choose |k: int| 0 <= k < total && positions[k] == count;
            assert(pubs.visible(&consumer, positions[k], visible));
            assert(false);
        }
        assert(count == total && miss.is_none());
    }
    let mut j = 0usize;
    #[verus_spec(
        invariant
            j <= total,
            total == m + n,
            m == a.len(), n == b.len(),
            positions.len() == total,
            session.matches_consumer(&consumer),
            forall |k: int| 0 <= k < m ==>
                #[trigger] session.published_fill_at(&l, k, a[k]),
            forall |k: int| 0 <= k < n ==>
                #[trigger] session.published_fill_at(&r, k, b[k]),
            forall |k: int| 0 <= k < total ==>
                #[trigger] positions[k] == (if k < m { l.slot_position(k) } else { r.slot_position(k - m) }),
            count == total,
            items.len() == count,
            inputs == a + b,
            forall |k: int| 0 <= k < total ==> 0 <= #[trigger] positions[k] < total,
            forall |p: int| #[trigger] deqs.contains_key(p) <==> 0 <= p < count,
            forall |p: int| 0 <= p < count ==> {
                let d = #[trigger] deqs[p];
                &&& d.matches_consumer(&consumer)
                &&& d.position() == p
                &&& d.item() == items[p]
                &&& view@.contains(d.published_view())
            },
            forall |k: int| 0 <= k < j ==> items[#[trigger] positions[k]] == inputs[k],
        decreases total - j
    )]
    while j < total {
        proof! {
            let p = positions[j as int];
            let tracked taken = deqs.tracked_borrow(p);
            session.bind_dequeue(&consumer, taken);
            if j < m {
                session.dequeued_matches_fill_at(
                    create_open_invariant_credit(), taken, &l, j as int, a[j as int],
                );
                assert(items[p] == a[j as int]);
            } else {
                let k = j - m;
                session.dequeued_matches_fill_at(
                    create_open_invariant_credit(), taken, &r, k, b[k],
                );
                assert(items[p] == b[k]);
            }
            assert(items[p] == inputs[j as int]);
        }
        j += 1;
    }
    proof! {
        assert(items.len() == a.len() + b.len());
        assert forall |k: int| 0 <= k < m implies items[#[trigger] l.slot_position(k)] == a[k] by {
            assert(positions[k] == l.slot_position(k));
        }
        assert forall |k: int| 0 <= k < n implies items[#[trigger] r.slot_position(k)] == b[k] by {
            assert(positions[m + k] == r.slot_position(k));
        }
        assert forall |p: int| 0 <= p < items.len() implies {
            #[trigger] positions.contains(p) && exists |k: int| 0 <= k < total
                && positions[k] == p && inputs[k] == items[p]
        } by {
            assert(positions.contains(p));
            let k = choose |k: int| 0 <= k < total && positions[k] == p;
            assert(inputs[k] == items[p]);
        }
        assert forall |i: int, j: int| 0 <= i < j < total && (j < m || i >= m)
            implies #[trigger] positions[i] < #[trigger] positions[j] by {};
    }
}

/// An overlapping consumer may win the item or hold the claim while we read.
#[verus_verify(spinoff_prover)]
fn shared_reads_account_for_the_claim_and_the_observed_position() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
    }
    let queue = {
        proof_with! { Ghost(false) => (Tracked(start), _) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        let tracked (session, mut budget, obs, _head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let tracked offer;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(offer) }
        producer.offer(77u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        ThreadView::contains_refl(view@);
        session.visible_offer(&consumer, &offer, 77u64, view@);
        let ghost before = view@;
        let tracked peek;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None), Tracked(Some(&offer))
                => (_, _, Tracked(peek))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    proof_decl! {
        assert(!(peek.busy() && peek.unavailable()));
        assert(peek.issued_for(&consumer, before, view@));
        assert(seen.is_none() == (peek.busy() || peek.unavailable()));
        assert(peek.position() == Some(offer.slot_position()) ==> seen == Some(77u64));
        session.visible_offer(&consumer, &offer, 77u64, view@);
        let ghost after_peek = view@;
        let tracked polled;
        let tracked removed;
    }
    let taken = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None), Tracked(Some(&offer))
                => (_, Tracked(removed), _, _, Tracked(polled))
        }
        consumer.poll()
    };
    proof! {
        assert(!(polled.busy() && polled.unavailable()));
        assert(taken.is_some() ==> polled.position() == Some(removed.unwrap().position()));
        assert(polled.issued_for(&consumer, after_peek, view@));
        assert(taken.is_none() == (polled.busy() || polled.unavailable()));
        assert(polled.position() == Some(offer.slot_position()) ==> taken == Some(77u64));
    }
}

/// Two handles take from one fill. Shared readers have separate views
/// and can miss. Passing the claim and the view forces a complete split.
#[verus_verify(spinoff_prover)]
#[verus_spec(requires old(batch)@.len() > 0)]
fn a_poll_and_a_drain_cannot_both_deliver_one_fill_position(batch: &mut Vec<u64>, handoff: bool) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial;
    }
    let queue = {
        proof_with! { Ghost(handoff) => (Tracked(start), Tracked(initial)) }
        MpmcQueue::<u64>::new(2)
    }
    .with_max_consume_batch(1);
    let producer = queue.producer();
    let first = queue.consumer();
    let second = queue.consumer();
    let bytes = core::mem::size_of_val(batch.as_slice());
    proof_decl! {
        assert(bytes == 8 * batch@.len());
        queue.issued_consumer_permissions(&first, &second);
        if handoff {
            queue.consumer_reservation(&first, initial.unwrap());
        }
        let tracked (session, mut budget, obs, head, mut writer) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &first);
        session.bind_consumer(&queue, &second);
        let ghost fresh = writer@;
        let ghost input = batch@;
        let tracked mut reader = writer;
        let tracked mut peer = writer;
        let tracked fill;
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut writer),
            Tracked(None), Tracked(None) => Tracked(fill)
        }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == input.len() && batch@.len() == 0);
        session.fill_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &fill, moved as nat, fresh,
        );
        assert(fill.slot_position(moved as int - 1) < moved);
        assert forall |k: int| 0 <= k < moved implies
            0 <= #[trigger] fill.slot_position(k) < moved by {
            if k < moved - 1 {
                assert(fill.slot_position(k) < fill.slot_position(moved as int - 1));
            }
        }
        merge_peer_position(&fill, moved as nat, moved as int);
        assert forall |k: int| 0 <= k < moved implies #[trigger] fill.slot_position(k) == k by {};
        let tracked front = session.project_fill(create_open_invariant_credit(), &fill, 0, input[0]);
        if handoff {
            reader = writer;
            session.fill_publication(&fill, 0, input[0]);
            session.visible_fill(&first, &front, &fill, 0, input[0], reader@);
        }
        let tracked take;
        let tracked progress;
        let tracked next;
    }
    let item = {
        proof_with! {
            Tracked(&mut reader), Tracked(None), Tracked(initial),
            Tracked(if handoff { Some(&front) } else { None })
                => (_, Tracked(take), Tracked(progress), Tracked(next), _)
        }
        first.poll()
    };
    proof_decl! {
        if item.is_some() {
            let tracked observed = progress.tracked_unwrap();
            session.bind_head_observation(&first, &observed);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &observed, fresh);
            let tracked d = take.tracked_borrow();
            let p = d.position();
            assert(0 <= p < moved);
            session.bind_dequeue(&first, d);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), d, &fill, p, input[p]);
            assert(item == Some(input[p]) && reader@.contains(fill.publication_at(p)));
        }
        if handoff {
            assert(item == Some(input[0]) && take.unwrap().position() == 0);
            assert(next.unwrap().published() == 1);
            peer = reader;
        }
        let tracked mut pubs = MpPublications::empty();
        let ghost visible = peer@;
    }
    let mut i = 0usize;
    #[verus_spec(
        invariant
            i <= moved,
            moved == input.len(),
            peer@ == visible,
            handoff ==> visible.contains(fill.completed_at()),
            session.matches_consumer(&second),
            forall |k: int| 0 <= k < moved ==> {
                &&& #[trigger] session.published_fill_at(&fill, k, input[k])
                &&& fill.slot_position(k) == k
            },
            handoff ==> forall |k: int| 0 <= k < i ==>
                #[trigger] pubs.visible(&second, k, visible),
        decreases moved - i
    )]
    while i < moved {
        proof! {
            if handoff {
                let ghost prior = pubs;
                session.fill_publication(&fill, i as int, input[i as int]);
                ThreadView::contains_trans(visible, fill.completed_at(), fill.publication_at(i as int));
                pubs.include_fill(
                    create_open_invariant_credit(), &session, &second,
                    &fill, i as int, input[i as int], visible,
                );
                assert forall |k: int| 0 <= k <= i implies
                    #[trigger] pubs.visible(&second, k, visible) by {
                    if k < i { assert(prior.visible(&second, k, visible)); }
                    else { assert(k == i); }
                }
            }
        }
        i += 1;
    }
    proof_decl! {
        let tracked deqs;
        let tracked seen;
        let tracked last;
        let ghost items;
        let tracked stopped;
    }
    let count = {
        proof_with! {
            Tracked(&mut peer), Tracked(None), Tracked(next), Tracked(Some(pubs))
                => (_, Tracked(deqs), Tracked(seen), Ghost(items), Tracked(last), Tracked(stopped))
        }
        second.drain(|_x: u64| {}, moved as u64)
    };
    proof! {
        if count > 0 {
            let tracked observed = seen.tracked_unwrap();
            session.bind_head_observation(&second, &observed);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &observed, fresh);
            assert(deqs[count as int - 1].position() < moved);
        }
        assert forall |j: int| 0 <= j < count implies
            0 <= (#[trigger] deqs[j]).position() < moved by {
            deqs[j].position_nonneg(&second);
            if j < count - 1 {
                assert(deqs[j].position() < deqs[count as int - 1].position());
            }
        }
        if item.is_some() {
            let tracked mut d = take.tracked_unwrap();
            let p = d.position();
            if exists |j: int| 0 <= j < count && (#[trigger] deqs[j]).position() == p {
                let j = choose |j: int| 0 <= j < count && (#[trigger] deqs[j]).position() == p;
                d.distinct_removals(deqs.tracked_borrow(j), &first, &second);
                assert(false);
            }
            assert forall |j: int| 0 <= j < count implies (#[trigger] deqs[j]).position() != p by {};
            if count == moved {
                let slots = Seq::new(count as nat, |j: int| deqs[j].position());
                assert forall |a: int, b: int| 0 <= a < b < count implies
                    #[trigger] slots[a] < #[trigger] slots[b] by {
                    assert(deqs[a].position() < deqs[b].position());
                }
                reservation_spacing(slots, 0, p);
                reservation_spacing(slots, p, count as int - 1);
                assert(slots[0] >= 0 && slots[count as int - 1] < moved);
                assert(deqs[p].position() == p);
                assert(false);
            }
        }
        assert(count + (if item.is_some() { 1int } else { 0int }) <= moved);
        if handoff {
            if count + 1 < moved {
                assert(stopped.unwrap().position() == Some(count as int + 1));
                assert(pubs.visible(&second, count as int + 1, visible));
                assert(false);
            }
            assert(count + 1 == moved && last.unwrap().published() == moved);
        }
    }
    let mut j = 0u64;
    #[verus_spec(
        invariant
            j <= count,
            count <= moved == input.len(),
            items.len() == count,
            session.matches_consumer(&second),
            forall |k: int| 0 <= k < moved ==> #[trigger] session.published_fill_at(&fill, k, input[k]),
            forall |k: int| 0 <= k < moved ==> #[trigger] fill.slot_position(k) == k,
            forall |a: int| #[trigger] deqs.contains_key(a) <==> 0 <= a < count,
            forall |a: int| 0 <= a < count ==> {
                let d = #[trigger] deqs[a];
                &&& d.matches_consumer(&second)
                &&& 0 <= d.position() < moved
                &&& handoff ==> d.position() == a + 1
                &&& d.item() == items[a]
                &&& peer@.contains(d.published_view())
            },
            forall |a: int| 0 <= a < j ==> {
                let p = (#[trigger] deqs[a]).position();
                &&& items[a] == input[p]
                &&& peer@.contains(fill.publication_at(p))
            },
        decreases count - j
    )]
    while j < count {
        proof! {
            let tracked d = deqs.tracked_borrow(j as int);
            let p = d.position();
            session.bind_dequeue(&second, d);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), d, &fill, p, input[p]);
            assert(items[j as int] == input[p] && peer@.contains(fill.publication_at(p)));
        }
        j += 1;
    }
    proof! {
        if handoff {
            assert forall |a: int| 0 <= a < count implies #[trigger] items[a] == input[a + 1] by {
                assert(deqs[a].position() == a + 1);
            }
            assert(item == Some(input[0]) && items =~= input.skip(1));
        }
    }
}

/// Equal values across a chunk link still represent separate publications.
/// Neither reader starts from the other's view unless it takes the handoff.
#[verus_verify(spinoff_prover)]
fn shared_consumers_take_separate_occurrences_of_an_equal_value(
    value: u64,
    handoff: bool,
    clone_handle: bool,
) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked mut writer_view;
        let tracked mut reader_view;
        let tracked initial;
        let tracked left;
        let tracked right;
    }
    let (queue, mut writer, first) = {
        proof_with! { Ghost(handoff) => (Tracked(writer_view), Tracked(reader_view), _, Tracked(initial)) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    let second = if clone_handle {
        first.clone()
    } else {
        queue.consumer()
    };
    let a = {
        proof_with! { Tracked(&mut writer_view) => Tracked(left) }
        writer.offer(value)
    };
    proof_decl! { let ghost first_sent = writer_view@; }
    let b = {
        proof_with! { Tracked(&mut writer_view) => Tracked(right) }
        writer.offer(value)
    };
    proof_decl! {
        assert(a == Ok(()) && b == Ok(()));
        assert(writer.spsc_ticket() == 2);
        let tracked earlier = left.tracked_unwrap();
        let tracked later = right.tracked_unwrap();
        queue.issued_consumer_permissions(&first, &second);
        let tracked mut peer_view = reader_view;
        if handoff {
            reader_view = writer_view;
            ThreadView::contains_trans(reader_view@, first_sent, earlier.published_view());
        }
        let ghost before = reader_view@;
        let tracked taken;
        let tracked next;
        let tracked read;
    }
    let item = {
        proof_with! {
            Tracked(&mut reader_view), Tracked(None), Tracked(initial), Tracked(None)
                => (Tracked(taken), _, _, Tracked(next), Tracked(read))
        }
        first.poll()
    };
    proof_decl! {
        if handoff {
            if item.is_none() {
                read.spsc_empty(&first, before, reader_view@).excludes_visible(&earlier, before);
                assert(false);
            }
            assert(taken.unwrap().ticket() == 0 && next.unwrap().published() == 1);
            peer_view = reader_view;
            ThreadView::contains_trans(peer_view@, before, later.published_view());
        }
        if item.is_some() {
            let tracked one = taken.tracked_borrow();
            one.before_writer(&writer, create_open_invariant_credit(), writer_view@);
            if one.ticket() == 0 { one.agrees_with(&earlier); }
            else { one.agrees_with(&later); }
            assert(item == Some(value));
        }
        let ghost ready = peer_view@;
        let tracked deqs;
        let tracked end;
        let ghost items;
        let tracked stop;
    }
    let count = {
        proof_with! {
            Tracked(&mut peer_view), Tracked(None), Tracked(next), Tracked(None)
                => (Tracked(deqs), _, _, Ghost(items), Tracked(end), Tracked(stop))
        }
        second.drain_all(|_x: u64| {})
    };
    proof! {
        if count >= 2 {
            let tracked two = deqs.tracked_borrow(1);
            two.before_writer(&writer, create_open_invariant_credit(), writer_view@);
            assert(deqs[0].ticket() == 0 && two.ticket() == 1);
            two.agrees_with(&later);
            assert(items[1] == value);
            if count > 2 {
                deqs.tracked_borrow(2).before_writer(&writer, create_open_invariant_credit(), writer_view@);
                assert(false);
            }
        }
        if count > 0 {
            let tracked d = deqs.tracked_borrow(0);
            d.before_writer(&writer, create_open_invariant_credit(), writer_view@);
            if d.ticket() == 0 { d.agrees_with(&earlier); }
            else { d.agrees_with(&later); }
            assert(items[0] == value);
            if item.is_some() {
                let tracked mut one = taken.tracked_unwrap();
                one.distinct_removals(d, &first, &second);
                assert(one.ticket() != d.ticket());
                if count == 2 {
                    one.distinct_removals(deqs.tracked_borrow(1), &first, &second);
                    assert(false);
                }
                assert(one.ticket() + d.ticket() == 1);
            }
        }
        assert(count + (if item.is_some() { 1int } else { 0int }) <= 2);
        if handoff {
            if count == 0 {
                let tracked miss = stop.tracked_unwrap();
                miss.spsc_empty(&second, ready, peer_view@).excludes_visible(&later, ready);
                assert(false);
            }
            assert(item == Some(value) && items =~= seq![value]);
            assert(deqs[0].ticket() == 1 && end.unwrap().published() == 2);
        }
    }
}

/// A reader starting at the initial view can authenticate a hit without assuming visibility.
#[verus_verify(spinoff_prover)]
fn a_shared_read_acquires_the_publication_without_a_prior_join() {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
    }
    let queue = {
        proof_with! { Ghost(false) => (Tracked(start), _) }
        MpmcQueue::<u64>::new(2)
    };
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        let tracked (session, mut budget, obs, _head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let tracked mut writer = view;
        let tracked offer;
    }
    let sent = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut writer) => Tracked(offer) }
        producer.offer(77u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        let ghost before = view@;
        let tracked peek;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None), Tracked(None)
                => (_, _, Tracked(peek))
        }
        consumer.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (y: u64) ensures y == *x { *x } })
    };
    proof_decl! {
        assert(!(peek.busy() && peek.unavailable()));
        assert(peek.issued_for(&consumer, before, view@));
        assert(seen.is_none() == (peek.busy() || peek.unavailable()));
        if seen.is_some() && peek.position() == Some(offer.slot_position()) {
            session.acquired_offer(
                create_open_invariant_credit(), &consumer, &peek, &offer, 77u64, before, view@,
            );
            assert(seen == Some(77u64));
            assert(view@.contains(offer.completed_at()) && view@.contains(offer.started_at()));
        }
        let ghost after_peek = view@;
        let tracked polled;
        let tracked removed;
    }
    let taken = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None), Tracked(None)
                => (_, Tracked(removed), _, _, Tracked(polled))
        }
        consumer.poll()
    };
    proof! {
        assert(!(polled.busy() && polled.unavailable()));
        assert(taken.is_some() ==> polled.position() == Some(removed.unwrap().position()));
        assert(polled.issued_for(&consumer, after_peek, view@));
        assert(taken.is_none() == (polled.busy() || polled.unavailable()));
        if taken.is_some() && polled.position() == Some(offer.slot_position()) {
            session.acquired_offer(
                create_open_invariant_credit(), &consumer, &polled, &offer, 77u64, after_peek, view@,
            );
            assert(taken == Some(77u64));
            assert(view@.contains(offer.completed_at()) && view@.contains(offer.started_at()));
        }
    }
}

/// Even a one-slot bounded queue admits the first publication. The
/// reserved consumer excludes an intervening removal through another handle.
#[verus_verify(spinoff_prover)]
fn a_bounded_single_writer_fills_the_last_slot_before_the_first_checkout() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(1 < MAX_SIZE) by (compute);
        let tracked mut writer;
        let tracked checkout;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(writer), _, _, Tracked(checkout)) }
        SpmcQueue::<u64>::bounded_with_handles(1)
    };
    let alias = queue.consumer();
    proof_decl! {
        let ghost prior = producer;
        queue.issued_consumer_permissions(&consumer, &alias);
        assert(!alias.permits_shared(None));
    }
    let sent = {
        proof_with! { Tracked(&mut writer) => _ }
        producer.offer(42)
    };
    proof_decl! {
        assert(sent.is_ok());
        producer.same_handle_preserves_producer(&prior, &queue);
        let tracked reserved = checkout.tracked_borrow();
        let tracked free = reserved.borrow_view();
        let ghost offered_at = writer@;
        ThreadView::join_contains(writer@, free@);
        let tracked mut view = writer.join(free);
        producer.spsc_attached_later(writer@, view@);
        let tracked full = queue.spmc_idle_size(&producer, &alias, reserved, view@);
        let ghost sample;
        let ghost measured = view@;
    }
    let size = {
        proof_with! { Tracked(&mut view), Tracked(Some(&full)) => Ghost(sample) }
        producer.size_long()
    };
    proof! {
        assert(size == 1 && sample.is_bounded() && sample.positions(full));
        ThreadView::contains_trans(view@, measured, offered_at);
    }
    proof_decl! {
        let ghost ready = view@;
        producer.spsc_attached_later(measured, ready);
        let tracked receipt;
        let tracked returned;
    }
    let cleared = {
        proof_with! {
            Tracked(None), Tracked(Some((checkout.tracked_unwrap(), view))), Tracked(None), Tracked(None)
                => (_, Tracked(receipt), Tracked(returned))
        }
        alias.clear()
    };
    proof_decl! {
        assert(cleared);
        receipt.expose(&alias, cleared);
        let tracked prefix = receipt.batch(0usize);
        assert(prefix.start == 0);
        assert(producer.spsc_ticket() == 1);
        assert(producer.enqueued_ticket(0) matches Some(e)
            && e.item() == 42u64 && offered_at.contains(e.published_view()));
        ThreadView::contains_trans(ready, offered_at, producer.enqueued_ticket(0).unwrap().published_view());
        prefix.cleared_visible_range(&alias, &producer, ready, create_open_invariant_credit());
        assert(prefix.count == 1 && prefix.end == 1);
        assert(prefix.items[0] == 42u64);
        assert(prefix.empty.unwrap().ticket() == 1);
        assert(receipt.releases()[0usize].spsc_progress().unwrap().0 == 1);
        let tracked (next, mut resumed) = returned.tracked_unwrap();
        assert(next.published() == 1 && resumed@.contains(ready));
        producer.spsc_attached_later(ready, resumed@);
        assert(next.seen() == resumed@);
        ThreadView::contains_refl(resumed@);
        let tracked empty = queue.spmc_idle_size(&producer, &alias, &next, resumed@);
    }
    let is_empty = {
        proof_with! { Tracked(&mut resumed), Tracked(Some(&empty)) => _ }
        alias.is_empty()
    };
    proof! { assert(is_empty); }
}

/// A parked multi-consumer head stays fixed while the single writer
/// publishes across a chunk boundary.
#[verus_verify(spinoff_prover)]
fn a_reserved_reader_counts_single_producer_publications_across_a_link() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked writer;
        let tracked checkout;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(writer), _, _, Tracked(checkout)) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked reserved = checkout.tracked_borrow();
        let tracked free = reserved.borrow_view();
        ThreadView::join_contains(writer@, free@);
        let tracked mut view = writer.join(free);
        producer.spsc_attached_later(writer@, view@);
        let ghost start = view@;
        let tracked fresh = queue.spmc_idle_size(&producer, &consumer, reserved, view@);
    }
    let initial = {
        proof_with! { Tracked(&mut view), Tracked(Some(&fresh)) => _ }
        queue.is_empty()
    };
    let mut batch = Vec::new();
    batch.push(11u64);
    batch.push(22u64);
    proof_decl! {
        assert(initial);
        producer.spsc_attached_later(start, view@);
        let ghost offered = view@;
        let ghost prior = producer;
        let tracked fills;
    }
    let count = {
        proof_with! { Tracked(&mut view) => Tracked(fills) }
        producer.fill(&mut batch)
    };
    proof_decl! {
        assert(count == 2);
        assert(fills[0int].ticket() == 0 && fills[0int].item() == 11u64);
        assert(fills[1int].ticket() == 1 && fills[1int].item() == 22u64);
        producer.same_handle_preserves_producer(&prior, &queue);
        ThreadView::contains_trans(view@, offered, start);
        ThreadView::contains_trans(view@, start, free@);
        let tracked idle = queue.spmc_idle_size(&producer, &consumer, reserved, view@);
        let ghost sample;
        let ghost offered_at = view@;
        let ghost measured = offered_at;
    }
    let size = {
        proof_with! { Tracked(&mut view), Tracked(Some(&idle)) => Ghost(sample) }
        consumer.size_long()
    };
    proof! {
        assert(size == 2 && sample.head_word() == 0 && sample.tail_word() == 4);
    }
    proof_decl! {
        let ghost ready = view@;
        producer.spsc_attached_later(measured, ready);
        let tracked receipt;
        let tracked returned;
    }
    let cleared = {
        proof_with! {
            Tracked(None), Tracked(Some((checkout.tracked_unwrap(), view))), Tracked(None), Tracked(None)
                => (_, Tracked(receipt), Tracked(returned))
        }
        consumer.clear()
    };
    proof_decl! {
        assert(cleared);
        receipt.expose(&consumer, cleared);
        let tracked prefix = receipt.batch(0usize);
        assert(prefix.start == 0);
        assert(producer.spsc_ticket() == 2);
        assert(producer.enqueued_ticket(0) matches Some(e)
            && e.item() == 11u64 && offered_at.contains(e.published_view()));
        ThreadView::contains_trans(ready, offered_at, producer.enqueued_ticket(0).unwrap().published_view());
        assert(producer.enqueued_ticket(1) matches Some(e)
            && e.item() == 22u64 && offered_at.contains(e.published_view()));
        ThreadView::contains_trans(ready, offered_at, producer.enqueued_ticket(1).unwrap().published_view());
        prefix.cleared_visible_range(&consumer, &producer, ready, create_open_invariant_credit());
        assert(prefix.count == 2 && prefix.end == 2);
        assert(prefix.items[0] == 11u64);
        assert(prefix.items[1] == 22u64);
        assert(prefix.empty.unwrap().ticket() == 2);
        assert(receipt.releases()[0usize].spsc_progress().unwrap().0 == 2);
        let tracked (next, mut resumed) = returned.tracked_unwrap();
        assert(next.published() == 2 && resumed@.contains(ready));
        producer.spsc_attached_later(ready, resumed@);
        assert(next.seen() == resumed@);
        ThreadView::contains_refl(resumed@);
        let tracked empty = queue.spmc_idle_size(&producer, &consumer, &next, resumed@);
    }
    let is_empty = {
        proof_with! { Tracked(&mut resumed), Tracked(Some(&empty)) => _ }
        consumer.is_empty()
    };
    proof! { assert(is_empty); }
}

/// Equal values in the first chunk and its successor identify distinct releases.
/// The second checkout relies only on the prior peek and uninterrupted access.
#[verus_verify(spinoff_prover)]
fn an_exclusive_peek_keeps_the_second_equal_publication_for_another_consumer_handle() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked mut view;
        let tracked checkout;
        let tracked receipt0;
        let tracked receipt1;
    }
    let (queue, mut writer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(view), _, _, Tracked(checkout)) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    let alias = queue.consumer();
    let first = {
        proof_with! { Tracked(&mut view) => Tracked(receipt0) }
        writer.offer(7)
    };
    proof_decl! { let ghost published0 = view@; }
    let second = {
        proof_with! { Tracked(&mut view) => Tracked(receipt1) }
        writer.offer(7)
    };
    proof_decl! {
        assert(first.is_ok() && second.is_ok());
        let tracked enq0 = receipt0.tracked_unwrap();
        let tracked enq1 = receipt1.tracked_unwrap();
        queue.issued_consumer_permissions(&consumer, &alias);
        assert(consumer.spsc_ready() && alias.spsc_ready());
        assert(enq0.ticket() == 0 && enq1.ticket() == 1);
        let ghost before = view@;
        ThreadView::contains_trans(before, published0, enq0.published_view());
        let tracked first_poll;
        let tracked d0;
        let tracked next;
    }
    let taken = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(checkout), Tracked(None)
            => (Tracked(d0), _, _, Tracked(next), Tracked(first_poll))
        }
        consumer.poll()
    };
    proof_decl! {
        assert(first_poll.position() == Some(0int));
        if taken.is_none() {
            let tracked empty = first_poll.spsc_empty(&consumer, before, view@);
            empty.excludes_visible(&enq0, before);
            assert(false);
        }
        d0.tracked_borrow().agrees_with(&enq0);
        assert(taken == Some(7u64));
        let ghost after_first = view@;
        ThreadView::contains_trans(after_first, before, enq1.published_view());
        let tracked peek;
        let tracked reserved;
    }
    let seen = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(next), Tracked(None)
            => (_, Tracked(reserved), Tracked(peek))
        }
        alias.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (v: u64) ensures v == *x { *x } })
    };
    proof_decl! {
        let ghost after_peek = view@;
        assert(peek.position() == Some(1int));
        if seen.is_none() {
            let tracked empty = peek.spsc_empty(&alias, after_first, after_peek);
            empty.excludes_visible(&enq1, after_first);
            assert(false);
        }
        let tracked hit = peek.spsc_publication(&alias, after_first, after_peek);
        hit.agrees_with(&enq1);
        assert(hit.ticket() != enq0.ticket());
        assert(seen == Some(7u64));
        let tracked poll;
        let tracked d1;
        let tracked end;
    }
    let last = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(reserved), Tracked(None)
            => (Tracked(d1), _, _, Tracked(end), Tracked(poll))
        }
        consumer.poll()
    };
    proof! {
        assert(poll.position() == Some(hit.ticket()));
        if last.is_none() {
            let tracked empty = poll.spsc_empty(&consumer, after_peek, view@);
            empty.excludes_retained(hit);
            ThreadView::contains_trans(empty.observed_from(), after_peek, hit.published_view());
            assert(false);
        }
        let tracked removed = d1.tracked_unwrap();
        hit.agrees_with_dequeue(&removed);
        assert(last == seen && removed.ticket() == 1);
        assert(view@.contains(hit.published_view()));
        assert(end.unwrap().published() == 2);
    }
    proof_decl! {
        let ghost after_last = view@;
        let tracked final_peek;
        let tracked unchanged;
    }
    let exhausted = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(end), Tracked(None)
            => (_, Tracked(unchanged), Tracked(final_peek))
        }
        alias.peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (v: u64) ensures v == *x { *x } })
    };
    proof! {
        assert(final_peek.position() == Some(2int));
        if exhausted.is_some() {
            let tracked extra = final_peek.spsc_publication(&alias, after_last, view@);
            extra.before_writer(&writer, create_open_invariant_credit(), before);
            assert(false);
        }
        assert(exhausted.is_none());
        assert(unchanged.unwrap().published() == 2);
    }
}

/// The predicate sees the first item of the successor chunk. Its evidence
/// remains usable at the next checkout after the first batch has released.
#[verus_verify(spinoff_prover)]
fn a_single_writer_drain_leaves_the_matching_publication_at_the_front() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked mut view;
        let tracked checkout;
        let tracked first;
        let tracked second;
    }
    let (_queue, mut writer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(view), _, _, Tracked(checkout)) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    let one = {
        proof_with! { Tracked(&mut view) => Tracked(first) }
        writer.offer(5)
    };
    proof_decl! { let ghost published = view@; }
    let two = {
        proof_with! { Tracked(&mut view) => Tracked(second) }
        writer.offer(17)
    };
    proof_decl! {
        assert(one.is_ok() && two.is_ok());
        let tracked head = first.tracked_unwrap();
        let tracked tail = second.tracked_unwrap();
        let ghost before = view@;
        ThreadView::contains_trans(before, published, head.published_view());
        let tracked deqs;
        let ghost items;
        let ghost stopped;
        let tracked next;
        let tracked miss;
        let tracked hit;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(checkout), Tracked(None)
                => (Tracked(deqs), _, _, Ghost(items), Ghost(stopped), Tracked(next), Tracked(miss), Tracked(hit))
        }
        consumer.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |x: &u64| -> (stop: bool) ensures stop == (*x == 17) { *x == 17 } },
            2,
        )
    };
    proof_decl! {
        let ghost after = view@;
        if miss.is_some() {
            let tracked stop = miss.tracked_unwrap();
            let tracked empty = stop.spsc_empty(&consumer, before, after);
            if count == 0 {
                empty.excludes_visible(&head, before);
            } else {
                empty.excludes_visible(&tail, before);
            }
            assert(false);
        }
        if count == 2 {
            deqs.tracked_borrow(1).agrees_with(&tail);
            assert(items[1] == 17u64);
            assert(false);
        }
        let tracked read = hit.tracked_unwrap();
        let tracked retained = read.spsc_publication(&consumer, before, after);
        if count == 0 {
            retained.agrees_with(&head);
            assert(stopped == Some(5u64));
            assert(false);
        }
        assert(count == 1);
        deqs.tracked_borrow(0).agrees_with(&head);
        assert(items[0] == 5 && view@.contains(head.published_view()));
        retained.agrees_with(&tail);
        assert(stopped == Some(17u64) && retained.ticket() == 1);
        assert(view@.contains(retained.published_view()));
        let tracked result;
        let tracked poll;
    }
    let last = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(next), Tracked(None)
                => (Tracked(result), _, _, _, Tracked(poll))
        }
        consumer.poll()
    };
    proof! {
        if last.is_none() {
            let tracked empty = poll.spsc_empty(&consumer, after, view@);
            empty.excludes_retained(retained);
            ThreadView::contains_trans(empty.observed_from(), after, retained.published_view());
            assert(false);
        }
        retained.agrees_with_dequeue(result.tracked_borrow());
        assert(last == Some(17u64));
    }
}

/// The first drain starts with the consumer's own view. A hit must acquire
/// the original release. A miss leaves the same item for the joined retry.
#[verus_verify(spinoff_prover)]
fn a_single_writer_drain_acquires_the_publication_or_preserves_it_for_retry() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked mut producer_view;
        let tracked mut consumer_view;
        let tracked idle;
        let tracked sent;
    }
    let (_queue, mut producer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(producer_view), Tracked(consumer_view), _, Tracked(idle)) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    let accepted = {
        proof_with! { Tracked(&mut producer_view) => Tracked(sent) }
        producer.offer(39)
    };
    proof_decl! {
        assert(accepted.is_ok());
        let tracked publication = sent.tracked_unwrap();
        assert(publication.ticket() == 0);
        let ghost before = consumer_view@;
        let tracked first;
        let ghost observed;
        let tracked next;
        let tracked stop;
    }
    let count = {
        proof_with! {
            Tracked(&mut consumer_view), Tracked(None), Tracked(idle), Tracked(None)
                => (Tracked(first), _, _, Ghost(observed), Tracked(next), Tracked(stop))
        }
        consumer.drain(|_x: u64| {}, 1)
    };
    if count == 1 {
        proof! {
            let tracked item = first.tracked_borrow(0);
            item.agrees_with(&publication);
            assert(observed[0] == 39 && next.unwrap().published() == 1);
            assert(consumer_view@.contains(publication.published_view()));
        }
        return;
    }
    proof_decl! {
        assert(count == 0 && next.unwrap().published() == 0);
        let tracked miss = stop.tracked_unwrap();
        let tracked empty = miss.spsc_empty(&consumer, before, consumer_view@);
        empty.excludes_visible(&publication, before);
        assert(!before.contains(publication.published_view()));
        ThreadView::join_contains(consumer_view@, producer_view@);
        let tracked mut joined = consumer_view.join(producer_view);
        let ghost ready = joined@;
        ThreadView::contains_trans(ready, producer_view@, publication.published_view());
        let tracked delivered;
        let ghost items;
        let tracked last;
        let tracked halted;
    }
    let retried = {
        proof_with! {
            Tracked(&mut joined), Tracked(None), Tracked(next), Tracked(None)
                => (Tracked(delivered), _, _, Ghost(items), Tracked(last), Tracked(halted))
        }
        consumer.drain(|_x: u64| {}, 1)
    };
    proof! {
        if retried == 0 {
            let tracked miss = halted.tracked_unwrap();
            miss.spsc_empty(&consumer, ready, joined@).excludes_visible(&publication, ready);
            assert(false);
        }
        delivered.tracked_borrow(0).agrees_with(&publication);
        assert(count + retried == 1 && items[0] == 39);
        assert(last.unwrap().published() == 1);
    }
}

/// The cap belongs to the queue that supplies both handles. Once a
/// producer checks out at the initial ticket, a two-item drain needs
/// two consecutive claims to remove both visible items.
#[verus_verify(spinoff_prover)]
fn a_one_item_claim_cap_preserves_the_single_writers_visible_prefix() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked idle;
        let tracked mut view = ViewSeen::new();
    }
    let queue = {
        proof_with! { Ghost(true) => (_, Tracked(idle)) }
        SpmcQueue::<u64>::new(2)
    }
    .with_max_consume_batch(1);
    let consumer = queue.consumer();
    proof! {
        assert(consumer.max_consume_batch_spec() == 1);
        queue.consumer_reservation(&consumer, idle.unwrap());
    }
    let attempt = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    if attempt.is_some() {
        let mut writer = attempt.unwrap();
        proof_decl! {
            writer.attach_spsc_from_queue(&queue, view@);
            let ghost start = writer.spsc_ticket();
            let tracked first;
            let tracked second;
        }
        let one = {
            proof_with! { Tracked(&mut view) => Tracked(first) }
            writer.offer(8)
        };
        proof_decl! { let ghost published = view@; }
        let two = {
            proof_with! { Tracked(&mut view) => Tracked(second) }
            writer.offer(31)
        };
        proof_decl! {
            assert(one.is_ok() && two.is_ok());
            let tracked a = first.tracked_unwrap();
            let tracked b = second.tracked_unwrap();
            assert(a.ticket() == start && b.ticket() == start + 1);
            let ghost ready = view@;
            ThreadView::contains_trans(ready, published, a.published_view());
            let tracked delivered;
            let ghost items;
            let tracked after;
            let tracked stop;
        }
        let count = {
            proof_with! {
                Tracked(&mut view), Tracked(None), Tracked(idle), Tracked(None)
                    => (Tracked(delivered), _, _, Ghost(items), Tracked(after), Tracked(stop))
            }
            consumer.drain(|_x: u64| {}, 2)
        };
        proof! {
            assert(after.unwrap().published() == count as int);
            if start == 0 {
                if count < 2 {
                    let tracked miss = stop.tracked_unwrap();
                    let tracked empty = miss.spsc_empty(&consumer, ready, view@);
                    if count == 0 {
                        empty.excludes_visible(&a, ready);
                    } else {
                        empty.excludes_visible(&b, ready);
                    }
                    assert(false);
                }
                delivered.tracked_borrow(0).agrees_with(&a);
                delivered.tracked_borrow(1).agrees_with(&b);
                assert(count == 2 && items[0] == 8 && items[1] == 31);
            }
        }
    }
}

/// Exercises growing & bounded `SpmcQueue` and `PointerSpmcQueue` multi-consumer operations:
/// `with_max_consume_batch`, `max_consume_batch`, `poll`, explicit-turbofish `peek_with::<u64>`,
/// `drain`, `drain_while` (strictly increasing tickets + `call_ensures` + stopped front witness),
/// `drain_all`, `clear`, `size_long`, and `is_empty`.
#[verus_verify(spinoff_prover)]
fn spmc_tagged_and_pointer_multi_consumer<T: CompactPointer>(p0: T, p1: T) {
    // 1. Growing SpmcQueue::new_with_handles(2): offer 4 items across chunks, consume via 2 cloned consumers.
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(c_view), Tracked(_birth), _) }
        SpmcQueue::<u64>::new_with_handles(2)
    };
    let consumer2 = consumer.clone();
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(consumer.spsc_ready() && consumer2.spsc_ready());
        assert(consumer.spsc_registry() == queue.spsc_registry());
        assert(consumer2.spsc_registry() == queue.spsc_registry());
        let tracked r0;
        let tracked r1;
        let tracked r2;
        let tracked r3;
    }
    let ok0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(10)
    };
    let ok1 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(20)
    };
    let ok2 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(30)
    };
    let ok3 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r3) }
        producer.offer(40)
    };
    proof_decl! {
        assert(ok0 == Ok(()) && ok1 == Ok(()) && ok2 == Ok(()) && ok3 == Ok(()));
        let tracked e0 = r0.tracked_unwrap();
        let tracked _e1 = r1.tracked_unwrap();
        let tracked _e2 = r2.tracked_unwrap();
        let tracked _e3 = r3.tracked_unwrap();
        let tracked mut c_view = c_view.join(p_view);
        let tracked d_poll_spsc;
        let tracked _d_poll_mp;
        let tracked _d_poll_head;
    }
    proof_decl! { let ghost before_size = c_view@; let ghost observed; }
    let q_sz = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => Ghost(observed) }
        queue.size_long()
    };
    proof! {
        assert(queue.sampled_size(observed, before_size, c_view@));
        assert(observed.count() == q_sz && !observed.is_bounded());
    }
    let _q_empty = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        queue.is_empty()
    };
    let c_sz = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        consumer.size_long()
    };
    let _c_empty = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        consumer.is_empty()
    };
    proof! {
        assert(q_sz < (1u64 << 63) && c_sz < (1u64 << 63));
    }

    // An unreserved consumer may encounter either a busy claim or a vacant front.
    proof_decl! { let ghost before_poll = c_view@; let tracked read; }
    let polled = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None), Tracked(None) => (Tracked(d_poll_spsc), Tracked(_d_poll_mp), Tracked(_d_poll_head), _, Tracked(read)) }
        consumer.poll()
    };
    proof! {
        assert(read.spsc_issued_for(&consumer, before_poll, c_view@));
        if polled.is_none() {
            assert(read.busy() != read.unavailable());
            if !read.busy() {
                let tracked empty = read.spsc_empty(&consumer, before_poll, c_view@);
                assert(read.position() == Some(empty.ticket()));
            }
        } else {
            let tracked d0 = d_poll_spsc.tracked_unwrap();
            assert(d0.registry() == queue.spsc_registry() && 0 <= d0.ticket());
            if d0.ticket() == 0 {
                d0.agrees_with(&e0);
                assert(polled == Some(10u64));
            }
        }
    }

    // Explicit single-type-arg turbofish peek_with::<u64> on cloned consumer #2.
    proof_decl! {
        let ghost peek_obs;
        let ghost before_peek = c_view@;
        let tracked peek;
    }
    let peeked = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None), Tracked(None) => (Ghost(peek_obs), _, Tracked(peek)) }
        consumer2
            .peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } })
    };
    proof! {
        assert(peek.spsc_issued_for(&consumer2, before_peek, c_view@));
        if peeked.is_none() {
            assert(peek.busy() != peek.unavailable());
        } else {
            let tracked hit = peek.spsc_publication(&consumer2, before_peek, c_view@);
            assert(peeked == Some(hit.item()));
            assert(c_view@.contains(hit.published_view()));
            let ghost r = peeked->Some_0;
            assert(peek_obs matches Some(item) && r == item);
        }
    }

    // Multi-consumer drain_while: strictly increasing tickets, call_ensures, stopped front witness.
    proof_decl! {
        let ghost before_drain = c_view@;
        let tracked terminal;
        let tracked predicate;
        let tracked dw_spsc;
        let tracked _dw_mp;
        let tracked _dw_head;
        let ghost dw_items;
        let ghost dw_stopped;
    }
    let dw_count = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None), Tracked(None) => (Tracked(dw_spsc), Tracked(_dw_mp), Tracked(_dw_head), Ghost(dw_items), Ghost(dw_stopped), _, Tracked(terminal), Tracked(predicate)) }
        consumer2.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |x: &u64| -> (stop: bool) ensures stop == (*x >= 30) { *x >= 30 } },
            4,
        )
    };
    proof! {
        assert(dw_count <= 4);
        assert(dw_items.len() == dw_count as int);
        if dw_count >= 2 {
            assert(dw_spsc[0].ticket() < dw_spsc[1].ticket());
            assert(dw_spsc[0].item() == dw_items[0] && dw_spsc[1].item() == dw_items[1]);
        }
        if dw_stopped is Some {
            let ghost si = dw_stopped->Some_0;
            assert(dw_count < 4 && si >= 30);
            let tracked read = predicate.tracked_borrow();
            let tracked hit = read.spsc_publication(&consumer2, before_drain, c_view@);
            assert(hit.item() == si && c_view@.contains(hit.published_view()));
            if dw_count > 0 {
                assert(dw_spsc[dw_count as int - 1].ticket() < hit.ticket());
            }
        } else if dw_count < 4 {
            let tracked read = terminal.tracked_borrow();
            assert(read.busy() != read.unavailable());
            if read.unavailable() {
                let tracked empty = read.spsc_empty(&consumer2, before_drain, c_view@);
                if dw_count > 0 {
                    assert(dw_spsc[dw_count as int - 1].ticket() < empty.ticket());
                }
            }
        }
        assert forall |i: int| 0 <= i < dw_count as int implies
            c_view@.contains((#[trigger] dw_spsc[i]).published_view()) by {};
    }

    // Multi-consumer drain + drain_all + clear.
    proof_decl! {
        let ghost before_dr = c_view@;
        let tracked dr_miss;
        let tracked _dr_spsc;
        let tracked _dr_mp;
        let tracked _dr_head;
        let ghost _dr_items;
    }
    let _dr = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None), Tracked(None) => (Tracked(_dr_spsc), Tracked(_dr_mp), Tracked(_dr_head), Ghost(_dr_items), _, Tracked(dr_miss)) }
        consumer.drain(|_x: u64| {}, 2)
    };
    proof_decl! {
        if _dr < 2 {
            assert(dr_miss.unwrap().spsc_stopped_during(&consumer, before_dr, c_view@));
        }
        let ghost before_da = c_view@;
        let tracked da_miss;
        let tracked _da_spsc;
        let tracked _da_mp;
        let tracked _da_head;
        let ghost _da_items;
    }
    let _da = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None), Tracked(None) => (Tracked(_da_spsc), Tracked(_da_mp), Tracked(_da_head), Ghost(_da_items), _, Tracked(da_miss)) }
        consumer.drain_all(|_x: u64| {})
    };
    proof! {
        if _da < u64::MAX {
            assert(da_miss.unwrap().spsc_stopped_during(&consumer, before_da, c_view@));
        }
    }
    let _cleared = {
        proof_with! { Tracked(None), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer2.clear()
    };

    // 2. SpmcQueue::new(2).with_max_consume_batch(2) and bounded SpmcQueue with_max_consume_batch(2).
    let q_batch = {
        proof_with! { Ghost(false) => (_, _) }
        SpmcQueue::<u64>::new(2)
    }
    .with_max_consume_batch(2);
    let b_lim = q_batch.max_consume_batch();
    let qb_consumer = q_batch.consumer();
    proof! {
        assert(b_lim == 2);
        assert(qb_consumer.spsc_ready() && qb_consumer.max_consume_batch_spec() == 2);
    }
    proof! { assert(4 < MAX_SIZE) by (compute); }
    let q_bounded = {
        proof_with! { => _ }
        SpmcQueue::<u64>::bounded(4)
    }
    .with_max_consume_batch(2);
    let b2_lim = q_bounded.max_consume_batch();
    let qb2_consumer = q_bounded.consumer();
    proof! {
        assert(b2_lim == 2);
        assert(qb2_consumer.spsc_ready() && qb2_consumer.requested_bounded_capacity() == Some(4));
    }

    // 3. PointerSpmcQueue::<T>::new_with_handles(2) + bounded_with_handles(4).
    proof_decl! {
        let tracked mut pp_view;
        let tracked mut pc_view;
        let tracked _pbirth;
    }
    let (_pq, mut pprod, pcons) = {
        proof_with! { Ghost(false) => (Tracked(pp_view), Tracked(pc_view), Tracked(_pbirth), _) }
        PointerSpmcQueue::<T>::new_with_handles(2)
    };
    let _pok0 = {
        proof_with! { Tracked(&mut pp_view) => _ }
        pprod.offer(p0)
    };
    let _pok1 = {
        proof_with! { Tracked(&mut pp_view) => _ }
        pprod.offer(p1)
    };
    proof_decl! { let tracked mut pc_view = pc_view.join(pp_view); let ghost _pobs; }
    let _ppeek = {
        proof_with! { Tracked(&mut pc_view), Tracked(None), Tracked(None), Tracked(None) => (Ghost(_pobs), _, _) }
        pcons.peek_with::<bool>(verus_exec_expr! { |_x: &T| -> (res: bool) ensures res { true } })
    };
    let _pdr = {
        proof_with! { Tracked(&mut pc_view), Tracked(None), Tracked(None), Tracked(None) => (_, _, _, _, _, _) }
        pcons.drain_all(|_x: T| {})
    };
    let _pclr = {
        proof_with! { Tracked(None), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        pcons.clear()
    };
}

/// A conditional drain retains its matching front. Clearing the same four visible
/// tickets under one claim crosses each link and returns the checkout at ticket four.
#[verus_verify(spinoff_prover)]
fn a_reserved_drain_returns_the_visible_prefix_before_the_matching_ticket(discard: bool) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial_idle;
    }
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial_idle)) }
        MpmcQueue::<u64>::new(2)
    }
    .with_max_consume_batch(2);
    let lim = queue.max_consume_batch();
    let producer = queue.producer();
    let consumer = queue.consumer();
    proof_decl! {
        assert(lim == 2);
        assert(initial_idle.is_some() && initial_idle.unwrap().published() == 0);
        queue.consumer_reservation(&consumer, initial_idle.unwrap());
        let tracked (session, mut budget, obs, head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let tracked r0;
        let tracked r1;
        let tracked r2;
        let tracked r3;
    }
    let o0 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r0) }
        producer.offer(11u64)
    };
    let o1 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r1) }
        producer.offer(22u64)
    };
    let o2 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r2) }
        producer.offer(33u64)
    };
    let o3 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r3) }
        producer.offer(44u64)
    };
    proof_decl! {
        assert(o0 == Ok(()) && o1 == Ok(()) && o2 == Ok(()) && o3 == Ok(()));
        ThreadView::contains_trans(view@, r2.completed_at(), r1.completed_at());
        ThreadView::contains_trans(view@, r1.completed_at(), r0.completed_at());
        ThreadView::contains_trans(view@, r0.completed_at(), r0.started_at());
        session.consumer_head_ready_monotonic(&head, r0.started_at(), view@);
        ThreadView::contains_refl(r0.completed_at());
        ThreadView::contains_refl(r1.completed_at());
        ThreadView::contains_refl(r2.completed_at());
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r0, 11u64, &r1, 22u64,
        );
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r1, 22u64, &r2, 33u64,
        );
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r2, 33u64, &r3, 44u64,
        );
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r3, 44u64, view@,
        );
        assert(r0.slot_position() == 0);
        assert(r1.slot_position() == 1);
        assert(r2.slot_position() == 2);
        assert(r3.slot_position() == 3);
        ThreadView::contains_refl(view@);
        let tracked mut pubs = MpPublications::empty();
        session.visible_offer(&consumer, &r0, 11u64, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r0, view@);
        session.visible_offer(&consumer, &r1, 22u64, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r1, view@);
        session.visible_offer(&consumer, &r2, 33u64, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r2, view@);
        session.visible_offer(&consumer, &r3, 44u64, view@);
        pubs.include(create_open_invariant_credit(), &consumer, &r3, view@);
        let ghost before = view@;
        let tracked deqs;
        let ghost items;
        let ghost stopped;
        let tracked next;
        let tracked miss;
        let tracked hit;
    }
    if discard {
        proof_decl! {
            let tracked receipt;
            let tracked returned;
        }
        let cleared = {
            proof_with! {
                Tracked(None), Tracked(Some((initial_idle.tracked_unwrap(), view))), Tracked(Some(&pubs)), Tracked(None)
                    => (_, Tracked(receipt), Tracked(returned))
            }
            consumer.clear()
        };
        proof_decl! {
            assert(cleared);
            receipt.expose(&consumer, cleared);
            assert(receipt.releases().contains_key(0usize));
            assert(!receipt.releases().contains_key(1usize) && receipt.refused_queue().is_none());
            assert(receipt.release_queue(0usize) == consumer.queue_id());
            assert(receipt.acquired_at(0usize) < receipt.releases()[0usize].stamp());
            let tracked batch = receipt.batch(0usize);
            assert(batch.start == 0 && batch.before.contains(before));
            let tracked release = batch.head.tracked_borrow();
            session.bind_head_observation(&consumer, release);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, release, before);
            assert(batch.end <= 4);
            if batch.count < 4 {
                assert(0 <= batch.end < 4);
                assert(pubs.visible(&consumer, batch.end, before));
                assert(false);
            }
            assert(batch.count == 4 && batch.end == 4);
            assert(batch.vacant.unwrap().unavailable() && batch.vacant.unwrap().position() == Some(4int));
            assert(receipt.releases()[0usize].spsc_progress().unwrap().0 == 4);
            assert(receipt.release_view(0usize).contains(batch.after));
            let tracked d0 = batch.multi.tracked_borrow(0);
            session.bind_dequeue(&consumer, d0);
            session.dequeued_matches_offer(create_open_invariant_credit(), d0, &r0, 11u64);
            assert(d0.position() == 0 && batch.items[0] == 11u64);
            assert(batch.after.contains(d0.published_view()));
            let tracked d1 = batch.multi.tracked_borrow(1);
            session.bind_dequeue(&consumer, d1);
            session.dequeued_matches_offer(create_open_invariant_credit(), d1, &r1, 22u64);
            assert(d1.position() == 1 && batch.items[1] == 22u64);
            assert(batch.after.contains(d1.published_view()));
            let tracked d2 = batch.multi.tracked_borrow(2);
            session.bind_dequeue(&consumer, d2);
            session.dequeued_matches_offer(create_open_invariant_credit(), d2, &r2, 33u64);
            assert(d2.position() == 2 && batch.items[2] == 33u64);
            assert(batch.after.contains(d2.published_view()));
            let tracked d3 = batch.multi.tracked_borrow(3);
            session.bind_dequeue(&consumer, d3);
            session.dequeued_matches_offer(create_open_invariant_credit(), d3, &r3, 44u64);
            assert(d3.position() == 3 && batch.items[3] == 44u64);
            assert(batch.after.contains(d3.published_view()));
            assert(!batch.multi.contains_key(4));
            let tracked (idle, mut after) = returned.tracked_unwrap();
            assert(idle.published() == 4 && after@.contains(batch.after));
            session.consumer_head_ready_monotonic(&head, before, after@);
            let ghost emptied = after@;
            let tracked observation;
            let tracked final_idle;
            let tracked read;
        }
        let again = {
            proof_with! {
                Tracked(&mut after), Tracked(None), Tracked(Some(idle)), Tracked(None)
                    => (_, _, Tracked(observation), Tracked(final_idle), Tracked(read))
            }
            consumer.poll()
        };
        proof! {
            if again.is_some() {
                let tracked read_head = observation.tracked_unwrap();
                session.bind_head_observation(&consumer, &read_head);
                session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &read_head, emptied);
                assert(false);
            }
            assert(again.is_none() && final_idle.unwrap().published() == 4);
            assert(!read.busy() && read.unavailable() && read.position() == Some(4int));
        }
        return;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial_idle), Tracked(Some(pubs))
                => (_, Tracked(deqs), _, Ghost(items), Ghost(stopped), Tracked(next), Tracked(miss), Tracked(hit))
        }
        consumer.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |x: &u64| -> (stop: bool) ensures stop == (*x == 44) { *x == 44 } },
            4,
        )
    };
    proof_decl! {
        if count < 4 {
            assert(0 <= (count as int) < 4);
            assert(pubs.visible(&consumer, count as int, before));
            assert(miss.is_none());
            assert(stopped.is_some());
            assert(pubs.item(count as int) == stopped);
            assert(stopped == Some(44u64));
        }
        if count == 4 {
            let tracked last = deqs.tracked_borrow(3);
            session.bind_dequeue(&consumer, last);
            session.dequeued_matches_offer(create_open_invariant_credit(), last, &r3, 44u64);
            assert(items[3] == 44u64);
            assert(false);
        }
        assert(count == 3);
        assert(next.unwrap().published() == 3);
        assert(stopped == Some(44u64));
        let tracked receipt_0 = deqs.tracked_borrow(0);
        session.bind_dequeue(&consumer, receipt_0);
        session.dequeued_matches_offer(create_open_invariant_credit(), deqs.tracked_borrow(0), &r0, 11u64);
        assert(items[0] == 11u64);
        let tracked receipt_1 = deqs.tracked_borrow(1);
        session.bind_dequeue(&consumer, receipt_1);
        session.dequeued_matches_offer(create_open_invariant_credit(), deqs.tracked_borrow(1), &r1, 22u64);
        assert(items[1] == 22u64);
        let tracked receipt_2 = deqs.tracked_borrow(2);
        session.bind_dequeue(&consumer, receipt_2);
        session.dequeued_matches_offer(create_open_invariant_credit(), deqs.tracked_borrow(2), &r2, 33u64);
        assert(items[2] == 33u64);
        assert(view@.contains(deqs[2].published_view()));
        assert(deqs[2].published_view() == r2.completed_at());
        let tracked retained = hit.tracked_unwrap();
        assert(retained.position() == Some(3int) && retained.item() == Some(44u64));
        session.acquired_offer(
            create_open_invariant_credit(), &consumer, &retained, &r3, 44u64, before, view@,
        );
        let tracked from_stop = retained.project(create_open_invariant_credit(), &consumer, before, view@);
        assert(view@.contains(from_stop.completed_at()));
        let tracked released;
    }
    let matching = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(next), Tracked(Some(&from_stop))
                => (_, _, _, Tracked(released), _)
        }
        consumer.poll()
    };
    proof! {
        assert(matching == Some(44u64));
        assert(released.unwrap().published() == 4);
    }
}

/// Exercises growing & bounded `MpmcQueue` and `PointerMpmcQueue` multi-consumer operations:
/// `with_max_consume_batch(2)` multi-batch draining, strictly increasing `MpDequeue::position()`,
/// inter-call `head_observation_order`, and positive `MpCycleBudget` replenishment via ONLY `pub`
/// APIs (`#110` Q5->Q6 handoff).
#[verus_verify(spinoff_prover)]
fn mpmc_multi_consumer_batching_and_budget_replenishment<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! {
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked initial_idle;
    }
    // Consumer positions stay exclusive through peek and two polls, then pass to shared handles.
    let queue = {
        proof_with! { Ghost(true) => (Tracked(start), Tracked(initial_idle)) }
        MpmcQueue::<u64>::new(2)
    }
    .with_max_consume_batch(2);
    let lim = queue.max_consume_batch();
    let producer = queue.producer();
    let consumer = queue.consumer();
    let consumer2 = consumer.clone();
    proof_decl! {
        assert(lim == 2);
        assert(initial_idle.is_some() && initial_idle.unwrap().published() == 0);
        queue.consumer_reservation(&consumer, initial_idle.unwrap());
        assert(consumer2 == consumer);
        let tracked (session, mut budget, mut obs, mut head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        session.bind_cloned_consumer(&consumer, &consumer2);
        let tracked r0;
        let tracked r1;
        let tracked r2;
        let tracked r3;
    }
    let o0 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r0) }
        producer.offer(11u64)
    };
    let o1 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r1) }
        producer.offer(22u64)
    };
    let o2 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r2) }
        producer.offer(33u64)
    };
    let o3 = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r3) }
        producer.offer(44u64)
    };
    proof_decl! {
        assert(o0 == Ok(()) && o1 == Ok(()) && o2 == Ok(()) && o3 == Ok(()));
        ThreadView::contains_trans(view@, r2.completed_at(), r1.completed_at());
        ThreadView::contains_trans(view@, r1.completed_at(), r0.completed_at());
        ThreadView::contains_trans(view@, r0.completed_at(), r0.started_at());
        session.consumer_head_ready_monotonic(&head, r0.started_at(), view@);
        ThreadView::contains_refl(r0.completed_at());
        ThreadView::contains_refl(r1.completed_at());
        ThreadView::contains_refl(r2.completed_at());
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r0, 11u64, &r1, 22u64,
        );
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r1, 22u64, &r2, 33u64,
        );
        session.fifo_order_offer_offer(
            create_open_invariant_credit(), &r2, 33u64, &r3, 44u64,
        );
        session.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r3, 44u64, view@,
        );
        assert(r0.slot_position() == 0);
        assert(r1.slot_position() == 1);
        assert(r2.slot_position() == 2);
        assert(r3.slot_position() == 3);
        let ghost before_peek = view@;
        session.visible_offer(&consumer, &r0, 11u64, view@);
        let tracked peek_idle;
        let ghost first_seen;
    }
    let first = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(initial_idle), Tracked(Some(&r0))
                => (Ghost(first_seen), Tracked(peek_idle), _)
        }
        consumer
            .peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } })
    };
    proof_decl! {
        assert(first == Some(11u64));
        assert(first_seen == Some(11u64));
        assert(peek_idle.unwrap().published() == 0);
        ThreadView::contains_trans(view@, before_peek, r0.completed_at());
        session.visible_offer(&consumer, &r0, 11u64, view@);
        session.observer_ready_monotonic(&obs, before_peek, view@);
        session.consumer_head_ready_monotonic(&head, before_peek, view@);
        let ghost before_poll = view@;
        let tracked first_idle;
        let tracked _p_spsc;
        let tracked p_deq_opt;
        let tracked p_head_opt;
    }

    // Authenticate the public result and replenish the cycle budget from its head release.
    let c0 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(peek_idle), Tracked(Some(&r0))
                => (Tracked(_p_spsc), Tracked(p_deq_opt), Tracked(p_head_opt), Tracked(first_idle), _)
        }
        consumer.poll()
    };
    proof_decl! {
        let ghost after_poll = view@;
        assert(c0 == Some(11u64));
        assert(first_idle.unwrap().published() == 1);
        let tracked deq0 = p_deq_opt.tracked_unwrap();
        let tracked head_obs0 = p_head_opt.tracked_unwrap();
        session.bind_dequeue(&consumer, &deq0);
        session.bind_head_observation(&consumer, &head_obs0);
        assert(deq0.position() == r0.slot_position());
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq0, &r0, 11u64);
        let ghost f1 = head_obs0.position();
        assert(f1 == 2 * (deq0.position() + 1) && f1 >= 2);
        session.head_observation_after_observer(
            create_open_invariant_credit(), &obs, &head_obs0, before_poll,
        );
        session.observer_ready_monotonic(&obs, before_poll, view@);
        session.consumer_head_ready_monotonic(&head, before_poll, view@);
        let tracked ho0_copy = session.clone_head_observation(
            create_open_invariant_credit(), &head_obs0, &obs, view@,
        );
        obs = session.advance_observer(create_open_invariant_credit(), obs, ho0_copy, view@);
        let ghost pre_budget = budget.remaining();
        let tracked extra = session.slide_cycle_floor_sole(
            create_open_invariant_credit(), &mut obs, &mut head, f1, view@,
        );
        assert(extra.remaining() == f1 as nat && extra.remaining() > 0);
        budget.join_for(&session, extra);
        assert(budget.remaining() == pre_budget + f1 as nat);
        ThreadView::contains_trans(view@, before_poll, before_peek);
        ThreadView::contains_trans(view@, before_peek, r1.completed_at());
        session.visible_offer(&consumer2, &r1, 22u64, view@);
        let tracked second_idle;
        let tracked second_receipt;
    }
    let second = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(first_idle), Tracked(Some(&r1))
                => (_, Tracked(second_receipt), _, Tracked(second_idle), _)
        }
        consumer2.poll()
    };
    proof_decl! {
        assert(second == Some(22u64));
        assert(second_idle.unwrap().published() == 2);
        let tracked deq1 = second_receipt.tracked_unwrap();
        assert(deq1.position() == r1.slot_position());
        session.bind_dequeue(&consumer2, &deq1);
        session.dequeued_matches_offer(create_open_invariant_credit(), &deq1, &r1, 22u64);
        session.observer_ready_monotonic(&obs, after_poll, view@);
        let ghost after_second = view@;
        let tracked last;
    }
    // Leave two deliverable items and a stop item for the next claim.
    let offered = {
        proof_with! { Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(last) }
        producer.offer(55u64)
    };
    proof_decl! {
        assert(offered == Ok(()));
        ThreadView::contains_trans(view@, after_second, after_poll);
        let tracked sharing = consumer.share_consumption(
            create_open_invariant_credit(), second_idle.tracked_unwrap(),
        );
        let tracked pass = sharing.borrow();
        let ghost before_dw = view@;
        let tracked _dw_spsc;
        let tracked dw_mp;
        let tracked dw_head_opt;
        let ghost dw_items;
        let ghost dw_stopped;
        let tracked dw_hit;
    }
    let dw_n = {
        proof_with! { Tracked(&mut view), Tracked(Some(pass)), Tracked(None), Tracked(None) => (Tracked(_dw_spsc), Tracked(dw_mp), Tracked(dw_head_opt), Ghost(dw_items), Ghost(dw_stopped), _, _, Tracked(dw_hit)) }
        consumer2.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |x: &u64| -> (stop: bool) ensures stop == (*x >= 55) { *x >= 55 } },
            5,
        )
    };
    proof! {
        assert(dw_n <= 5 && dw_items.len() == dw_n as int);
        if dw_n >= 2 {
            assert(dw_mp[0].position() < dw_mp[1].position());
            assert(dw_mp[0].item() == dw_items[0] && dw_mp[1].item() == dw_items[1]);
        }
        if dw_stopped is Some {
            let ghost si = dw_stopped->Some_0;
            assert(dw_n < 5 && si >= 55);
            let tracked retained = dw_hit.tracked_unwrap();
            assert(retained.item() == Some(si) && retained.position().is_some());
            let tracked observed = retained.project(create_open_invariant_credit(), &consumer2, before_dw, view@);
            assert(view@.contains(observed.completed_at()));
        }
        if dw_n > 0 {
            let tracked ho_dw = dw_head_opt.tracked_unwrap();
            session.bind_head_observation(&consumer2, &ho_dw);
            ThreadView::contains_trans(ho_dw.release_before().unwrap(), before_dw, after_poll);
            ThreadView::contains_trans(ho_dw.release_before().unwrap(), after_poll, head_obs0.seen_at());
            session.head_observation_order(create_open_invariant_credit(), &head_obs0, &ho_dw);
            assert(head_obs0.position() <= ho_dw.prior_position().unwrap());
            assert(ho_dw.prior_position().unwrap() <= 2 * dw_mp[0].position());
            assert(deq0.position() < dw_mp[0].position());
        }
    }

    // Explicit turbofish peek_with::<u64>, drain, drain_all, clear on MpmcQueue.
    proof_decl! { let ghost mp_peek_obs; }
    let mp_peeked = {
        proof_with! { Tracked(&mut view), Tracked(Some(pass)), Tracked(None), Tracked(None) => (Ghost(mp_peek_obs), _, _) }
        consumer
            .peek_with::<u64>(verus_exec_expr! { |x: &u64| -> (res: u64) ensures res == *x { *x } })
    };
    proof! {
        if mp_peeked is Some {
            assert(mp_peek_obs == Some(mp_peeked->Some_0));
        }
    }
    let _dr = {
        proof_with! { Tracked(&mut view), Tracked(Some(pass)), Tracked(None), Tracked(None) => (_, _, _, _, _, _) }
        consumer.drain(|_x: u64| {}, 2)
    };
    let _da = {
        proof_with! { Tracked(&mut view), Tracked(Some(pass)), Tracked(None), Tracked(None) => (_, _, _, _, _, _) }
        consumer2.drain_all(|_x: u64| {})
    };
    let _clr = {
        proof_with! { Tracked(Some(pass)), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        consumer.clear()
    };

    // 2. Bounded MpmcQueue with max_consume_batch == 2 + live MP session.
    proof_decl! {
        assert(4 < MAX_SIZE) by (compute);
        let tracked b_start;
    }
    let bq = {
        proof_with! { => Tracked(b_start) }
        MpmcQueue::<u64>::bounded(4)
    }
    .with_max_consume_batch(2);
    let bp = bq.producer();
    let bc = bq.consumer();
    proof_decl! {
        let tracked (bsess, mut bbud, bobs, _bhead, mut bview) = bq.start_live_mp_bounded(4, b_start);
        bsess.bind_producer(&bq, &bp);
        bsess.bind_consumer(&bq, &bc);
        let tracked _br;
    }
    let _bo = {
        proof_with! { Tracked(&bsess), Tracked(&bobs), Tracked(&mut bbud), Tracked(&mut bview) => Tracked(_br) }
        bp.offer(77u64)
    };
    let _bpolled = {
        proof_with! { Tracked(&mut bview), Tracked(None), Tracked(None), Tracked(None) => (_, _, _, _, _) }
        bc.poll()
    };

    // 3. PointerMpmcQueue::<T>::new_with_handles(2) multi-consumer poll, peek_with, drain_all, clear.
    proof_decl! { let tracked pstart; }
    let (pq, pp, pc) = {
        proof_with! { Ghost(false) => (_, _, Tracked(pstart), _) }
        PointerMpmcQueue::<T>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (psess, mut pbud, pobs, _phead, mut pview) = pq.start_live_mp_growing(0, pstart);
        psess.bind_producer(&pq, &pp);
        psess.bind_consumer(&pq, &pc);
        let tracked _pr0;
        let tracked _pr1;
        let ghost _pp_obs;
    }
    let _po0 = {
        proof_with! { Tracked(&psess), Tracked(&pobs), Tracked(&mut pbud), Tracked(&mut pview) => Tracked(_pr0) }
        pp.offer(p0)
    };
    let _po1 = {
        proof_with! { Tracked(&psess), Tracked(&pobs), Tracked(&mut pbud), Tracked(&mut pview) => Tracked(_pr1) }
        pp.offer(p1)
    };
    let _ppk = {
        proof_with! { Tracked(&mut pview), Tracked(None), Tracked(None), Tracked(None) => (Ghost(_pp_obs), _, _) }
        pc.peek_with::<bool>(verus_exec_expr! { |_x: &T| -> (res: bool) ensures res { true } })
    };
    let _ppoll = {
        proof_with! { Tracked(&mut pview), Tracked(None), Tracked(None), Tracked(None) => (_, _, _, _, _) }
        pc.poll()
    };
    let _pda = {
        proof_with! { Tracked(&mut pview), Tracked(None), Tracked(None), Tracked(None) => (_, _, _, _, _, _) }
        pc.drain_all(|_x: T| {})
    };
    let _pclr = {
        proof_with! { Tracked(None), Tracked(None), Tracked(None), Tracked(None) => (_, _, _) }
        pc.clear()
    };
}

/// Exercises `MpscQueue` and `PointerMpscQueue` single-consumer contracts (`peek` with held-front
/// authentication, `poll` + positive cycle-budget replenishment, `QueuedBatch::{of, next}`,
/// `drain_while` with stopped front authentication, `drain_to` and `drain_to_inspect` into a
/// verified `Producer<T, Multi, S>` `SinkPush` target, and `clear`).
#[verus_verify(spinoff_prover)]
fn mpsc_single_consumer_and_verified_mp_sink_transfer<T: CompactPointer>(p0: T, p1: T) {
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked _src_pv;
        let tracked src_cv;
        let tracked src_start;
    }
    // 1. Source MpscQueue<u64> (growing) + destination MpmcQueue<u64> (SinkPush target).
    let (src_q, src_prod, mut src_cons) = {
        proof_with! { Ghost(false) => (Tracked(_src_pv), Tracked(src_cv), Tracked(src_start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (sess, mut budget, mut obs, mut head, mp_view) =
            src_q.start_live_mp_growing(0, src_start);
        sess.bind_producer(&src_q, &src_prod);
        sess.bind_consumer(&src_q, &src_cons);
        let ghost pre_join_c = src_cv@;
        let ghost pre_join_mp = mp_view@;
        let tracked mut view = src_cv.join(mp_view);
        ThreadView::join_contains(pre_join_c, pre_join_mp);
        src_cons.mp_attached_later(pre_join_c, view@);
        sess.observer_ready_monotonic(&obs, pre_join_mp, view@);
        sess.consumer_head_ready_monotonic(&head, pre_join_mp, view@);
        let tracked r0;
        let tracked r1;
        let tracked r2;
        let tracked r3;
        let tracked r4;
    }
    let o0 = {
        proof_with! { Tracked(&sess), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r0) }
        src_prod.offer(100)
    };
    let o1 = {
        proof_with! { Tracked(&sess), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r1) }
        src_prod.offer(200)
    };
    let o2 = {
        proof_with! { Tracked(&sess), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r2) }
        src_prod.offer(300)
    };
    let o3 = {
        proof_with! { Tracked(&sess), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r3) }
        src_prod.offer(400)
    };
    let o4 = {
        proof_with! { Tracked(&sess), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(r4) }
        src_prod.offer(500)
    };
    proof_decl! {
        assert(o0 == Ok(()) && o1 == Ok(()) && o2 == Ok(()) && o3 == Ok(()) && o4 == Ok(()));
        ThreadView::contains_trans(view@, r3.completed_at(), r2.completed_at());
        ThreadView::contains_trans(view@, r2.completed_at(), r1.completed_at());
        ThreadView::contains_trans(view@, r1.completed_at(), r0.completed_at());
        ThreadView::contains_trans(view@, r0.completed_at(), r0.started_at());
        src_cons.mp_attached_later(r0.started_at(), view@);
        sess.consumer_head_ready_monotonic(&head, r0.started_at(), view@);
        ThreadView::contains_refl(r0.completed_at());
        ThreadView::contains_refl(r1.completed_at());
        ThreadView::contains_refl(r2.completed_at());
        ThreadView::contains_refl(r3.completed_at());
        sess.fifo_order_offer_offer(
            create_open_invariant_credit(), &r0, 100u64, &r1, 200u64,
        );
        sess.fifo_order_offer_offer(
            create_open_invariant_credit(), &r1, 200u64, &r2, 300u64,
        );
        sess.fifo_order_offer_offer(
            create_open_invariant_credit(), &r2, 300u64, &r3, 400u64,
        );
        sess.fifo_order_offer_offer(
            create_open_invariant_credit(), &r3, 400u64, &r4, 500u64,
        );
        sess.offer_position_budget_bound(
            create_open_invariant_credit(), &head, &budget, &r4, 500u64, view@,
        );
        assert(r0.slot_position() == 0);
        assert(src_cons.mp_consumed() == 0);
        sess.visible_offer(&src_cons, &r0, 100u64, view@);
        let ghost before_peek = view@;
    }

    // The first visible ticket is returned without advancing the head.
    proof_decl! { let ghost c_before_peek = src_cons; }
    {
        let peeked = {
            proof_with! { Tracked(&mut view), Tracked(Some(&r0)) => (_, _, _) }
            src_cons.peek()
        };
        proof! {
            sess.bind_same_consumer(&c_before_peek, &src_cons);
            assert(peeked.is_some() && *peeked->Some_0 == 100u64);
            assert(src_cons.mp_consumed() == 0);
            assert(src_cons.mp_held_peek() && src_cons.mp_held_item() == Some(*peeked->Some_0));
            sess.mp_held_matches_offer(
                create_open_invariant_credit(), &src_cons, &r0, 100u64, view@,
            );
        }
    }

    // The following poll consumes this same ticket and replenishes the budget.
    proof_decl! {
        ThreadView::contains_trans(view@, before_peek, r0.completed_at());
        sess.visible_offer(&src_cons, &r0, 100u64, view@);
        let ghost c_before_poll = src_cons;
        let ghost before_poll = view@;
        sess.observer_ready_monotonic(&obs, before_peek, before_poll);
        sess.consumer_head_ready_monotonic(&head, before_peek, before_poll);
        let tracked _p_spsc;
        let tracked _p_emp;
        let tracked p_mp_deq;
        let tracked p_mp_head;
    }
    let polled = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&r0))
                => (Tracked(_p_spsc), Tracked(_p_emp), Tracked(p_mp_deq), Tracked(p_mp_head), _)
        }
        src_cons.poll()
    };
    proof! {
        assert(polled == Some(100u64));
        assert(src_cons.mp_consumed() == 1);
        assert(p_mp_deq.unwrap().position() == r0.slot_position());
        sess.bind_same_consumer(&c_before_poll, &src_cons);
        let tracked deq = p_mp_deq.tracked_unwrap();
        let tracked ho = p_mp_head.tracked_unwrap();
        sess.bind_dequeue(&src_cons, &deq);
        sess.dequeued_matches_offer(create_open_invariant_credit(), &deq, &r0, 100u64);
        assert(view@.contains(deq.published_view()));
        sess.bind_head_observation(&src_cons, &ho);
        assert(ho.position() == 2 * (deq.position() + 1) && ho.position() >= 2);
        ThreadView::contains_refl(before_poll);
        ThreadView::contains_refl(view@);
        sess.head_observation_after_observer(create_open_invariant_credit(), &obs, &ho, before_poll);
        sess.observer_ready_monotonic(&obs, before_poll, view@);
        sess.consumer_head_ready_monotonic(&head, before_poll, view@);
        let tracked ho_copy = sess.clone_head_observation(
            create_open_invariant_credit(), &ho, &obs, view@,
        );
        obs = sess.advance_observer(create_open_invariant_credit(), obs, ho_copy, view@);
        let tracked extra = sess.slide_cycle_floor_sole(
            create_open_invariant_credit(), &mut obs, &mut head, ho.position(), view@,
        );
        assert(extra.remaining() == ho.position() as nat && extra.remaining() > 0);
        budget.join_for(&sess, extra);
    }

    // Stop before the third ticket and authenticate the retained occurrence.
    proof_decl! {
        let ghost c_before_dw = src_cons;
        let ghost before_dw = view@;
        ThreadView::contains_trans(before_poll, before_peek, r1.completed_at());
        ThreadView::contains_trans(before_poll, before_peek, r2.completed_at());
        ThreadView::contains_trans(before_dw, before_poll, r1.completed_at());
        ThreadView::contains_trans(before_dw, before_poll, r2.completed_at());
        sess.visible_offer(&src_cons, &r1, 200u64, before_dw);
        sess.visible_offer(&src_cons, &r2, 300u64, before_dw);
        let tracked mut pubs = MpPublications::empty();
        pubs.include(create_open_invariant_credit(), &src_cons, &r1, before_dw);
        pubs.include(create_open_invariant_credit(), &src_cons, &r2, before_dw);
        let ghost dw_tr;
        let tracked dw_mp_deqs;
        let tracked miss;
        let tracked hit;
    }
    let dw_n = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&pubs))
                => (_, Ghost(dw_tr), _, Tracked(dw_mp_deqs), _, Tracked(miss), Tracked(hit))
        }
        src_cons.drain_while(
            |_x: u64| {},
            verus_exec_expr! { |x: &u64| -> (stop: bool) ensures stop == (*x >= 300) { *x >= 300 } },
            3,
        )
    };
    proof! {
        sess.bind_same_consumer(&c_before_dw, &src_cons);
        if dw_n > 1 {
            let tracked third = dw_mp_deqs.tracked_borrow(1);
            sess.bind_dequeue(&src_cons, third);
            sess.dequeued_matches_offer(create_open_invariant_credit(), third, &r2, 300u64);
            assert(dw_tr.checked[1].1 == 300u64 && !dw_tr.checked[1].2);
            let ghost v = choose |v: &u64| *v == dw_tr.checked[1].1
                && #[trigger] call_ensures(dw_tr.checked[1].0, (v,), dw_tr.checked[1].2);
            assert(false);
        }
        assert(pubs.visible(&c_before_dw, 1 + dw_n as int, before_dw));
        assert(miss.is_none());
        assert(dw_tr.checked.len() == dw_n as int + 1);
        assert(src_cons.mp_held_peek() && src_cons.mp_held_item() == Some(dw_tr.checked[dw_n as int].1));
        if dw_n == 0 {
            sess.mp_held_matches_offer(create_open_invariant_credit(), &src_cons, &r1, 200u64, view@);
            assert(dw_tr.checked[0].1 == 200u64 && dw_tr.checked[0].2);
            let ghost v = choose |v: &u64| *v == dw_tr.checked[0].1
                && #[trigger] call_ensures(dw_tr.checked[0].0, (v,), dw_tr.checked[0].2);
            assert(false);
        }
        assert(dw_n == 1);
        let tracked second = dw_mp_deqs.tracked_borrow(0);
        sess.bind_dequeue(&src_cons, second);
        sess.dequeued_matches_offer(create_open_invariant_credit(), second, &r1, 200u64);
        assert(view@.contains(second.published_view()));
        assert(dw_tr.deliveries[0].1 == 200u64);
        sess.mp_held_matches_offer(create_open_invariant_credit(), &src_cons, &r2, 300u64, view@);
        assert(view@.contains(r2.completed_at()) && view@.contains(r2.started_at()));
        assert(dw_tr.checked[1].1 == 300u64);
        assert(hit.unwrap().position() == Some(2int) && hit.unwrap().item() == Some(300u64));
        sess.acquired_offer(
            create_open_invariant_credit(), &c_before_dw, hit.tracked_borrow(), &r2, 300u64, before_dw, view@,
        );
        let tracked retained = hit.tracked_unwrap();
        retained.same_consumer(&c_before_dw, &src_cons, before_dw, view@);
        let tracked from_stop = retained.project(create_open_invariant_credit(), &src_cons, before_dw, view@);
        assert(from_stop.slot_position() == 2 && from_stop.item() == Some(300u64));
    }

    // QueuedBatch::{of, next} on MpscQueue consumer.
    proof_decl! { let ghost c_before_qb = src_cons; }
    let mut qb = {
        proof_with! { Tracked(&mut view), Tracked(None) => _ }
        QueuedBatch::of(&src_cons)
    };
    let _qb_item = {
        proof_with! { Tracked(&mut view), Tracked(None) => (_, _, _, _) }
        qb.next(&mut src_cons)
    };
    proof! { sess.bind_same_consumer(&c_before_qb, &src_cons); }

    // Verified SinkPush<u64> for Producer<u64, Multi, TaggedSlot<u64>> via drain_to & drain_to_inspect!
    proof_decl! { let tracked dst_start; }
    let (dst_q, mut dst_prod, dst_cons) = {
        proof_with! { Ghost(false) => (_, _, Tracked(dst_start), _) }
        MpmcQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (dst_sess, dst_bud, dst_obs, _dst_head, dst_init_v) =
            dst_q.start_live_mp_growing(0, dst_start);
        dst_sess.bind_producer(&dst_q, &dst_prod);
        dst_sess.bind_consumer(&dst_q, &dst_cons);
        let ghost pre_dst_join_src = view@;
        let ghost pre_dst_join_dst = dst_init_v@;
        let tracked mut view = view.join(dst_init_v);
        ThreadView::join_contains(pre_dst_join_src, pre_dst_join_dst);
        src_cons.mp_attached_later(pre_dst_join_src, view@);
        dst_sess.observer_ready_monotonic(&dst_obs, pre_dst_join_dst, view@);
        dst_prod.shared_handle_has_no_mp_sink();
        dst_prod.attach_mp_sink(dst_sess, dst_obs, dst_bud, view@);
        let ghost init_dst_prod = dst_prod;
        let tracked _dt_spsc;
        let ghost dt_tr;
        let tracked _dt_emp;
        let tracked dt_mp_deqs;
        let tracked _dt_mp_head;
    }
    let moved1 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None) => (Tracked(_dt_spsc), Ghost(dt_tr), Tracked(_dt_emp), Tracked(dt_mp_deqs), Tracked(_dt_mp_head), _, _, _)
        }
        src_cons.drain_to(&mut dst_prod, 2)
    };
    proof_decl! {
        let ghost moved1_items = Seq::new(moved1 as nat, |i: int| dt_mp_deqs[i].item());
        mp_producer_transfer_published_views(init_dst_prod, dst_prod, moved1_items, dt_tr, view@);
        if moved1 > 0 {
            let ghost last = moved1 - 1;
            let ghost source = dt_mp_deqs[last].published_view();
            let ghost target = dst_prod.mp_sink_receipt_at(init_dst_prod.mp_sink_count() as int + last).unwrap();
            assert(view@.contains(source));
            assert(target.started_at().contains(source));
            assert(view@.contains(target.completed_at()));
        }
        assert(dst_prod.mp_sink_count() == moved1 as nat);
        let ghost init_dst_prod2 = dst_prod;
        let tracked _dti_spsc;
        let ghost dti_tr;
        let ghost dti_ins;
        let tracked _dti_emp;
        let tracked dti_mp_deqs;
        let tracked _dti_mp_head;
    }
    let moved2 = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None) => (Tracked(_dti_spsc), Ghost(dti_tr), Ghost(dti_ins), Tracked(_dti_emp), Tracked(dti_mp_deqs), Tracked(_dti_mp_head), _, _, _)
        }
        src_cons.drain_to_inspect(&mut dst_prod, |_x: &u64| {}, 2)
    };
    proof_decl! {
        let ghost moved2_items = Seq::new(moved2 as nat, |i: int| dti_mp_deqs[i].item());
        mp_producer_transfer_publishes(init_dst_prod2, dst_prod, moved2_items);
        mp_producer_transfer_published_views(init_dst_prod2, dst_prod, moved2_items, dti_tr, view@);
        if moved2 > 0 {
            let ghost last = moved2 - 1;
            let ghost source = dti_mp_deqs[last].published_view();
            let ghost target = dst_prod.mp_sink_receipt_at(init_dst_prod2.mp_sink_count() as int + last).unwrap();
            assert(view@.contains(source));
            assert(target.started_at().contains(source));
            assert(view@.contains(target.completed_at()));
        }
        assert(dst_prod.mp_sink_count() == (moved1 + moved2) as nat);
        let ghost pre_detach = dst_prod;
        if moved1 > 0 {
            let ghost idx0 = init_dst_prod.mp_sink_count() as int + 0;
            assert(idx0 == 0);
            assert(init_dst_prod2.mp_sink_receipt_at(idx0) matches Some(r)
                && init_dst_prod.mp_sink_session().published_offer(&r, moved1_items[0]));
            assert(pre_detach.mp_sink_receipt_at(0) == init_dst_prod2.mp_sink_receipt_at(0));
        }
        assert(dti_ins.inspected.len() == moved2 as int + (if dti_tr.refused.is_some() { 1int } else { 0int }));
        let tracked (dst_sess_back, _dst_obs_back, _dst_bud_back, dst_rcpts) = dst_prod.detach_mp_sink();
        let ghost after_dti = view@;
        let tracked _dst_poll_spsc;
        let tracked dst_poll_mp;
        let tracked _dst_poll_head;
    }
    let dst_item = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None), Tracked(None) => (Tracked(_dst_poll_spsc), Tracked(dst_poll_mp), Tracked(_dst_poll_head), _, _) }
        dst_cons.poll()
    };
    proof! {
        if dst_item.is_some() && moved1 > 0 {
            let tracked d_dst = dst_poll_mp.tracked_unwrap();
            dst_sess_back.bind_dequeue(&dst_cons, &d_dst);
            assert(pre_detach.mp_sink_receipt_at(0) is Some);
            assert(Some(dst_rcpts[0]) == pre_detach.mp_sink_receipt_at(0));
            let tracked r_dst0 = dst_rcpts.tracked_borrow(0);
            assert(dst_sess_back == init_dst_prod.mp_sink_session());
            assert(dst_sess_back.published_offer(r_dst0, moved1_items[0]));
            if d_dst.position() == r_dst0.slot_position() {
                dst_sess_back.dequeued_matches_offer(
                    create_open_invariant_credit(), &d_dst, r_dst0, moved1_items[0],
                );
                assert(dst_item == Some(moved1_items[0]));
            }
        }
        src_cons.mp_attached_later(after_dti, view@);
    }

    // Clear remainder of MpscQueue.
    {
        proof_with! { Tracked(&mut view), Tracked(None) => _ }
        src_cons.clear();
    }

    // 2. Bounded MpscQueue::<u64>::bounded_with_handles(4) + PointerMpscQueue::<T>::new_with_handles(2).
    proof_decl! {
        assert(4 < MAX_SIZE) by (compute);
        let tracked _bpv;
        let tracked bcv;
        let tracked bstart;
    }
    let (bq, bp, mut bc) = {
        proof_with! { Ghost(false) => (Tracked(_bpv), Tracked(bcv), Tracked(bstart), _) }
        MpscQueue::<u64>::bounded_with_handles(4)
    };
    proof_decl! {
        let tracked (bsess, mut bbud, bobs, _bhead, bmpv) =
            bq.start_live_mp_bounded_with_handles(4, bstart, &bc);
        bsess.bind_producer(&bq, &bp);
        bsess.bind_consumer(&bq, &bc);
        let ghost pre_bc = bcv@;
        let ghost pre_bmp = bmpv@;
        let tracked mut bv = bcv.join(bmpv);
        ThreadView::join_contains(pre_bc, pre_bmp);
        bc.mp_attached_later(pre_bc, bv@);
        bsess.observer_ready_monotonic(&bobs, pre_bmp, bv@);
        let tracked _br0;
    }
    let _bo0 = {
        proof_with! { Tracked(&bsess), Tracked(&bobs), Tracked(&mut bbud), Tracked(&mut bv) => Tracked(_br0) }
        bp.offer(999u64)
    };
    proof! { bc.mp_attached_later(_br0.started_at(), bv@); }
    let _bpolled = {
        proof_with! { Tracked(&mut bv), Tracked(None) => (_, _, _, _, _) }
        bc.poll()
    };

    // PointerMpscQueue::<T> single-consumer + PointerMpmcQueue::<T> SinkPush transfer!
    proof_decl! {
        let tracked _ppv;
        let tracked pcv;
        let tracked pstart;
        let tracked pdst_start;
    }
    let (pq, pp, mut pc) = {
        proof_with! { Ghost(false) => (Tracked(_ppv), Tracked(pcv), Tracked(pstart), _) }
        PointerMpscQueue::<T>::new_with_handles(2)
    };
    let (pdst_q, mut pdst_prod, _pdst_cons) = {
        proof_with! { Ghost(false) => (_, _, Tracked(pdst_start), _) }
        PointerMpmcQueue::<T>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (psess, mut pbud, pobs, _phead, pmpv) = pq.start_live_mp_growing(0, pstart);
        let tracked (pdst_sess, pdst_bud, pdst_obs, _pdst_head, pdst_v) =
            pdst_q.start_live_mp_growing(0, pdst_start);
        psess.bind_producer(&pq, &pp);
        psess.bind_consumer(&pq, &pc);
        pdst_sess.bind_producer(&pdst_q, &pdst_prod);
        let ghost pre_pc = pcv@;
        let ghost pre_pmp = pmpv@;
        let tracked pv1 = pcv.join(pmpv);
        ThreadView::join_contains(pre_pc, pre_pmp);
        let ghost pre_pv1 = pv1@;
        let ghost pre_pdst = pdst_v@;
        let tracked mut pv = pv1.join(pdst_v);
        ThreadView::join_contains(pre_pv1, pre_pdst);
        ThreadView::contains_trans(pv@, pre_pv1, pre_pc);
        ThreadView::contains_trans(pv@, pre_pv1, pre_pmp);
        pc.mp_attached_later(pre_pc, pv@);
        psess.observer_ready_monotonic(&pobs, pre_pmp, pv@);
        pdst_sess.observer_ready_monotonic(&pdst_obs, pre_pdst, pv@);
        pdst_prod.shared_handle_has_no_mp_sink();
        pdst_prod.attach_mp_sink(pdst_sess, pdst_obs, pdst_bud, pv@);
        let tracked _pr0;
        let tracked _pr1;
    }
    let _po0 = {
        proof_with! { Tracked(&psess), Tracked(&pobs), Tracked(&mut pbud), Tracked(&mut pv) => Tracked(_pr0) }
        pp.offer(p0)
    };
    let _po1 = {
        proof_with! { Tracked(&psess), Tracked(&pobs), Tracked(&mut pbud), Tracked(&mut pv) => Tracked(_pr1) }
        pp.offer(p1)
    };
    proof! {
        ThreadView::contains_trans(pv@, _pr1.started_at(), _pr0.started_at());
        pc.mp_attached_later(_pr0.started_at(), pv@);
        pdst_prod.mp_sink_ready_later(_pr0.started_at(), pv@);
    }
    let _pmoved = {
        proof_with! { Tracked(&mut pv), Tracked(None), Tracked(None) => (_, _, _, _, _, _, _, _) }
        pc.drain_to(&mut pdst_prod, 2)
    };
    {
        proof_with! { Tracked(&mut pv), Tracked(None) => _ }
        pc.clear();
    }
}

/// The held consumer has already polled the old front after the head counter
/// repeated zero. Drain the next three positions. A producer may have won
/// positions between our reservations, but never in place of a visible item.
#[verus_verify(spinoff_prover)]
#[verus_spec(count =>
    with
        Tracked(session): Tracked<&crate::queues::MpLiveSession<u64, crate::queues::TaggedSlot<u64>>>,
        Tracked(pair): Tracked<&crate::queues::MpFillReceipt<u64, crate::queues::TaggedSlot<u64>>>,
        Tracked(last): Tracked<&crate::queues::MpOfferReceipt<u64, crate::queues::TaggedSlot<u64>>>,
        Tracked(ready): Tracked<ViewSeen>
    requires
        session.matches_consumer(&consumer),
        consumer.mp_attached_at(ready@),
        consumer.mp_consumed() == 0x8000_0000_0000_0001int,
        session.published_fill_at(pair, 0, 5u64),
        session.published_fill_at(pair, 1, 8u64),
        session.published_offer(last, 13u64),
        ready@.contains(pair.completed_at()),
        ready@.contains(last.completed_at()),
        consumer.mp_consumed() <= pair.slot_position(0) < pair.slot_position(1) < last.slot_position(),
    ensures
        count <= 3,
        pair.slot_position(0) == 0x8000_0000_0000_0001int ==> count >= 1,
        pair.slot_position(1) == 0x8000_0000_0000_0002int ==> count >= 2,
        last.slot_position() == 0x8000_0000_0000_0003int ==> count == 3,
)]
fn drain_after_counter_recurrence(mut consumer: crate::queues::Consumer<u64, Single>) -> u64 {
    proof_decl! {
        let tracked mut view = ready;
        let ghost visible = view@;
        let ghost reader = consumer;
        let ghost first = consumer.mp_consumed();
        let ghost a = pair.slot_position(0);
        let ghost b = pair.slot_position(1);
        let ghost c = last.slot_position();
        session.fill_publication(pair, 0, 5u64);
        session.fill_publication(pair, 1, 8u64);
        ThreadView::contains_trans(visible, pair.completed_at(), pair.publication_at(0));
        ThreadView::contains_trans(visible, pair.completed_at(), pair.publication_at(1));
        session.visible_offer(&consumer, last, 13u64, visible);
        let tracked mut pubs = MpPublications::empty();
        pubs.include_fill(create_open_invariant_credit(), session, &consumer, pair, 0, 5u64, visible);
        pubs.include_fill(create_open_invariant_credit(), session, &consumer, pair, 1, 8u64, visible);
        pubs.include(create_open_invariant_credit(), &consumer, last, visible);
        assert(pubs.visible(&consumer, a, visible));
        assert(pubs.visible(&consumer, b, visible));
        let ghost trace;
        let tracked clears;
        let tracked head;
        let tracked stop;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&pubs))
            => (_, Ghost(trace), _, Tracked(clears), Tracked(head), Tracked(stop))
        }
        consumer.drain(|_x: u64| {}, 3)
    };
    proof! {
        let end = first + count as int;
        assert(consumer.mp_consumed() == end);
        if count < 3 {
            assert(stop.unwrap().position() == Some(end));
            assert(!pubs.visible(&reader, end, visible));
            assert(end != a && end != b && end != c);
        }
        session.bind_same_consumer(&reader, &consumer);
        if a < end {
            let tracked removed = clears.tracked_borrow(a - first);
            session.bind_dequeue(&consumer, removed);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), removed, pair, 0, 5u64);
            assert(trace.deliveries[a - first].1 == 5u64);
        }
        if b < end {
            let tracked removed = clears.tracked_borrow(b - first);
            session.bind_dequeue(&consumer, removed);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), removed, pair, 1, 8u64);
            assert(trace.deliveries[b - first].1 == 8u64);
        }
        if c == first + 2 {
            assert(count == 3 && stop.is_none());
            let tracked removed = clears.tracked_borrow(2);
            session.bind_dequeue(&consumer, removed);
            session.dequeued_matches_offer(create_open_invariant_credit(), removed, last, 13u64);
            assert(trace.deliveries[0].1 == 5u64);
            assert(trace.deliveries[1].1 == 8u64);
            assert(trace.deliveries[2].1 == 13u64);
            let tracked advanced = head.tracked_unwrap();
            session.bind_head_observation(&consumer, &advanced);
            advanced.identify_ticket(&consumer, 8i64);
            assert(advanced.ticket() == 8);
        }
    }
    count
}

/// Keep all spare units aside. Every iteration spends one two-unit grant
/// and obtains the next one from the head release for the item just removed.
/// Keep the first item after ticket zero occupied while this producer
/// appends a pair and an offer. The consumer must take all four in order.
#[verus_verify(spinoff_prover)]
fn fills_reuse_their_grant_across_a_complete_counter_cycle() {
    use crate::queues::{MP_TICKET_PERIOD, MpFillReceipt, TaggedSlot};

    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut spare, mut obs, mut head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        let ghost activated = view@;
        ThreadView::join_contains(cv@, activated);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        session.observer_ready_monotonic(&obs, activated, view@);
        session.consumer_head_ready_monotonic(&head, activated, view@);
        let tracked mut grant = spare.split_for(&session, 2);
        let tracked mut previous: Option<MpFillReceipt<u64, TaggedSlot<u64>>> = None;
    }
    let mut n = 0u64;
    #[verus_spec(
        invariant
            n <= 0x8000_0000_0000_0001u64,
            session.matches_producer(&producer),
            session.matches_consumer(&consumer),
            consumer.mp_attached_at(view@),
            consumer.mp_consumed() == n,
            !session.is_bounded(),
            session.window() == 2,
            session.consumer_head_ready(&head, view@),
            session.observer_ready(&obs, view@),
            obs.is_sole(),
            obs.floor() == 2 * n,
            head.cycle_floor() == 2 * n,
            session.owns_budget(&spare),
            spare.remaining() == MP_TICKET_PERIOD - 5,
            session.owns_budget(&grant),
            grant.remaining() == 2,
            previous.is_some() == (n > 0),
            previous matches Some(prior) ==> {
                &&& session.published_fill(&prior, 1)
                &&& prior.slot_position(0) == n - 1
                &&& view@.contains(prior.completed_at())
            },
        decreases 0x8000_0000_0000_0001int - n
    )]
    while n < 0x8000_0000_0000_0001u64 {
        let mut items = Vec::new();
        items.push(n);
        proof_decl! {
            let ghost input = items@;
            assert(input[0] == n);
            let ghost empty = view@;
            let tracked fill;
        }
        let moved = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut grant), Tracked(&mut view),
                Tracked(None), Tracked(None) => Tracked(fill)
            }
            producer.fill(&mut items)
        };
        proof_decl! {
            assert(moved == 1 && items@.len() == 0 && grant.remaining() == 0);
            consumer.mp_attached_later(empty, view@);
            session.consumer_head_ready_monotonic(&head, empty, view@);
            session.fill_position_budget_bound(create_open_invariant_credit(), &head, &spare, &fill, 1, view@);
            if let Some(prior) = &previous {
                session.fifo_order_fill_fill(create_open_invariant_credit(), prior, 1, &fill, 1);
            }
            assert(fill.slot_position(0) == n);
            assert(session.published_fill_at(&fill, 0, input[0]));
            let tracked front = session.project_fill(create_open_invariant_credit(), &fill, 0, n);
            session.fill_publication(&fill, 0, n);
            let ghost filled = view@;
            let tracked appended;
        }
        if n == 0x8000_0000_0000_0000u64 {
            // Keep the rest of the unused credit to exclude intervening reservations.
            let mut pair = Vec::new();
            pair.push(5u64);
            pair.push(8u64);
            proof_decl! {
                let ghost input = pair@;
                assert(input[0] == 5 && input[1] == 8);
                assert(2 * consumer.mp_consumed() == MP_TICKET_PERIOD);
                ThreadView::contains_refl(view@);
                let tracked mut two = spare.split_for(&session, 4);
                let tracked next;
            }
            let moved = {
                proof_with! {
                    Tracked(&session), Tracked(&obs), Tracked(&mut two), Tracked(&mut view),
                    Tracked(None), Tracked(None) => Tracked(next)
                }
                producer.fill(&mut pair)
            };
            proof_decl! {
                assert(moved == 2 && pair@.len() == 0 && two.remaining() == 0);
                session.fifo_order_fill_fill(create_open_invariant_credit(), &fill, 1, &next, 2);
                assert(2 * next.slot_position(0) > MP_TICKET_PERIOD);
                assert(session.published_fill_at(&next, 0, input[0]));
                assert(session.published_fill_at(&next, 1, input[1]));
                assert(session.published_fill_at(&next, 0, 5u64));
                assert(session.published_fill_at(&next, 1, 8u64));
                assert(next.slot_position(0) < next.slot_position(1));
                let ghost paired = view@;
                ThreadView::contains_refl(view@);
                session.consumer_head_ready_monotonic(&head, filled, view@);
                let tracked mut unit = spare.split_for(&session, 2);
                let tracked last;
            }
            let offered = {
                proof_with! {
                    Tracked(&session), Tracked(&obs), Tracked(&mut unit), Tracked(&mut view) => Tracked(last)
                }
                producer.offer(13u64)
            };
            proof! {
                assert(offered == Ok(()) && unit.remaining() == 0);
                session.fifo_order_fill_offer(create_open_invariant_credit(), &next, 2, &last, 13u64);
                session.consumer_head_ready_monotonic(&head, paired, view@);
                session.offer_position_budget_bound(create_open_invariant_credit(), &head, &spare, &last, 13u64, view@);
                assert(next.slot_position(0) == n + 1 && next.slot_position(1) == n + 2);
                assert(last.slot_position() == n + 3);
                ThreadView::contains_trans(view@, paired, filled);
                ThreadView::contains_trans(view@, filled, fill.publication_at(0));
                consumer.mp_attached_later(filled, view@);
                appended = Some((next, last));
            }
        } else {
            proof! { appended = None; }
        }
        proof_decl! {
            let ghost before_poll = view@;
            session.visible_fill(&consumer, &front, &fill, 0, n, view@);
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
        proof_decl! {
            assert(item == Some(n) && consumer.mp_consumed() == n + 1);
            let tracked removal = taken.tracked_unwrap();
            let tracked advanced = released.tracked_unwrap();
            session.bind_same_consumer(&handle, &consumer);
            session.bind_dequeue(&consumer, &removal);
            session.dequeued_matches_fill_at(create_open_invariant_credit(), &removal, &fill, 0, n);
            assert(removal.position() == n);
            session.bind_head_observation(&consumer, &advanced);
            if n == 0x3fff_ffff_ffff_ffffu64 {
                assert(advanced.position() == 0x8000_0000_0000_0000int);
                advanced.identify_ticket(&consumer, i64::MIN);
                assert(advanced.ticket() == i64::MIN);
            }
            if n == 0x7fff_ffff_ffff_ffffu64 {
                assert(advanced.position() == MP_TICKET_PERIOD);
                advanced.identify_ticket(&consumer, 0i64);
                assert(advanced.ticket() == 0);
            }
            if n == 0x8000_0000_0000_0000u64 {
                advanced.identify_ticket(&consumer, 2i64);
                assert(advanced.ticket() == 2 && item == Some(0x8000_0000_0000_0000u64));
            }
        }
        if n == 0x8000_0000_0000_0000u64 {
            proof_decl! {
                let tracked (next, last) = appended.tracked_unwrap();
                ThreadView::contains_trans(view@, before_poll, next.completed_at());
                assert(view@.contains(last.completed_at()));
                let ghost last_position = last.slot_position();
            }
            let count = {
                proof_with! { Tracked(&session), Tracked(&next), Tracked(&last), Tracked(view) }
                drain_after_counter_recurrence(consumer)
            };
            proof! {
                assert(last_position == n + 3 && count == 3);
            }
            return;
        }
        proof! {
            session.observer_ready_monotonic(&obs, filled, view@);
            session.consumer_head_ready_monotonic(&head, filled, view@);
            let tracked next = session.clone_head_observation(
                create_open_invariant_credit(), &advanced, &obs, view@,
            );
            ThreadView::contains_refl(view@);
            obs = session.advance_observer(create_open_invariant_credit(), obs, next, view@);
            grant = session.slide_cycle_floor_sole(
                create_open_invariant_credit(), &mut obs, &mut head, 2 * (n as int + 1), view@,
            );
            previous = Some(fill);
        }
        n += 1;
    }
}

/// A two-slot growing queue carries one data item per chunk. The next
/// offer must preserve that item even when its ticket changes sign.
#[verus_verify(spinoff_prover)]
fn two_equal_publications_keep_their_order_across_the_signed_boundary() {
    use crate::queues::MP_TICKET_PERIOD;

    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        rounded_power_of_two(2, 1);
        let tracked start;
        let tracked cv;
    }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(cv), Tracked(start), _) }
        MpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) = queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_consumer(&queue, &consumer);
        assert(session.window() == 2);
        let ghost activated = view@;
        ThreadView::join_contains(cv@, activated);
        view = cv.join(view);
        consumer.mp_attached_later(cv@, view@);
        session.observer_ready_monotonic(&obs, activated, view@);
        session.consumer_head_ready_monotonic(&head, activated, view@);
        let ghost fresh = view@;
        let tracked first;
    }
    let inserted = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(first)
        }
        producer.offer(11u64)
    };
    proof_decl! {
        consumer.mp_attached_later(fresh, view@);
        assert(inserted == Ok(()));
        session.consumer_head_ready_monotonic(&head, fresh, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &first, 11u64, view@);
        assert(first.slot_position() == 0);
        ThreadView::contains_refl(view@);
        let tracked mut front = first;
    }
    let mut n = 0u64;
    #[verus_spec(
        invariant
            n <= 0x3fff_ffff_ffff_ffffu64,
            session.matches_producer(&producer),
            session.matches_consumer(&consumer),
            consumer.mp_attached_at(view@),
            consumer.mp_consumed() == n,
            session.chunk_slots() == 2,
            !session.is_bounded(),
            session.window() == 2,
            head.cycle_floor() == 0,
            session.consumer_head_ready(&head, view@),
            session.observer_ready(&obs, view@),
            session.owns_budget(&budget),
            budget.remaining() == MP_TICKET_PERIOD - 3 - 2 * (n as int + 1),
            session.published_offer(&front, 11u64),
            front.slot_position() == n,
            view@.contains(front.completed_at()),
        decreases 0x3fff_ffff_ffff_ffffint - n
    )]
    while n < 0x3fff_ffff_ffff_ffffu64 {
        proof_decl! {
            session.visible_offer(&consumer, &front, 11u64, view@);
            let ghost ready = view@;
            let ghost handle = consumer;
            let tracked prior;
            let tracked removed;
        }
        let item = {
            proof_with! {
                Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(removed), Tracked(prior), _)
            }
            consumer.poll()
        };
        proof_decl! {
            assert(item == Some(11u64) && removed.unwrap().position() == n);
            assert(consumer.mp_consumed() == n + 1);
            session.bind_same_consumer(&handle, &consumer);
            if n + 1 == 0x3fff_ffff_ffff_ffffint {
                prior.unwrap().identify_ticket(&consumer, 0x7fff_ffff_ffff_fffei64);
                assert(prior.unwrap().ticket() == i64::MAX - 1);
            }
            ThreadView::contains_trans(view@, ready, front.completed_at());
            session.observer_ready_monotonic(&obs, ready, view@);
            session.consumer_head_ready_monotonic(&head, ready, view@);
            let ghost empty = view@;
            let tracked next;
        }
        let sent = {
            proof_with! {
                Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(next)
            }
            producer.offer(11u64)
        };
        proof! {
            assert(sent == Ok(()));
            consumer.mp_attached_later(empty, view@);
            session.consumer_head_ready_monotonic(&head, empty, view@);
            session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &next, 11u64, view@);
            session.fifo_order_offer_offer(create_open_invariant_credit(), &front, 11u64, &next, 11u64);
            assert(next.slot_position() == n + 1);
            ThreadView::contains_refl(view@);
            front = next;
        }
        n += 1;
    }
    proof_decl! {
        let ghost before = view@;
        let tracked second;
    }
    let sent = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view) => Tracked(second)
        }
        producer.offer(11u64)
    };
    proof_decl! {
        assert(sent == Ok(()));
        consumer.mp_attached_later(before, view@);
        session.consumer_head_ready_monotonic(&head, before, view@);
        session.offer_position_budget_bound(create_open_invariant_credit(), &head, &budget, &second, 11u64, view@);
        session.fifo_order_offer_offer(create_open_invariant_credit(), &front, 11u64, &second, 11u64);
        assert(front.slot_position() == 0x3fff_ffff_ffff_ffffint);
        assert(second.slot_position() == 0x4000_0000_0000_0000int);
        ThreadView::contains_trans(view@, before, front.completed_at());
        session.visible_offer(&consumer, &front, 11u64, view@);
        let ghost published = view@;
        let ghost prior_peek = consumer;
        let tracked inspected;
    }
    {
        let peeked = {
            proof_with! { Tracked(&mut view), Tracked(Some(&front)) => (_, _, Tracked(inspected)) }
            consumer.peek()
        };
        proof! {
            assert(peeked.is_some() && *peeked->Some_0 == 11u64);
            assert(inspected.unwrap().position() == Some(front.slot_position()));
        }
    }
    proof_decl! {
        session.bind_same_consumer(&prior_peek, &consumer);
        assert(consumer.mp_consumed() == front.slot_position());
        session.consumer_head_ready_monotonic(&head, published, view@);
        session.cross_chunk_order(
            create_open_invariant_credit(), &consumer, view@, &head, &budget, &front, 11u64, &second, 11u64,
        );
        assert(front.generation() < second.generation());
        let tracked read = inspected.tracked_unwrap();
        read.same_consumer(&prior_peek, &consumer, published, view@);
        let tracked from_peek = read.project(create_open_invariant_credit(), &consumer, published, view@);
        let ghost looked = view@;
        let tracked first_out;
        let tracked at_wrap;
        let ghost before_first = consumer;
    }
    let former = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&from_peek)) => (_, _, Tracked(first_out), Tracked(at_wrap), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(former == Some(11u64));
        assert(first_out.unwrap().position() == front.slot_position());
        assert(consumer.mp_consumed() == second.slot_position());
        session.bind_same_consumer(&before_first, &consumer);
        let tracked first_dequeue = first_out.tracked_borrow();
        session.bind_dequeue(&consumer, first_dequeue);
        session.dequeued_matches_offer(create_open_invariant_credit(), first_dequeue, &front, 11u64);
        assert(first_dequeue.generation() == front.generation());
        at_wrap.unwrap().identify_ticket(&consumer, i64::MIN);
        assert(at_wrap.unwrap().ticket() == i64::MIN);
        ThreadView::contains_trans(view@, looked, published);
        session.visible_offer(&consumer, &second, 11u64, view@);
        let ghost between = view@;
        let tracked second_out;
        let tracked past_wrap;
        let ghost before_second = consumer;
    }
    let latter = {
        proof_with! {
            Tracked(&mut view), Tracked(Some(&second)) => (_, _, Tracked(second_out), Tracked(past_wrap), _)
        }
        consumer.poll()
    };
    proof_decl! {
        assert(latter == Some(11u64));
        assert(second_out.unwrap().position() == second.slot_position());
        assert(first_out.unwrap().position() < second_out.unwrap().position());
        past_wrap.unwrap().identify_ticket(&consumer, -9223372036854775806i64);
        assert(past_wrap.unwrap().ticket() == i64::MIN + 2);
        assert(consumer.mp_consumed() == second.slot_position() + 1);
        session.bind_same_consumer(&before_second, &consumer);
        let tracked second_dequeue = second_out.tracked_borrow();
        session.bind_dequeue(&consumer, second_dequeue);
        session.dequeued_matches_offer(create_open_invariant_credit(), second_dequeue, &second, 11u64);
        assert(second_dequeue.generation() == second.generation());
        assert(first_dequeue.generation() < second_dequeue.generation());
        ThreadView::contains_trans(view@, between, published);
        session.consumer_head_ready_monotonic(&head, published, view@);
        let ghost empty = view@;
        let tracked observation;
        let ghost before_miss = consumer;
        let tracked last;
    }
    let again = {
        proof_with! {
            Tracked(&mut view), Tracked(None) => (_, _, _, Tracked(observation), Tracked(last))
        }
        consumer.poll()
    };
    proof! {
        session.bind_same_consumer(&before_miss, &consumer);
        if again.is_some() {
            let tracked head_read = observation.tracked_unwrap();
            session.bind_head_observation(&consumer, &head_read);
            session.head_position_budget_bound(create_open_invariant_credit(), &head, &budget, &head_read, empty);
            assert(false);
        }
        assert(again.is_none() && last.unwrap().unavailable());
        assert(last.unwrap().position() == Some(second.slot_position() + 1));
        assert(consumer.mp_consumed() == second.slot_position() + 1);
    }
}
