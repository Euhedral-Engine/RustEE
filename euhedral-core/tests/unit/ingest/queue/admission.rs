// verus: proven
//! A counted frame rules out empty close until the holder releases it.
use super::*;
use euhedral_data_structures::atomics::{CountCursor, CountMachine};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
verus! { broadcast use {group_thread_view_axioms, group_view_history}; }

type Start = (CountMachine::state_at, ViewSeen, Option<CountCursor>);

#[verus_verify]
fn graceful_close_keeps_a_late_frame_with_its_caller<T>(first: T, late: T) {
    proof_decl! { let tracked start: Start; }
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(true) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked (_, mut view, mut cursor) = start;
        let tracked admission: Admission;
    }
    let entered_frame = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(None) => Tracked(admission) }
        enter_frame(&count, first)
    };
    proof! { assert(entered_frame == Ok(first)); }
    proof_decl! { let tracked held = admission.0.tracked_unwrap(); }
    let busy = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(Some(&held)) => _ }
        finish_if_empty(&count, true, Ending::Gracefully, 0)
    };
    proof! { assert(!busy); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(held) => _ }
        count.leave(1);
    }
    let delivered = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(None) => _ }
        finish_if_empty(&count, true, Ending::Gracefully, 1)
    };
    proof! { assert(!delivered); }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(None) => _ }
        finish_if_empty(&count, true, Ending::Gracefully, 0)
    };
    proof! { assert(empty); }
    let refused = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(None) => _ }
        enter_frame(&count, late)
    };
    proof! { assert(refused == Err(late)); }
    let outstanding = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(outstanding == 0); }
}

use super::super::demand;
use euhedral_data_structures::queues::PartitionedPointerMpscQueue;

#[verus_verify]
fn completed_queue_refuses_the_same_frame_and_hides_late_credit<T: CompactPointer>(frame: T) {
    proof_decl! {
        let tracked histories;
        let tracked births;
        let tracked word;
        let tracked start;
    }
    let (queue, producer, _reader) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedPointerMpscQueue::<T>::with_partitions_and_handles(2, 4)
    };
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(false) => Tracked(start) }
        ClosableCount::new()
    };
    let demand = {
        proof_with! { Ghost(3), Ghost(true) => Tracked(word) }
        PaddedAtomicLong::new(0)
    };
    proof_decl! {
        let tracked (mut offers, _) = histories;
        let tracked (mut writers, mut heads, producer_view) = queue.start_live_mp(0, births);
        writers.bind_producers(queue.configured(), producer.producer_partitions(), producer_view@);
        let tracked mut funds = Map::tracked_empty();
        let tracked session = writers.sessions.tracked_borrow(0int);
        let tracked mut budget = writers.budgets.tracked_remove(0int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(0int),
            &mut budget, producer_view@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(0int, budget);
        funds.tracked_insert(0int, grant);
        let tracked session = writers.sessions.tracked_borrow(1int);
        let tracked mut budget = writers.budgets.tracked_remove(1int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(1int),
            &mut budget, producer_view@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(1int, budget);
        funds.tracked_insert(1int, grant);
        assert(writers.ready_for(producer.producer_partitions(), producer_view@));
        let tracked (mut view, mut cursors) = word;
        let tracked closed;
    }
    let complete = verus_exec_expr! { || -> (done: bool) ensures done { true } };
    let done = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Tracked(closed) }
        close_publication(&count, &demand, complete)
    };
    proof! { assert(done); }
    let banked = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        demand::adjust::<true>(&demand, u64::MAX)
    };
    proof! { assert(banked == u64::MAX); }
    let public = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) }
        demand::outstanding(&demand, done)
    };
    proof! { assert(public == 0); }
    proof_decl! {
        let tracked mut late = view.join(producer_view);
        writers.ready_later(producer.producer_partitions(), producer_view@, late@);
        let ghost before = offers.events();
        let tracked publication;
        let tracked settled;
    }
    let refused = {
        proof_with! { Tracked(&mut offers), Tracked(&mut writers), Tracked(&mut funds), Tracked(&mut late), Ghost(4), Tracked(Some(&closed)) => (_, Tracked(publication), Tracked(settled)) }
        publish_counted(&count, frame, &producer, Destination::Random, || {})
    };
    proof! {
        assert(refused == Err(frame));
        assert(offers.events() == before && publication.is_none());
        assert(settled.0 matches Err(left) && left.count() == 1);
    }
}

use euhedral_data_structures::queues::Single;
use euhedral_data_structures::queues::partitioned::{Dispatch, OfferCredits};
use euhedral_weak_memory::thread_view::ThreadView;

#[verus_verify(spinoff_prover)]
fn a_published_pointer_releases_one_entry_at_its_fifo_position<T: CompactPointer>(frame: T) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked start: Start;
    }
    let (queue, producer, mut reader) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedPointerMpscQueue::<T>::with_partitions_and_handles(1, 4)
    };
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(true) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked (_, mut count_view, mut cursor) = start;
        let tracked admission: Admission;
    }
    let entered = {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(None) => Tracked(admission) }
        enter_frame(&count, frame)
    };
    proof_decl! {
        assert(entered == Ok(frame));
        let tracked (mut offers, mut polls) = histories;
        let tracked (mut mp, mut heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked mut ordinary = mp.budgets.tracked_remove(0);
        let tracked (credits, mut next, mut meter, mut funding) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(0),
            &mut ordinary, view@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut funding, count.id(), create_open_invariant_credit());
        let tracked grant = funding.prepay(
            session, admission.0.tracked_unwrap(), create_open_invariant_credit(), create_open_invariant_credit(),
        );
        mp.budgets.tracked_insert(0, grant);
        assert(mp.ready_for(producer.producer_partitions(), view@));
        let tracked sent;
    }
    let accepted = {
        proof_with! { Tracked(&mut offers), Tracked(&mut mp), Tracked(&mut view) => (_, Tracked(sent)) }
        producer.offer_to(0, entered.ok().unwrap())
    };
    proof_decl! {
        assert(accepted == Ok(()));
        let tracked offer = sent.tracked_unwrap();
        let tracked session = mp.sessions.tracked_borrow(0);
        meter.publication_bound(session, 1, &offer, frame, create_open_invariant_credit());
        assert(offer.slot_position() == 0);
        let ghost initial = reader;
        let ghost first = reader.live_consumers()[0];
        first.mp_attached_later(reader.acquired_views()[0]@, reader.checkout_view());
        session.bind_consumer(&queue.configured()[0], &first);
        ThreadView::contains_refl(view@);
        session.visible_offer(&first, &offer, frame, view@);
        let tracked receipt;
    }
    let removed = {
        proof_with! { Tracked(&mut view), Tracked(&mut polls), Tracked(Some(&offer)) => (_, Tracked(receipt)) }
        reader.poll_partition(0)
    };
    proof_decl! {
        let tracked visit = receipt.tracked_unwrap();
        first.mp_attached_later(initial.checkout_view(), visit.before);
        assert(removed == Some(frame));
        let tracked deq = visit.mp.tracked_unwrap();
        reader.same_partition_consumer(&initial, 0);
        let ghost current = reader.live_consumers()[0];
        current.same_handle_preserves_consumer(&first, &queue.configured()[0]);
        session.bind_consumer(&queue.configured()[0], &current);
        session.bind_dequeue(&current, &deq);
        let tracked entry = credits.redeem(
            session, count.id(), &mut next, &deq, create_open_invariant_credit(), create_open_invariant_credit(),
        );
        assert(next@ == 1 && next@ == current.mp_consumed());
    }
    let busy = {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(Some(&entry)) => _ }
        finish_if_empty(&count, true, Ending::Gracefully, 0)
    };
    proof! { assert(!busy); }
    {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(entry) => _ }
        count.leave(1);
    }
    let done = {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(None) => _ }
        finish_if_empty(&count, true, Ending::Gracefully, 0)
    };
    proof! { assert(done); }
}

#[verus_verify]
fn close_during_a_counted_handoff_signals_and_settles_only_that_entry<T>(frame: T) {
    proof_decl! { let tracked start; let tracked word; }
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(false) => Tracked(start) }
        ClosableCount::new()
    };
    let demand = {
        proof_with! { Ghost(3), Ghost(true) => Tracked(word) }
        PaddedAtomicLong::new(1)
    };
    proof_decl! {
        let tracked (_, producer, _) = start;
        let tracked (demand_view, mut cursors) = word;
        let tracked mut view = producer.join(demand_view);
        demand.key().preserve(cursors, cursors, demand_view@, view@);
        count.shared_access(view@);
        let tracked admission: Admission;
    }
    let entry = {
        proof_with! { Tracked(&mut view), Tracked(&mut None), Tracked(None) => Tracked(admission) }
        enter_frame(&count, frame)
    };
    if entry.is_err() {
        proof! { assert(entry == Err(frame)); }
        return;
    }
    proof_decl! { let tracked mut held; }
    let guard = {
        proof_with! { Ghost(4) => Tracked(held) }
        Leaving::new(&count)
    };
    proof_with! { Tracked(admission.0.tracked_unwrap()), Tracked(&mut held) }
    guard.add(1);
    proof_decl! {
        let tracked closed;
        demand.key().preserve(cursors, cursors, demand_view@, view@);
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Tracked(closed) }
        close_publication(&count, &demand, || true);
    }
    proof_decl! { let ghost before_notice = view@; }
    let notified = {
        proof_with! { Tracked(&mut view), Tracked(Some(&closed)) => _ }
        notify_after_close(&count, || {})
    };
    proof_decl! {
        assert(notified);
        demand.key().preserve(cursors, cursors, before_notice, view@);
        let tracked left;
    }
    let remaining = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors), Tracked(&mut held) => (Tracked(left), _) }
        demand::settle(&demand, &guard)
    };
    proof! {
        assert(remaining == 0);
        assert(left.count() == 1);
        assert(held@.0 == 0);
    }
}

use super::super::signal::DrainSignal;
use euhedral_data_structures::sync::ClaimCell;

#[verus_spec(
    requires prepare.requires(()),
        forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
)]
fn a_drain_claim_rechecks_the_same_signal_after_release<A: FnOnce()>(
    prepare: impl Copy + FnOnce() -> A,
) {
    let signal = DrainSignal::<false>::new();
    let mut slot = {
        proof_with! { Ghost(1) }
        ClaimCell::new(0u64)
    };
    proof! {
        let tracked (_, cursor) = slot.take_initial(0u64);
        slot.share_access(create_open_invariant_credit(), cursor);
    }
    proof_decl! { let tracked mut view = ViewSeen::new(); }
    let (claim, start, _) = {
        proof_with! { Tracked(&mut view) }
        signal.start(&slot, true, prepare)
    };
    proof! {
        assert(start@.0.is_some());
        assert(start@.0.unwrap().kind() matches EventKind::Write { timestamp, .. }
            && timestamp <= start@.1.0.1);
    }
    if claim.is_none() {
        return;
    }
    let guard = claim.unwrap();
    proof_decl! { let tracked word; }
    let demand = {
        proof_with! { Ghost(2), Ghost(false) => Tracked(word) }
        PaddedAtomicLong::new(0)
    };
    proof_decl! {
        let tracked (mut publisher, mut cursors) = word;
        let ghost bank;
    }
    {
        proof_with! { Tracked(&mut publisher), Tracked(&mut cursors) => Ghost(bank) }
        demand::adjust::<true>(&demand, 1);
    }
    proof_decl! { let ghost credited = publisher@; }
    let (competing, posted, record) = {
        proof_with! { Tracked(&mut publisher) }
        signal.start(&slot, true, prepare)
    };
    let (taken, change, reset) = {
        proof_with! { Tracked(&mut view) }
        signal.exchange(false)
    };
    proof! {
        let step = change@.1;
        assert(change@.2.get_value(step.load_timestamp) == Some(taken));
        assert(change@.2.get_value(step.load_timestamp + 1) == Some(false));
    }
    if taken {
        proof_decl! { let ghost before_load = view@; let ghost load; }
        {
            proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(load) }
            demand.get();
        }
        proof! {
            if let EventKind::Write { timestamp, .. } = posted@.0.unwrap().kind() {
                if change@.1.load_timestamp == timestamp {
                    signal.acquires(create_open_invariant_credit(), record.borrow().tracked_borrow(),
                        reset.borrow(), timestamp, posted@.2, change@.2, change@.1.load_timestamp);
                    assert(before_load.contains(credited));
                    assert(bank.3.0.get_timestamp(credited).unwrap() >= bank.3.2.load_timestamp + 1);
                    bank.3.0.get_timestamp_loc(load.0, credited);
                    assert(load.1.timestamp >= bank.3.2.load_timestamp + 1);
                }
            }
        }
    }
    let (retry, evidence) = {
        proof_with! { Tracked(&mut view) }
        signal.retry(&slot, guard, || {}, prepare)
    };
    proof! {
        if competing.is_none() && posted@.1.1.is_some() {
            if let EventKind::Write { timestamp: sent, .. } = posted@.0.unwrap().kind() {
                if let EventKind::FailedCas { source, .. } = posted@.1.1.unwrap().kind() {
                    if let EventKind::Write { timestamp: released, .. } = evidence@.0.kind() {
                        if source < released {
                            super::super::contracts::handoff::recheck_after_busy(&signal, &slot,
                                posted@.0.unwrap(), posted@.1, evidence@.0, evidence@.1,
                                evidence@.2, retry, sent, source, released);
                            assert(sent <= evidence@.2.0.1);
                        }
                    }
                }
            }
        }
        assert(sequenced_before(evidence@.0, evidence@.1));
        assert(sequenced_before(evidence@.1, evidence@.2.0.0));
        assert(retry.is_some() ==> retry.unwrap().cell() == &slot && evidence@.2.0.2);
    }
}

#[verus_verify(spinoff_prover)]
fn a_second_counted_offer_uses_only_its_renewed_reservation<T: CompactPointer>(
    first: T,
    second: T,
) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked histories;
        let tracked births;
        let tracked start: Start;
    }
    let (queue, producer, _reader) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedPointerMpscQueue::<T>::with_partitions_and_handles(1, 4)
    };
    let mut count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(true) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked (_, mut count_view, mut cursor) = start;
        let tracked a: Admission;
        let tracked b: Admission;
    }
    let one = {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(None) => Tracked(a) }
        enter_frame(&count, first)
    };
    let two = {
        proof_with! { Tracked(&mut count_view), Tracked(&mut cursor), Tracked(None) => Tracked(b) }
        enter_frame(&count, second)
    };
    proof_decl! {
        assert(one == Ok(first) && two == Ok(second));
        count.share(create_open_invariant_credit(), cursor.tracked_take(), count_view@);
        let tracked (mut history, _) = histories;
        let tracked (mut mp, mut heads, mut view) = queue.start_live_mp(0, births);
        mp.bind_producers(queue.configured(), producer.producer_partitions(), view@);
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked mut ordinary = mp.budgets.tracked_remove(0);
        let tracked (_, _, mut meter, mut budget) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(0),
            &mut ordinary, view@, create_open_invariant_credit(),
        );
        mp.budgets.tracked_insert(0, ordinary);
        meter.refill(session, 0, &mut budget, count.id(), create_open_invariant_credit());
        let tracked mut funds = Map::tracked_empty();
        funds.tracked_insert(0int, budget);
        assert(mp.ready_for(producer.producer_partitions(), view@));
        let tracked mut handle;
        let tracked sent_a;
        let ghost part_a;
    }
    let guard = {
        proof_with! { Ghost(4) => Tracked(handle) }
        Leaving::new(&count)
    };
    proof_with! { Tracked(a.0.tracked_unwrap()), Tracked(&mut handle) }
    guard.add(1);
    let accepted_a = {
        proof_with! {
            Tracked(&mut history), Tracked(&mut mp), Tracked(&mut funds), Tracked(&mut view),
            Tracked(handle) => (Ghost(part_a), Tracked(sent_a), _)
        }
        producer.offer_counted(Destination::Partition(0), one.ok().unwrap(), guard)
    };
    proof_decl! {
        assert(part_a == 0);
        assert(accepted_a.is_ok());
        assert(funds[0].remaining() == 0);
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked mut receipt_a = sent_a.tracked_unwrap();
        meter.publication_bound(session, 1, &receipt_a, first, create_open_invariant_credit());
        assert(receipt_a.slot_position() == 0);
        let tracked mut renewed = funds.tracked_remove(0);
        meter.refill(session, 1, &mut renewed, count.id(), create_open_invariant_credit());
        funds.tracked_insert(0int, renewed);
        let tracked mut handle;
        let tracked sent_b;
        let ghost part_b;
    }
    let guard = {
        proof_with! { Ghost(4) => Tracked(handle) }
        Leaving::new(&count)
    };
    proof_with! { Tracked(b.0.tracked_unwrap()), Tracked(&mut handle) }
    guard.add(1);
    let accepted_b = {
        proof_with! {
            Tracked(&mut history), Tracked(&mut mp), Tracked(&mut funds), Tracked(&mut view),
            Tracked(handle) => (Ghost(part_b), Tracked(sent_b), _)
        }
        producer.offer_counted(Destination::Seed(0), two.ok().unwrap(), guard)
    };
    proof_decl! {
        assert(part_b == 0);
        assert(accepted_b.is_ok());
        assert(funds[0].remaining() == 0);
        let tracked session = mp.sessions.tracked_borrow(0);
        let tracked receipt_b = sent_b.tracked_unwrap();
        meter.publication_bound(session, 2, &receipt_b, second, create_open_invariant_credit());
        session.distinct_offer_positions(create_open_invariant_credit(), &mut receipt_a, first, &receipt_b, second);
        assert(receipt_b.slot_position() == 1);
    }
}

#[verus_verify]
fn discard_acquires_an_earlier_publication_through_intervening_signals<T: CompactPointer>(
    frame: T,
) {
    let signal = DrainSignal::<true>::new();
    proof_decl! {
        let tracked histories;
        let tracked births;
        let tracked start;
    }
    let (queue, producer, mut reader) = {
        proof_with! { Ghost(false) => (Tracked(histories), Tracked(births), _) }
        PartitionedPointerMpscQueue::<T>::with_partitions_and_handles(2, 4)
    };
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(false) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked (mut offers, mut scans) = histories;
        let tracked (mut writers, mut heads, mut publisher) = queue.start_live_mp(0, births);
        writers.bind_producers(queue.configured(), producer.producer_partitions(), publisher@);
        let tracked mut funds = Map::tracked_empty();
        let tracked session = writers.sessions.tracked_borrow(0int);
        let tracked mut budget = writers.budgets.tracked_remove(0int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(0int),
            &mut budget, publisher@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(0int, budget);
        funds.tracked_insert(0int, grant);
        let tracked session = writers.sessions.tracked_borrow(1int);
        let tracked mut budget = writers.budgets.tracked_remove(1int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(1int),
            &mut budget, publisher@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(1int, budget);
        funds.tracked_insert(1int, grant);
        assert(writers.ready_for(producer.producer_partitions(), publisher@));
        let tracked publication;
        let ghost prior = offers.events();
        let ghost selected;
    }
    let offered = {
        proof_with! { Tracked(&mut offers), Tracked(&mut writers), Tracked(&mut funds), Tracked(&mut publisher), Ghost(4), Tracked(None) => (Ghost(selected), Tracked(publication), _) }
        publish_counted(&count, frame, &producer, Destination::Random, || {})
    };
    if offered.is_err() {
        return;
    }
    proof! {
        assert(offers.events().len() == prior.len() + 2);
        assert(offers.events()[prior.len() as int] matches Dispatch::Seed { seed }
            && selected as int == seed as int * 2 / 0x1_0000_0000_0000_0000);
        assert(offers.events().last() == Dispatch::Offer {
            offer_handle: producer.producer_partitions()[selected as int], offer_item: frame,
            offer_result: Ok(()),
        });
    }
    let late = {
        proof_with! { Tracked(&mut publisher), Tracked(None) => _ }
        notify_after_close(&count, || {})
    };
    if !late {
        return;
    }
    let (_, write, posted) = {
        proof_with! { Tracked(&mut publisher) }
        signal.exchange(true)
    };
    proof_decl! { let tracked mut holder = ViewSeen::new(); }
    let (_, read, reset) = {
        proof_with! { Tracked(&mut holder) }
        signal.exchange(false)
    };
    proof_decl! {
        let ghost before_scan = holder@;
        let ghost visits;
        let tracked batches;
    }
    {
        proof_with! { Tracked(&mut holder), Tracked(&mut scans), Tracked(None) => (Ghost(visits), Tracked(batches)) }
        remove_queued(&mut reader, |_| {});
    }
    proof! {
        let t = write@.1.load_timestamp + 1;
        if t <= read@.1.load_timestamp {
            signal.acquires(create_open_invariant_credit(), posted.borrow(), reset.borrow(),
                t, write@.1.store_message_view, read@.2, read@.1.load_timestamp);
            let published = publication.unwrap().completed_at();
            assert(before_scan.contains(published));
            assert(holder@.contains(published));
            assert(visits.len() > 0);
            assert(batches[0].before.contains(published));
        }
    }
}
