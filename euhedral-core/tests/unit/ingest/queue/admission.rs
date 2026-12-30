// verus: proven
//! An entered_frame frame rules out empty close until the holder releases it.
use super::*;
use euhedral_data_structures::atomics::{CountCursor, CountMachine};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
verus! { broadcast use group_thread_view_axioms; }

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
        let tracked (mut writers, _, producer_view) = queue.start_live_mp(0, births);
        writers.bind_producers(queue.configured(), producer.producer_partitions(), producer_view@);
        assert(Writers::<T>::initial_budget_floor() >= 2) by (compute);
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
        proof_with! { Tracked(&mut offers), Tracked(&mut writers), Tracked(&mut late), Ghost(4), Tracked(Some(&closed)) => (_, Tracked(publication), Tracked(settled)) }
        publish_counted(&count, frame, &producer, Destination::Random, || {})
    };
    proof! {
        assert(refused == Err(frame));
        assert(offers.events() == before && publication.is_none());
        assert(settled.0 matches Err(left) && left.count() == 1);
    }
}

use super::super::contracts::credits::Credits;
use euhedral_data_structures::queues::Single;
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
        let tracked mut meter = session.start_meter(
            create_open_invariant_credit(), heads.heads.tracked_remove(0),
            mp.budgets.tracked_remove(0), view@,
        );
        let tracked mut unit = admission.0.tracked_unwrap();
        let tracked mut entries = Map::tracked_empty();
        entries.tracked_insert(0int, unit.remove(unit.multiset().choose()));
        let tracked grant = session.fund_offer(create_open_invariant_credit(), &mut meter, 0);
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
        session.funded_publication(create_open_invariant_credit(), &meter, 1, &offer, frame);
        assert(offer.slot_position() == 0);
        let tracked (credits, mut next) = Credits::share(
            session, count.id(), session.namespace() + 1, meter, 1, entries,
        );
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
