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
