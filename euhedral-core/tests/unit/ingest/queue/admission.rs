// verus: proven
//! A counted frame rules out empty close until the holder releases it.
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
    let signal = DrainSignal::new();
    let mut slot = {
        proof_with! { Ghost(1) }
        ClaimCell::new(0u64)
    };
    proof! {
        let tracked (_, cursor) = slot.take_initial(0u64);
        slot.share_access(create_open_invariant_credit(), cursor);
    }
    let (claim, start) = signal.start(&slot, true, prepare);
    proof! {
        assert(start@.0.is_some());
        assert(start@.0.unwrap().kind() matches EventKind::Write { timestamp, .. }
            && timestamp <= start@.1.0.1);
    }
    if claim.is_none() {
        return;
    }
    let guard = claim.unwrap();
    let (taken, change, _) = signal.exchange(false);
    proof! {
        let step = change@.1;
        assert(change@.2.get_value(step.load_timestamp) == Some(taken));
        assert(change@.2.get_value(step.load_timestamp + 1) == Some(false));
    }
    let (retry, evidence) = signal.retry(&slot, guard, || {}, prepare);
    proof! {
        assert(sequenced_before(evidence@.0, evidence@.1));
        assert(sequenced_before(evidence@.1, evidence@.2.0.0));
        assert(retry.is_some() ==> retry.unwrap().cell() == &slot && evidence@.2.0.2);
    }
}
