// verus: proven
//! A root reaches a counted partition or returns intact for cancellation.

use super::super::admission::{Admission, CLOSED};
use super::super::contracts::Writers;
use super::super::outcome::Slot;
use super::super::transfer::{self, Destination};
use super::{checkout, settle};
use euhedral_data_structures::atomics::{ClosableCount, PaddedAtomicLong};
use euhedral_weak_memory::thread_view::group_thread_view_axioms;

verus! { broadcast use group_thread_view_axioms; }
use euhedral_data_structures::queues::{CompactPointer, PartitionedPointerMpscQueue};
use vstd::prelude::*;

#[verus_spec(
    requires destination matches Destination::Partition(i) ==> i < 2,
)]
fn submitted_root_keeps_its_slot<T: CompactPointer, O>(
    frame: T,
    destination: Destination,
    cancelled: O,
    close_before_offer: bool,
) {
    let (gate, _available) = Admission::new();
    proof_decl! { let tracked (space, _) = gate.split_capacity(_available.get(), (CLOSED - 1) as nat); }
    let (slot, _grant) = Slot::<O>::new();
    let prepare = verus_exec_expr! {
        |input: T, reporter: Slot<O>| -> (out: (T, Slot<O>))
            ensures out == (input, reporter),
        { (input, reporter) }
    };
    let (accepted, _entry, _) = checkout(
        &gate,
        frame,
        slot,
        prepare,
        verus_exec_expr! { Tracked(space) },
    );
    if accepted.is_err() {
        proof! { assert(accepted == Err(frame)); }
        return;
    }
    let (root, handle) = accepted.ok().unwrap();
    proof! { assert(root == frame && handle == slot && gate.active(_entry@)); }
    proof_decl! {
        let tracked word;
        let tracked histories;
        let tracked births;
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
        let tracked (mut close_view, mut cursors) = word;
        let tracked mut witness = None;
    }
    if close_before_offer {
        proof_decl! { let tracked closed; }
        {
            proof_with! { Tracked(&mut close_view), Tracked(&mut cursors) => Tracked(closed) }
            transfer::close_publication(&count, &demand, || true);
        }
        proof! { witness = Some(closed); }
    }
    proof_decl! {
        let tracked (mut offers, _) = histories;
        let tracked (mut writers, _, initial) = queue.start_live_mp(0, births);
        writers.bind_producers(queue.configured(), producer.producer_partitions(), initial@);
        let tracked mut view = close_view.join(initial);
        writers.ready_later(producer.producer_partitions(), initial@, view@);
        let tracked prior = if close_before_offer { Some(witness.tracked_borrow()) } else { None };
        let ghost before = offers.events();
        assert(Writers::<T>::initial_budget_floor() >= 2) by (compute);
        let ghost partition;
        let tracked publication;
        let tracked settled;
    }
    let sent = {
        proof_with! { Tracked(&mut offers), Tracked(&mut writers), Tracked(&mut view), Ghost(4), Tracked(prior)
        => (Ghost(partition), Tracked(publication), Tracked(settled)) }
        transfer::publish_counted(&count, root, &producer, destination, || {})
    };
    proof! {
        if close_before_offer {
            assert(sent == Err(frame));
            assert(publication.is_none() && offers.events() == before);
            assert(settled.0 matches Err(left) && left.count() == 1);
        }
    }
    let queued = sent.is_ok();
    let reporter = settle(sent, handle, |_f| {});
    proof! { assert(reporter == slot); }
    if queued {
        proof! {
            assert(publication.is_some());
            assert(publication.unwrap().item() == Some(frame));
            assert(partition < 2);
            assert(destination matches Destination::Partition(i) ==> partition == i);
            assert(destination matches Destination::Seed(s) ==> partition as int == s as int * 2 / 0x1_0000_0000_0000_0000);
        }
    } else {
        proof! {
            assert(sent == Err(frame) && publication.is_none());
            assert(settled.0 matches Err(left) && left.count() == 1);
        }
        proof_decl! { let tracked published; }
        {
            proof_with! { _grant => Tracked(published) }
            reporter.publish(cancelled);
        }
        let (_, _space, _) = gate.finish(_entry);
        let (result, _taken) = reporter.take();
        proof! {
            assert(gate.capacity(_space@, 1));
            if result.is_some() {
                reporter.same_result(published.tracked_borrow(), _taken.borrow().tracked_borrow(), cancelled, result);
                assert(result == Some(cancelled));
            }
        }
    }
}

use super::super::cancellation::Cancellation;

#[verus_verify]
fn cancellation_attempts_discard_after_a_close_error() {
    let (gate, _available) = Admission::new();
    let (ready, _view) = Cancellation::new();
    proof_decl! {
        let tracked (space, _) = gate.split_capacity(_available.get(), (CLOSED - 1) as nat);
        let tracked mut view = _view.get();
        let tracked returned;
        let ghost published;
        let ghost observed;
    }
    let close = verus_exec_expr! { || -> (out: Result<(), u8>) ensures out == Err(1u8) { Err(1) } };
    let discard =
        verus_exec_expr! { || -> (out: Result<(), u8>) ensures out == Err(2u8) { Err(2) } };
    let (closed, cancelled, _) = {
        proof_with! { Tracked(space), Tracked(&mut view) => (Tracked(returned), _, Ghost(published), Ghost(observed)) }
        gate.cancel(|| {}, close, &ready, discard)
    };
    proof! {
        assert(closed == Err(1u8));
        assert(cancelled == Err(2u8));
        assert(gate.capacity(returned, 1));
        assert(ready.published(published.0, published.1));
        assert(ready.observed(observed.0, observed.1, true));
    }
}
