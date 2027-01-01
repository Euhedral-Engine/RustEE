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
use euhedral_data_structures::queues::partitioned::OfferCredits;
use euhedral_data_structures::queues::{CompactPointer, PartitionedPointerMpscQueue};
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_spec(
    requires destination matches Destination::Partition(i) ==> i < 2,
)]
fn submitted_root_keeps_its_slot<T: CompactPointer, O>(
    frame: T,
    destination: Destination,
    cancelled: O,
    close_before_offer: bool,
    reuse: bool,
) {
    let (gate, _available) = Admission::new();
    proof_decl! { let tracked mut entry_view = ViewSeen::new(); }
    proof_decl! { let tracked (space, _) = gate.split_capacity(_available.get(), (CLOSED - 1) as nat); }
    let (mut slot, fresh) = {
        proof_with! { Ghost(true) }
        Slot::<O>::new()
    };
    let _grant = if reuse {
        proof_with! { Ghost(true) }
        slot.reset()
    } else {
        fresh
    };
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
        verus_exec_expr! { Tracked(&mut entry_view) },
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
        let tracked (mut writers, mut heads, initial) = queue.start_live_mp(0, births);
        writers.bind_producers(queue.configured(), producer.producer_partitions(), initial@);
        let tracked mut view = close_view.join(initial).join(entry_view);
        writers.ready_later(producer.producer_partitions(), initial@, view@);
        let tracked prior = if close_before_offer { Some(witness.tracked_borrow()) } else { None };
        let ghost before = offers.events();
        let tracked mut funds = Map::tracked_empty();
        let tracked session = writers.sessions.tracked_borrow(0int);
        let tracked mut budget = writers.budgets.tracked_remove(0int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(0int),
            &mut budget, initial@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(0int, budget);
        funds.tracked_insert(0int, grant);
        let tracked session = writers.sessions.tracked_borrow(1int);
        let tracked mut budget = writers.budgets.tracked_remove(1int);
        let tracked (_, _, mut meter, mut grant) = OfferCredits::start(
            session, count.id(), session.namespace() + 1, heads.heads.tracked_remove(1int),
            &mut budget, initial@, create_open_invariant_credit(),
        );
        meter.refill(session, 0, &mut grant, count.id(), create_open_invariant_credit());
        writers.budgets.tracked_insert(1int, budget);
        funds.tracked_insert(1int, grant);
        assert(writers.ready_for(producer.producer_partitions(), view@));
        let ghost partition;
        let tracked publication;
        let tracked settled;
    }
    let sent = {
        proof_with! { Tracked(&mut offers), Tracked(&mut writers), Tracked(&mut funds), Tracked(&mut view), Ghost(4), Tracked(prior)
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
            proof_with! { _grant, Tracked(view) => Tracked(published) }
            reporter.publish(cancelled);
        }
        let (_, _space, _) = gate.finish(_entry, verus_exec_expr! { Tracked(&mut view) });
        proof_decl! { let tracked (identity, reader) = published.tracked_unwrap(); }
        let (visible, _) = {
            proof_with! { Tracked(Some(reader.tracked_borrow())) }
            reporter.is_set()
        };
        let (result, _taken) = {
            proof_with! { Tracked(reader) }
            reporter.take()
        };
        proof! {
            assert(gate.capacity(_space@, 1));
            assert(visible);
            reporter.same_result(&identity, _taken.borrow().tracked_borrow(), cancelled, result);
            assert(result == Some(cancelled));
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
    let (switch, _, _, _) = euhedral_weak_memory::atomic_weak::PAtomicWeakBool::new(false);
    let (closed, cancelled, _) = {
        proof_with! { Tracked(space), Tracked(&mut view) => (Tracked(returned), _, Ghost(published), Ghost(observed)) }
        gate.cancel(&switch, |_, _, _| {}, close, &ready, discard)
    };
    proof! {
        assert(closed == Err(1u8));
        assert(cancelled == Err(2u8));
        assert(gate.capacity(returned, 1));
        assert(ready.published(published.0, published.1));
        assert(ready.observed(observed.0, observed.1, true));
        assert(sequenced_before(published.0, observed.0));
    }
}

#[verus_verify]
fn competing_readers_take_the_published_outcome_at_most_once<T>(value: T) {
    let (slot, grant) = {
        proof_with! { Ghost(false) }
        Slot::new()
    };
    proof_decl! { let tracked published; }
    {
        proof_with! { grant, Tracked(ViewSeen::new()) => Tracked(published) }
        slot.publish(value);
    }
    let (a, first) = {
        proof_with! { Tracked(None) }
        slot.take()
    };
    let (b, second) = {
        proof_with! { Tracked(None) }
        slot.take()
    };
    proof! {
        let tracked (sent, _) = published.tracked_unwrap();
        if a.is_some() {
            slot.same_result(&sent, first.borrow().tracked_borrow(), value, a);
        }
        if b.is_some() {
            slot.same_result(&sent, second.borrow().tracked_borrow(), value, b);
        }
        if a.is_some() && b.is_some() {
            slot.exclude_two_winners(sent, first.get().tracked_unwrap(), second.get().tracked_unwrap(), value, a, b);
        }
        assert(a.is_none() || b.is_none());
        assert(a.is_some() ==> a == Some(value));
        assert(b.is_some() ==> b == Some(value));
    }
}

use super::super::signal::DrainSignal;
use euhedral_data_structures::sync::{
    ClaimCell, ClaimGuard, ReleaseOwner, failure_precedes_free_tip,
};
use euhedral_weak_memory::atomic_weak::full_fence::{
    EventKind, LocalOrder, retry_after_fence, sequenced_before, sequenced_before_transitive,
};
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {

/// A pull holds the queue while the publisher cancels. Check both paths to discard.
fn cancellation_during_a_pull<T, A: FnOnce()>(
    cell: &ClaimCell<T>, pull: ClaimGuard<'_, T>, late: &DrainSignal<true>,
    prepare: impl Copy + FnOnce() -> A,
)
    requires
        cell.wf(), cell.shared_access(), pull.active(), pull.cell() == cell,
        cell.valid(*pull.payload_value()),
        forall|v: T| #[trigger] cell.valid_release(v, Some(ReleaseOwner::standalone())),
        prepare.requires(()),
        forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
{
    let (ready, Tracked(mut publisher)) = Cancellation::new();
    let mut cancel = LocalOrder::begin();
    let (Ghost(write), (enabled, Ghost(check), Tracked(writer))) =
        ready.publish_and_check(&mut cancel, Tracked(&mut publisher));
    assert(enabled);
    let (first, Ghost(attempt), Tracked(contender), Tracked(miss)) =
        cell.try_claim_event(&mut cancel, Tracked(&mut publisher));
    proof {
        writer.agrees(contender);
        sequenced_before_transitive(write.0, check.0, attempt);
    }
    if first.is_some() {
        let claim = first.unwrap();
        discard_claim(cell, claim, late, prepare, Tracked(publisher));
    }
    let mut holder = LocalOrder::begin();
    let (Ghost(unlock), Ghost(fence), Tracked(owner), Tracked(mut view), Tracked(released)) =
        pull.release_seq_cst_event(&mut holder);
    let (discard, Ghost(read), Tracked(reader)) = ready.recheck(&mut holder, Tracked(&mut view));
    proof {
        owner.agrees(reader);
        cell.release_witness_identity(released, unlock);
        if first.is_none() {
            let failed = miss.unwrap();
            if failed.element() < released.element().stamp {
                ready.holder_observes_cancellation(cell, write.0, attempt, unlock, fence, read.0,
                    failed, released, write.1, read.1, discard);
                assert(discard);
            } else {
                let (history, tip) = cell.read_failed_source(create_open_invariant_credit(),
                    miss.tracked_borrow(), attempt);
                if !tip.1 { failure_precedes_free_tip(history, tip.0, failed.element()); }
                assert(tip.1 || released.element().stamp < tip.0);
            }
        }
    }
    if !discard { return; }
    let (next, Ghost(retry), Tracked(claimant), Tracked(failure)) =
        cell.try_claim_event(&mut holder, Tracked(&mut view));
    proof {
        reader.agrees(claimant);
        sequenced_before_transitive(fence, read.0, retry);
        if next.is_none() {
            let failed = failure.unwrap();
            cell.failure_witness_identity(failed, retry);
            retry_after_fence(unlock, fence, retry, cell.location(), released.element().stamp, failed.element());
            let (history, tip) = cell.read_failed_source(create_open_invariant_credit(),
                failure.tracked_borrow(), retry);
            if !tip.1 { failure_precedes_free_tip(history, tip.0, failed.element()); }
            assert(tip.1 || released.element().stamp < tip.0);
        }
    }
    if next.is_some() {
        let claim = next.unwrap();
        discard_claim(cell, claim, late, prepare, Tracked(view));
    }
}

}

#[verus_spec(
    requires
        cell.wf(), cell.shared_access(), claim.active(), claim.cell() == cell,
        cell.valid(*claim.payload_value()),
        cell.valid_release(*claim.payload_value(), Some(ReleaseOwner::standalone())),
        prepare.requires(()),
        forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
)]
fn discard_claim<T, A: FnOnce()>(
    cell: &ClaimCell<T>,
    claim: ClaimGuard<'_, T>,
    late: &DrainSignal<true>,
    prepare: impl FnOnce() -> A,
    seen: Tracked<ViewSeen>,
) {
    proof_decl! { let tracked mut view = seen.get(); }
    let (_, reset, _) = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        late.exchange(false)
    };
    let (again, evidence) = {
        proof_with! { Tracked(&mut view) }
        late.retry(cell, claim, || {}, prepare)
    };
    proof! {
        let poll = evidence@.2;
        assert(poll.0.1 >= reset@.1.load_timestamp + 1);
        assert(again.is_some() ==> again.unwrap().active() && again.unwrap().cell() == cell);
        if poll.0.2 && again.is_none() {
            let cut = poll.2.unwrap().1;
            if let EventKind::Write { timestamp, .. } = evidence@.0.kind() {
                assert(cut.1 || timestamp < cut.0);
            }
        }
    }
}
