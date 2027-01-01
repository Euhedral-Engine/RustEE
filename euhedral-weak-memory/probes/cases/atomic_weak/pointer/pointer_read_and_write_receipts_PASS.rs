// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, LocalOrder, fence_sc, sequenced_before};
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[allow(unused_variables, reason = "proof receipts are erased in native code")]
fn pointer_read_and_write_receipts(first: *mut u8, second: *mut u8, third: *mut u8) {
    broadcast use group_view_history;
    let (atomic, Tracked(mut point), Tracked(mut view), Ghost(initial)) = PAtomicWeakPtr::new(first);
    let ghost original = point.hist();
    let expected = first.with_addr(first.addr());
    let (result, Ghost(update)) = atomic.compare_exchange_weak(
        expected, second, Ordering::Release, Tracked(&mut view), Tracked(&mut point),
    );
    match result {
        Ok(previous) => {
            assert(previous == first);
            assert(update.load_timestamp == initial);
            assert(point.hist().get_value(initial + 1) == Some(second));
        }
        Err(previous) => {
            assert(previous == first);
            assert(point.hist() == original);
        }
    }
    let mut local = LocalOrder::begin();
    let ghost before_swap = point.hist();
    let (previous, Ghost(swap), Ghost(write), Tracked(writing_thread)) =
        atomic.swap_sc_event(third, &mut local, Tracked(&mut view), Tracked(&mut point));
    assert(before_swap.get_value(swap.load_timestamp) == Some(previous));
    assert(write.kind() == (EventKind::Write {
        location: atomic.loc(), timestamp: swap.load_timestamp + 1, seq_cst: true,
    }));
    let (Ghost(fence), Tracked(fencing_thread)) = fence_sc(&mut local, Tracked(&mut view));
    let (loaded, Ghost(read), Ghost(event), Tracked(reading_thread)) =
        atomic.load_sc_event(&mut local, Tracked(&mut view), Tracked(&point));
    proof {
        writing_thread.agrees(fencing_thread);
        fencing_thread.agrees(reading_thread);
    }
    assert(sequenced_before(write, fence));
    assert(sequenced_before(fence, event));
    assert(event.kind() == (EventKind::Load { location: atomic.loc(), source: read.timestamp }));
    assert(point.hist().get_value(read.timestamp) == Some(loaded));
}

#[allow(unused_variables, reason = "proof receipts are erased in native code")]
fn strong_compare_reports_the_actual_pointer_and_acquire_swap_reads_its_message(
    initial: *mut u8, expected: *mut u8, value: *mut u8,
) {
    broadcast use group_view_history;
    let (atomic, Tracked(mut point), Tracked(mut view), Ghost(first)) = PAtomicWeakPtr::new(initial);
    let ghost original = point;
    let (result, Ghost(up)) = atomic.compare_exchange(expected, value, Tracked(&mut view), Tracked(&mut point));
    assert(up.weak == Some(false));
    assert(up.success_order == Ordering::AcqRel);
    assert(up.failure_order == Some(Ordering::Relaxed));
    match result {
        Ok(previous) => {
            assert(previous == initial && previous.addr() == expected.addr());
            assert(point.hist().get_value(first + 1) == Some(value));
        }
        Err(previous) => {
            assert(previous == initial && previous.addr() != expected.addr());
            assert(point == original);
        }
    }
    let tracked mut reader = ViewSeen::new();
    let ghost before = point;
    let (previous, Ghost(swap)) = atomic.swap(initial, Ordering::Acquire, Tracked(&mut reader), Tracked(&mut point));
    assert(swap.success_order == Ordering::Acquire);
    assert(before.hist().get(swap.load_timestamp) == Some((previous, swap.load_message_view)));
    assert(swap.failure_order.is_none() && swap.weak.is_none());
    assert(reader@.contains(swap.load_message_view));
    assert(point.hist().get_value(swap.load_timestamp + 1) == Some(initial));
}

} // verus!
