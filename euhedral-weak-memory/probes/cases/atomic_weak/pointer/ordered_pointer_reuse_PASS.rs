// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

/// A single owner starts, clears and refills a physical slot. The second borrow
/// covers both publications and retains the exclusive word permission on loan.
fn a_reused_pointer_word_keeps_the_earlier_publication(empty: *mut u8, a: *mut u8, b: *mut u8) {
    broadcast use {group_view_history, group_thread_view_axioms};
    let (slot, Tracked(mut point), Tracked(mut view), Ghost(zero)) = PAtomicWeakPtr::new(empty);
    let ghost initial = point;
    let ghost start = view@;
    let Tracked(first) = slot.store_for_peek(a, Tracked(&mut point), Tracked(&mut view));
    proof {
        ThreadView::contains_refl(start);
        initial.covers_initial(zero, empty, start, start);
        assert(zero < first.timestamp());
        initial.covers_publication(point, zero, start, a, first.timestamp(), first.message_view(), view@);
        assert(point.hist().is_max_timestamp(first.timestamp()));
    }
    // SAFETY: The sole owner observes its own publication and holds the history throughout.
    let observed = unsafe { slot.borrow_word_for_peek(Tracked(&point), Tracked(&view), Tracked(&first)) };
    assert(*observed == a);
    let ghost full = point;
    let ghost before_clear = view@;
    let Ghost(clear) = slot.store(empty, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut point));
    proof {
        assert(first.timestamp() < clear.timestamp);
        full.covers_retirement(point, first.timestamp(), before_clear, view@, empty,
            clear.timestamp, clear.message_view);
        assert(point.hist().is_max_timestamp(clear.timestamp));
    }
    let ghost vacant = point;
    let ghost after_clear = view@;
    let Tracked(second) = slot.store_for_peek(b, Tracked(&mut point), Tracked(&mut view));
    proof {
        assert(clear.timestamp < second.timestamp());
        vacant.covers_publication(point, clear.timestamp, after_clear, b,
            second.timestamp(), second.message_view(), view@);
        assert(point.hist().is_max_timestamp(second.timestamp()));
        point.covered_message(second.timestamp(), view@, first.timestamp());
        point.covered_message(second.timestamp(), view@, clear.timestamp);
        assert(point.writer_view(clear.timestamp) == after_clear) by {
            assert(vacant.writer_view(clear.timestamp) == after_clear);
            vacant.retained_writer(point, clear.timestamp);
        }
        assert(view@.contains(point.writer_view(clear.timestamp)));
        assert(view@.contains(first.message_view()));
    }
    // SAFETY: The first borrow ended before the clear and both writes are visible.
    let observed = unsafe { slot.borrow_word_for_peek(Tracked(&point), Tracked(&view), Tracked(&second)) };
    assert(*observed == b);
}

} // verus!
