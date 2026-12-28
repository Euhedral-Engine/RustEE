// expect: error error[E0502]: cannot borrow `point` as mutable because it is also borrowed as immutable
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

fn the_pointer_must_be_returned_before_the_clear(empty: *mut u8, data: *mut u8) -> *mut u8 {
    broadcast use {group_view_history, group_thread_view_axioms};
    let (slot, Tracked(mut point), Tracked(mut view), Ghost(zero)) = PAtomicWeakPtr::new(empty);
    let ghost initial = point;
    let ghost start = view@;
    let Tracked(write) = slot.store_for_peek(data, Tracked(&mut point), Tracked(&mut view));
    proof {
        ThreadView::contains_refl(start);
        initial.covers_initial(zero, empty, start, start);
        assert(zero < write.timestamp());
        initial.covers_publication(point, zero, start, data, write.timestamp(), write.message_view(), view@);
        assert(point.hist().is_max_timestamp(write.timestamp()));
    }
    let word = unsafe { slot.borrow_word_for_peek(Tracked(&point), Tracked(&view), Tracked(&write)) };
    let _clear = slot.store(empty, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut point));
    *word
}

} // verus!
