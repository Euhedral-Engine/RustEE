// verus: proven
//! A public checkout refuses while the actual compact receiver owns the front.

use crate::queues::{CompactPointer, Consumer, PointerSlot, PointerSpscQueue, Single};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(found =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>
    requires
        queue.consumer_here(&*old(receiver)), queue.consumer_checkout_ready(old(view)@),
        old(receiver).release_bound(), old(receiver).accessible_at(old(view)@),
        !old(receiver).arc().without_bounded_protocol(),
        old(receiver).arc().compact_bounded_protocol().matches_core(&*old(receiver).arc()),
        old(receiver).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        old(receiver).carried_reader() matches Some(lease) && lease.at_published_head()
            && lease.physical().id() == old(receiver).arc().compact_bounded_protocol().reader_id(),
    ensures
        queue.consumer_here(&*final(receiver)),
        found == final(receiver).held_front().is_some(),
        !found ==> final(receiver).release_bound(),
        final(view)@.contains(old(view)@),
)]
fn a_busy_checkout_preserves_the_actual_compact_front<T: CompactPointer>(
    queue: &PointerSpscQueue<T>,
    receiver: &mut Consumer<T, Single, PointerSlot<T>>,
) -> bool {
    proof_decl! {
        queue.consumer_binding_fact(receiver);
        queue.consumer_checkout_at(view@);
        let ghost start = view@;
    }
    let available = {
        // SAFETY: The receiver owns the only cursor of this exact stationary allocation.
        let item = unsafe {
            proof_with! { Tracked(&mut *view), Tracked(credit) }
            receiver.peek_first_bounded()
        };
        item.is_some()
    };
    proof_decl! {
        queue.consumer_binding_fact(receiver);
        let ghost before_try = view@;
        queue.consumer_checkout_at(before_try);
        let ghost flag = queue.arc().role_fields().consumer_flag();
        if flag.initial_reader_view().is_some() {
            ThreadView::contains_trans(before_try, start, flag.initial_reader_view().unwrap());
        }
        let ghost retained = receiver.held_front();
        let ghost reader = receiver.carried_reader();
        let ghost role = receiver.carried();
    }
    let denied = {
        proof_with! { Tracked(&mut *view), Tracked(Some(&*receiver)) }
        queue.try_consumer()
    };
    proof! {
        assert(denied.is_none());
        assert(receiver.held_front() == retained);
        assert(receiver.carried_reader() == reader && receiver.carried() == role);
        ThreadView::contains_trans(view@, before_try, start);
    }
    available
}
