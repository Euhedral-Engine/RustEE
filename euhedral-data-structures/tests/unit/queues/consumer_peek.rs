// verus: proven
//! A public checkout refuses while the actual compact receiver owns the front.

use crate::queues::chunk::compact_payload::HeldCompactFront;
use crate::queues::chunk::compact_payload::physical::CompactHistory;
use crate::queues::core::Core;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::front_history::read_after_publication;
use crate::queues::{CompactPointer, Consumer, PointerSlot, PointerSpscQueue, Single};
use euhedral_weak_memory::atomic_weak::store_release;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(found =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>,
        Ghost(ordered): Ghost<Option<CompactHistory>>
    requires
        queue.consumer_here(&*old(receiver)), queue.consumer_checkout_ready(old(view)@),
        old(receiver).release_bound(), old(receiver).accessible_at(old(view)@),
        !old(receiver).arc().without_bounded_protocol(),
        old(receiver).arc().compact_bounded_protocol().matches_core(&*old(receiver).arc()),
        old(receiver).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        old(receiver).carried_reader() matches Some(lease) && lease.at_published_head()
            && lease.physical().id() == old(receiver).arc().compact_bounded_protocol().reader_id(),
        ordered matches Some(send) ==> {
            let core = &*old(receiver).arc();
            let cells = core.compact_bounded_protocol().window_key().cells;
            let initial = old(receiver).carried_reader().unwrap().physical()@;
            let index = (initial.ticket % cells.len() as int) as usize;
            &&& index < cells.len()
            &&& send.after.loc() == cells[index as int]
            &&& send.seen_before.contains(initial.seen)
            &&& old(view)@.contains(send.release.message_view)
            &&& store_release(send.before, send.after, send.seen_before, send.release.message_view,
                send.message.word, send.release.timestamp, send.release.message_view)
        },
    ensures
        queue.consumer_here(&*final(receiver)),
        found == final(receiver).held_front().is_some(),
        ordered.is_some() ==> found,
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
        let ghost prior = receiver.carried_reader().unwrap();
        let ghost core = &*receiver.arc();
        let ghost observed;
    }
    let available = {
        // SAFETY: The receiver owns the only cursor of this exact stationary allocation.
        let item = unsafe {
            proof_with! { Tracked(&mut *view), Tracked(credit) => Ghost(observed) }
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
        let ghost next = receiver.carried_reader().unwrap();
        assert(next.physical().id() == prior.physical().id());
        assert(next.physical()@.published == prior.physical()@.published);
        assert(next.physical()@.seen == prior.physical()@.seen);
        assert(next.flag() == prior.flag() && next.stamp() == prior.stamp());
        assert(next.head() == prior.head());
        assert(next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt());
        assert(observed.head.at(core.head_counter().loc(), prior.physical()@.published, start, observed.slot.before));
        assert(observed.slot.after == before_try);
        if ordered.is_some() {
            let send = ordered.unwrap();
            ThreadView::contains_trans(observed.slot.before, start, send.release.message_view);
            read_after_publication(observed.slot, core::ptr::null_mut::<u8>(), send.before,
                send.after, send.seen_before, send.release, prior.physical()@.seen);
            assert(available);
        }
        let ghost retained = receiver.held_front();
        if available {
            assert(retained.unwrap().at_core(core, next.physical()));
            retained.unwrap().project_core(core, next.physical());
            let protocol = core.compact_bounded_protocol();
            assert(retained.unwrap().matches(&protocol.slot_values()[observed.slot.index as int], next.physical()));
            assert(retained.unwrap().registry() == core.compact_bounded_protocol().registry_id());
            assert(retained.unwrap().observed(observed.slot));
        } else {
            assert(next.physical()@ == prior.physical()@);
            assert(observed.slot.word == core::ptr::null_mut::<u8>());
            assert(observed.slot.read.timestamp == observed.slot.empty);
        }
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

verus! {

proof fn an_equal_capacity_core_cannot_authenticate_a_foreign_front<T: CompactPointer>(
    original: &Core<T, PointerSlot<T>>, other: &Core<T, PointerSlot<T>>,
    held: HeldCompactFront<T>, reader: PhysicalReader,
)
    requires
        held.at_core(original, reader), !other.without_bounded_protocol(),
        other.compact_bounded_protocol().matches_core(other),
        other.bounded_capacity() == original.bounded_capacity(),
        other.head_counter().loc() != original.head_counter().loc(),
        other.compact_bounded_protocol().registry_id() != original.compact_bounded_protocol().registry_id(),
    ensures !held.at_core(other, reader),
{
    held.project_core(original, reader);
    if held.at_core(other, reader) {
        held.project_core(other, reader);
        assert(false);
    }
}

} // verus!
