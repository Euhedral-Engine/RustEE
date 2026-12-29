// verus: proven
//! Checked polling and role return on the current bounded consumer handle.

mod compact_fifo;
mod tagged_fifo;

use crate::queues::chunk::bounded_consume::{BoundedConsume, BoundedRead};
#[cfg(verus_keep_ghost)]
use crate::queues::queue::role_types::single_requires_exclusive_ownership;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{
    CompactPointer, Consumer, PointerSlot, PointerSpscQueue, Single, SlotStorage, SpscQueue,
    TaggedSlot,
};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    with Tracked(view): Tracked<&mut ViewSeen>
    requires
        old(handle).release_bound(), old(handle).accessible_at(old(view)@),
        old(handle).carried_reader() matches Some(lease)
            && lease.at_published_head() && !lease.physical()@.republished && !lease.physical()@.front_parked
            && S::matches_reader(&*old(handle).arc(), lease.physical()),
        old(handle).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
)]
fn poll_and_return<T, S: SlotStorage<T> + BoundedConsume<T>>(handle: &mut Consumer<T, Single, S>) {
    proof_decl! {
        let ghost before = view@;
        let ghost original = handle.carried_reader().unwrap();
        let ghost core = &*handle.arc();
        let tracked evidence;
    }
    // SAFETY: The handle owns the reader enrolled in this stationary bounded queue.
    let item = unsafe {
        proof_with! { Tracked(view), Tracked(None) => Tracked(evidence) }
        handle.poll_bounded_checked()
    };
    proof! {
        let ghost observed = S::observation(evidence);
        let ghost front = observed.slot;
        let ghost current = handle.carried_reader().unwrap();
        assert(current.physical().id() == original.physical().id());
        assert(observed.head.read.order == Ordering::Relaxed && front.read.order == Ordering::Acquire);
        assert(observed.head.head.word().loc() == core.head_counter().loc());
        assert(observed.head.before == before && observed.head.after == front.before);
        if item.is_none() {
            assert(current.physical()@ == original.physical()@);
            assert(observed.consumed.is_none() && front.publication.is_none());
            assert(front.read.timestamp == front.empty && front.after == view@);
        } else {
            let ghost (clear, head) = observed.consumed.unwrap();
            assert(clear.prior == front.point && clear.write.timestamp > front.read.timestamp);
            assert(head.write.order == Ordering::Release && head.before == clear.after);
            assert(head.published.positions() == head.prior.positions().insert(
                head.write.timestamp, 2 * (front.ticket + 1)));
            assert(current.physical()@.published == original.physical()@.published + 1);
        }
        handle.can_release_at(view@);
    }
    proof_decl! { let ghost release; let tracked _flag_released; }
    {
        proof_with! { Tracked(view), Tracked(&mut None) => (Ghost(release), Tracked(_flag_released)) }
        handle.release_claim();
    }
    proof! {
        assert(release.order == Ordering::Release && release.message_view == view@);
        assert(handle.carried().is_none() && handle.carried_reader().is_none());
    }
}

#[verus_verify]
fn the_initial_tagged_consumer_polls_and_returns_its_reader() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut view; let tracked startup; }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(view), Tracked(startup), _) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        queue.bound_handle_start_at_core(3, &startup, &producer, &consumer);
        consumer.can_release_at(view@);
        let ghost actors = startup.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::tagged_bounded_slots_match(
            core.tagged_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(),
            actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(TaggedSlot::<u64>::matches_reader(core, consumer.carried_reader().unwrap().physical()));
        ThreadView::contains_trans(view@, actors.slots_seen@, actors.allocation_seen@);
    }
    proof_with! { Tracked(&mut view) }
    poll_and_return(&mut consumer);
}

#[verus_verify]
fn the_initial_compact_consumer_polls_and_returns_its_reader<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut view; let tracked startup; }
    let (queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (_, Tracked(view), Tracked(startup), _) }
        PointerSpscQueue::<T>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        queue.bound_handle_start_at_core(3, &startup, &producer, &consumer);
        consumer.can_release_at(view@);
        let ghost actors = startup.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            core.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(),
            actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(PointerSlot::<T>::matches_reader(core, consumer.carried_reader().unwrap().physical()));
        ThreadView::contains_trans(view@, actors.slots_seen@, actors.allocation_seen@);
    }
    proof_with! { Tracked(&mut view) }
    poll_and_return(&mut consumer);
}
