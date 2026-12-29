// verus: proven
//! Ordered compact offer and poll through the original bounded queue handles.

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_consume::{
    BoundedRead, compact_poll_reload, compact_reload_matches,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::bounded_slot_namespace;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::bounded_admission::bounded_offer_ready;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::role_types::single_requires_exclusive_ownership;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::read_after_publication;
use crate::queues::{CompactPointer, PointerSlot, PointerSpscQueue};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
fn the_ordered_compact_handle_poll_returns_the_offered_value<T: CompactPointer>(item: T) {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut sending; let tracked receiving; let tracked start; }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(sending), Tracked(receiving), Tracked(start), _) }
        PointerSpscQueue::<T>::bounded_with_handles(1)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_release_at(sending@);
        consumer.can_release_at(receiving@);
        queue.bound_handle_start_at_core(1, &start, &producer, &consumer);
        let ghost actors = start.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            core.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        let ghost reader = consumer.carried_reader().unwrap().physical();
        let ghost receiving_start = receiving@;
        let ghost sending_start = sending@;
        sending = sending.join(start.words_seen).join(start.allocation_seen).join(start.checkout_seen);
        let ghost before = sending@;
        let ghost role = producer.carried().unwrap();
        ThreadView::contains_trans(before, sending_start, role.required_view());
        assert(bounded_offer_ready(&*producer.arc(), actors, role, before));
        assert(PointerSlot::<T>::matches_reader(core, reader));
        let ghost credit_and_write;
        let ghost published;
        let tracked enqueued;
    }
    // SAFETY: The producer holds this bounded queue's original writer.
    let offered = unsafe {
        proof_with! {
            Ghost(actors), Tracked(&start), Tracked(&mut sending)
                => (_, Ghost(credit_and_write), Ghost(published), Tracked(enqueued))
        }
        producer.offer_bounded_checked(item)
    };
    proof_decl! {
        assert(offered == Ok(()));
        let tracked enqueued = enqueued.tracked_unwrap();
        let ghost write = credit_and_write.1.unwrap();
        let ghost history = write.publication.history();
        let tracked mut view = sending.join(receiving);
        let ghost poll_start = view@;
        ThreadView::contains_trans(poll_start, receiving_start, actors.slots_seen@);
        ThreadView::contains_trans(poll_start, actors.slots_seen@, actors.allocation_seen@);
        ThreadView::contains_trans(poll_start, sending@, published);
        assert(published == write.tail.message_view);
        ThreadView::contains_trans(poll_start, published, history.release.message_view);
        consumer.can_release_at(poll_start);
        let tracked evidence;
    }
    // SAFETY: The consumer owns the enrolled reader of this same stationary queue.
    let result = unsafe {
        proof_with! { Tracked(&mut view), Tracked(None) => Tracked(evidence) }
        consumer.poll_bounded_checked()
    };
    proof! {
        let ghost sent = PointerSlot::<T>::enqueued(enqueued);
        let ghost observed = PointerSlot::<T>::observation(evidence);
        let ghost front = observed.slot;
        assert(front.point.loc() == history.after.loc());
        ThreadView::contains_trans(write.before_publish, before, reader@.seen);
        ThreadView::contains_trans(history.seen_before, write.before_publish, reader@.seen);
        ThreadView::contains_trans(front.before, poll_start, history.release.message_view);
        read_after_publication(front, core::ptr::null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader@.seen);
        assert(result.is_some());
        PointerSlot::<T>::agree_with_enqueue(&evidence, &enqueued);
        assert(PointerSlot::<T>::claimed(evidence) == Some(sent));
        assert(result == Some(item));
        assert(front.read.timestamp == history.release.timestamp);
        assert(front.word == sent.message.word);
        assert(observed.consumed.unwrap().0.before.contains(front.after));
        compact_reload_matches(evidence, core, result);
        let ghost reload = compact_poll_reload(evidence).unwrap();
        assert(reload.word == write.publication.raw());
        assert(reload.read.timestamp == history.release.timestamp);
        assert(observed.consumed.unwrap().0.before == reload.after);
        consumer.can_release_at(view@);
    }
    proof_decl! { let ghost handback; let tracked _flag_released; }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut None) => (Ghost(handback), Tracked(_flag_released)) }
        consumer.release_claim();
    }
    proof! {
        assert(handback.order == core::sync::atomic::Ordering::Release);
        assert(handback.message_view == view@);
    }
}
