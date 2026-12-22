// verus: proven
//! Both public constructors deliver the original bounded activation permissions.

use super::queue::role_types::{
    multi_permits_shared_ownership, single_requires_exclusive_ownership,
};
use super::queue_utils::MAX_SIZE;
use super::{CompactPointer, Multi, PointerSlot, Queue, Single};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

#[verus_verify]
fn the_bounded_constructor_installs_the_original_tagged_reader() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        Queue::<u64, Single, Single>::bounded(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        queue.bound_free_start_at_core(3, &start);
        assert(queue.requested_bounded_capacity() == Some(3));
        let ghost original = start;
        let tracked actors = start.attached.tracked_unwrap();
        let ghost core = &*queue.arc();
        let ghost protocol = core.tagged_bounded_protocol();
        crate::queues::chunk::empty_slots::tagged_bounded_slots_match(
            protocol, actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(),
            actors.reader.id(), actors.writer.id(), actors.slots_seen@,
        );
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(protocol.matches_core(core));
        assert(actors.writer@.tickets.positions().head == core.head_counter().loc());
        assert(actors.writer@.tickets.positions().tail == 0);
        assert(core.reader_enrolled(actors.reader.id()));
        ThreadView::contains_refl(actors.slots_seen@);
        assert(Queue::<u64, Single, Single>::bounded_startup_covers(original, actors.slots_seen@));
        assert(queue.consumer_checkout_ready(actors.slots_seen@));
    }
}

#[verus_verify]
fn the_bounded_constructor_installs_the_original_compact_reader<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        Queue::<T, Single, Single, PointerSlot<T>>::bounded(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        queue.bound_free_start_at_core(3, &start);
        let ghost original = start;
        let tracked actors = start.attached.tracked_unwrap();
        let ghost core = &*queue.arc();
        let ghost protocol = core.compact_bounded_protocol();
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            protocol, actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(),
            actors.reader.id(), actors.writer.id(), actors.slots_seen@,
        );
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(protocol.matches_core(core));
        assert(protocol.reader_id() == actors.reader.id());
        assert(core.reader_enrolled(actors.reader.id()));
        ThreadView::contains_refl(actors.slots_seen@);
        assert(Queue::<T, Single, Single, PointerSlot<T>>::bounded_startup_covers(original, actors.slots_seen@));
        assert(queue.consumer_checkout_ready(actors.slots_seen@));
    }
}

#[verus_verify]
fn the_bounded_tagged_handles_share_the_installed_original_slots() {
    proof! { assert(5 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked producer_seen; let tracked consumer_seen; let tracked start; }
    let (queue, producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(start)) }
        Queue::<u64, Single, Single>::bounded_with_handles(5)
    };
    proof! {
        assert(queue.requested_bounded_capacity() == Some(5));
        single_requires_exclusive_ownership();
        assert(queue.producer_here(&producer) && producer.can_use(producer_seen@));
        assert(queue.consumer_here(&consumer) && consumer.can_use(consumer_seen@));
        queue.bound_handle_start_at_core(5, &start, &producer, &consumer);
        assert(queue.arc() == producer.arc() && queue.arc() == consumer.arc());
        assert(start.attached.is_some() && start.detached.is_none());
        let tracked actors = start.attached.tracked_unwrap();
        let ghost core = &*queue.arc();
        let ghost protocol = core.tagged_bounded_protocol();
        crate::queues::chunk::empty_slots::tagged_bounded_slots_match(protocol, actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(protocol.matches_core(core));
        assert(actors.key@.head_chunk == core.head_chunk_id());
        assert(actors.key@.head == core.head_counter().loc());
        assert(protocol.reader_id() == actors.reader.id() && protocol.writer_id() == actors.writer.id());
        assert(protocol.initial_view() == actors.slots_seen@);
        assert(core.reader_enrolled(actors.reader.id()));
        assert(consumer.carried_reader().unwrap().physical() == actors.reader);
        assert(consumer.carried_reader().unwrap().head() == core.head_counter().loc());
        assert(consumer.can_release(consumer_seen@));
        assert(!actors.reader@.parked && !actors.reader@.claimed && actors.reader@.ticket == 0);
        let ghost tickets = actors.writer@.tickets;
        let ghost origin = actors.entry.origin();
        assert(tickets.valid() && tickets.visible(actors.words_seen@));
        assert(tickets.positions().head == core.head_counter().loc());
        assert(tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.epoch_word().loc() == core.epoch_counter().loc());
        assert(tickets.positions().bounded);
        assert(tickets.positions().window == 2 * actors.key@.capacity);
        assert(tickets.positions().tail == 0 && tickets.positions().epoch == tickets.positions().window);
        assert(actors.entry.current_for(tickets));
        assert(actors.initial_head.valid());
        assert(actors.initial_head.word().loc() == core.head_counter().loc());
        assert(actors.initial_head.positions()[actors.initial_head.tip()] == 0);
        assert(actors.entry.entered(actors.initial_head));
        assert(actors.entry.start() == 0 && actors.entry.floor() == Some(origin));
        assert(crate::queues::verus::bounded_reuse_view::covers_head_message(actors.initial_head, origin));
        assert(actors.entry.owner() == core.head_counter().loc());
        assert(actors.entry.marker() == tickets.positions().current);
        assert(origin.head == core.head_counter().loc() && origin.position == 0);
        assert(actors.words_seen@.contains(origin.seen));
    }
}

#[verus_verify]
fn the_bounded_compact_handles_share_the_installed_original_slots<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked producer_seen; let tracked consumer_seen; let tracked start; }
    let (queue, producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(start)) }
        Queue::<T, Single, Single, PointerSlot<T>>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        assert(queue.producer_here(&producer) && producer.can_use(producer_seen@));
        assert(queue.consumer_here(&consumer) && consumer.can_use(consumer_seen@));
        queue.bound_handle_start_at_core(3, &start, &producer, &consumer);
        assert(queue.arc() == producer.arc() && queue.arc() == consumer.arc());
        assert(start.attached.is_some() && start.detached.is_none());
        let tracked actors = start.attached.tracked_unwrap();
        let ghost core = &*queue.arc();
        let ghost protocol = core.compact_bounded_protocol();
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(protocol, actors.binding@.slot_values(), actors.key@,
            crate::queues::core::assembly::activation::bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        assert(protocol.matches_core(core));
        assert(actors.key@.head_chunk == core.head_chunk_id());
        assert(actors.key@.head == core.head_counter().loc());
        assert(protocol.reader_id() == actors.reader.id() && protocol.writer_id() == actors.writer.id());
        assert(protocol.initial_view() == actors.slots_seen@);
        assert(core.reader_enrolled(actors.reader.id()));
        assert(consumer.carried_reader().unwrap().physical() == actors.reader);
        assert(consumer.carried_reader().unwrap().head() == core.head_counter().loc());
        assert(consumer.can_release(consumer_seen@));
        assert(!actors.reader@.parked && !actors.reader@.claimed && actors.reader@.ticket == 0);
        let ghost tickets = actors.writer@.tickets;
        let ghost origin = actors.entry.origin();
        assert(tickets.valid() && tickets.visible(actors.words_seen@));
        assert(tickets.positions().head == core.head_counter().loc());
        assert(tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.epoch_word().loc() == core.epoch_counter().loc());
        assert(tickets.positions().bounded);
        assert(tickets.positions().window == 2 * actors.key@.capacity);
        assert(tickets.positions().tail == 0 && tickets.positions().epoch == tickets.positions().window);
        assert(actors.entry.current_for(tickets));
        assert(actors.initial_head.valid());
        assert(actors.initial_head.word().loc() == core.head_counter().loc());
        assert(actors.initial_head.positions()[actors.initial_head.tip()] == 0);
        assert(actors.entry.entered(actors.initial_head));
        assert(actors.entry.start() == 0 && actors.entry.floor() == Some(origin));
        assert(crate::queues::verus::bounded_reuse_view::covers_head_message(actors.initial_head, origin));
        assert(actors.entry.owner() == core.head_counter().loc());
        assert(actors.entry.marker() == tickets.positions().current);
        assert(origin.head == core.head_counter().loc() && origin.position == 0);
        assert(actors.words_seen@.contains(origin.seen));
    }
}

#[verus_verify]
fn the_multi_producer_constructor_keeps_its_detached_start() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked _producer_seen; let tracked consumer_seen; let tracked start; }
    let (queue, producer, consumer) = {
        proof_with! { => (Tracked(_producer_seen), Tracked(consumer_seen), Tracked(start)) }
        Queue::<u64, Multi, Single>::bounded_with_handles(3)
    };
    proof! {
        single_requires_exclusive_ownership();
        multi_permits_shared_ownership();
        assert(queue.consumer_here(&consumer) && consumer.can_use(consumer_seen@));
        queue.bound_handle_start_at_core(3, &start, &producer, &consumer);
        assert(queue.arc() == consumer.arc());
        assert(start.detached.is_some() && start.attached.is_none());
        let tracked detached = start.detached.tracked_unwrap();
        assert(queue.arc().without_bounded_protocol());
        let tracked (_, producer, head, _, _, _) = queue.arc().into_bounded_start(3, detached);
        assert(producer.positions().head == head.word().loc());
        assert(producer.positions().window == 6);
    }
}

#[verus_verify]
fn the_first_tagged_offer_uses_the_original_producer_window(item: u64) {
    proof! { assert(5 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut producer_seen; let tracked consumer_seen; let tracked start; }
    let (queue, mut producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(start)) }
        Queue::<u64, Single, Single>::bounded_with_handles(5)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_use_at(producer_seen@);
        queue.bound_handle_start_at_core(5, &start, &producer, &consumer);
        let tracked actors = start.attached.tracked_unwrap();
        let ghost initial = actors;
        let ghost before = producer_seen@.join(actors.words_seen@)
            .join(actors.allocation_seen@).join(actors.slots_seen@);
        let tracked next;
        let ghost write;
    }
    // SAFETY: The constructor issued this producer and its exact first bounded window.
    unsafe {
        proof_with! { Tracked(actors), Tracked(&mut producer_seen) => (Tracked(next), Ghost(write)) }
        producer.offer_first_bounded(item);
    }
    proof! {
        use std::sync::atomic::Ordering;
        assert(next.entry.current_for(next.writer@.tickets));
        assert(next.entry.entered(initial.initial_head));
        assert(write.publication.payload.0.value().value() == item);
        assert(write.publication.before.hist().get_value(write.publication.empty) == Some(crate::queues::chunk::EMPTY));
        assert(write.publication.before.loc() == initial.key@.cells[0]);
        assert(write.publication.after.loc() == initial.key@.cells[0]);
        assert(write.publication.empty < write.publication.release.timestamp);
        assert(!write.publication.before.hist().contains_timestamp(write.publication.release.timestamp));
        assert(write.publication.after.hist() == write.publication.before.hist().insert(
            write.publication.release.timestamp, write.publication.message.word, write.publication.release.message_view));
        assert(write.credit.tail.order == Ordering::Relaxed && write.credit.epoch.order == Ordering::Relaxed);
        assert(write.credit.before == before);
        assert(write.publication.release.order == Ordering::Release && write.tail.order == Ordering::Release);
        assert(write.tail.message_view.contains(write.publication.release.message_view));
        assert(next.writer@.tickets.positions().tail == 2);
    }
}

#[verus_verify]
fn the_first_compact_offer_uses_the_original_producer_window<T: CompactPointer>(item: T) {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut producer_seen; let tracked consumer_seen; let tracked start; }
    let (queue, mut producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(start)) }
        Queue::<T, Single, Single, PointerSlot<T>>::bounded_with_handles(3)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_use_at(producer_seen@);
        queue.bound_handle_start_at_core(3, &start, &producer, &consumer);
        let tracked actors = start.attached.tracked_unwrap();
        let ghost initial = actors;
        let ghost before = producer_seen@.join(actors.words_seen@)
            .join(actors.allocation_seen@).join(actors.slots_seen@);
        let tracked next;
        let ghost write;
    }
    // SAFETY: The constructor issued this producer and its exact first bounded window.
    unsafe {
        proof_with! { Tracked(actors), Tracked(&mut producer_seen) => (Tracked(next), Ghost(write)) }
        producer.offer_first_bounded(item);
    }
    proof! {
        use std::sync::atomic::Ordering;
        assert(next.entry.current_for(next.writer@.tickets));
        assert(next.entry.entered(initial.initial_head));
        let ghost history = write.publication.history();
        assert(write.publication.item() == item);
        assert(write.publication.raw() == history.message.word);
        assert(history.before.hist().get_value(history.empty) == Some(std::ptr::null_mut::<u8>()));
        assert(history.before.loc() == initial.key@.cells[0]);
        assert(history.after.loc() == initial.key@.cells[0]);
        assert(history.empty < history.release.timestamp);
        assert(!history.before.hist().contains_timestamp(history.release.timestamp));
        assert(history.after.hist() == history.before.hist().insert(
            history.release.timestamp, history.message.word, history.release.message_view));
        assert(write.credit.tail.order == Ordering::Relaxed && write.credit.epoch.order == Ordering::Relaxed);
        assert(write.credit.before == before);
        assert(history.release.order == Ordering::Release && write.tail.order == Ordering::Release);
        assert(write.tail.message_view.contains(history.release.message_view));
        assert(next.writer@.tickets.positions().tail == 2);
    }
}
