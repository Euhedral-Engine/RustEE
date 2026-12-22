// verus: proven
//! A capacity-one tagged queue wraps from its second physical slot to its first.

use crate::queues::chunk::slot_link::TaggedCommit;
use crate::queues::chunk::tagged_payload::physical::{
    PublicationParts, TaggedBoundedState, Vacancy,
};
use crate::queues::chunk::{EMPTY, FULL, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE};
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::ProducerPositions;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::front_history::FrontRead;
use crate::queues::verus::front_history::poll::SlotClear;
use crate::queues::verus::sp_credit::represents;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::Arc;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

proof fn cannot_read_the_preceding_vacancy(
    event: FrontRead<u8>, publish: TaggedCommit<u64>, reader_seen: ThreadView,
)
    requires
        event.at(publish.after.loc(), event.ticket, event.index, EMPTY, event.before, event.after),
        event.follows_vacancy_floor(reader_seen),
        publish.before.loc() == publish.after.loc(),
        publish.seen_before.contains(reader_seen), event.before.contains(publish.release.message_view),
        euhedral_weak_memory::atomic_weak::store_timestamp_in_view(publish.before, publish.after,
            publish.seen_before, publish.release.message_view, publish.release.message_view, publish.release.timestamp),
    ensures
        event.publication.is_some(),
        publish.release.timestamp <= event.read.timestamp,
{
    event.point.get_timestamp_loc(publish.before, reader_seen);
    publish.before.get_timestamp_monotonic(publish.seen_before, reader_seen);
    event.point.get_timestamp_loc(publish.after, publish.release.message_view);
    event.point.get_timestamp_monotonic(event.before, publish.release.message_view);
    assert(event.empty < publish.release.timestamp <= event.read.timestamp);
}
}

#[verus_verify]
#[verus_spec(next =>
    with Tracked(protocol): Tracked<&TaggedBoundedState<u64>>,
        Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(producer): Tracked<RoleRight>, Tracked(consumer): Tracked<&RoleRight>,
        Tracked(seen): Tracked<&mut ViewSeen>
        -> events: (Tracked<RoleRight>, Ghost<(TaggedCommit<u64>, SlotClear<u8>)>)
    requires
        protocol.matches_core(core), protocol.window_key().cells.len() == 2,
        old(writer).id() == protocol.writer_id(), old(reader).id() == protocol.reader_id(),
        old(reader)@.at_published_head(), !old(reader)@.parked,
        producer.matches(&core.role_fields().producer_flag()),
        consumer.matches(&core.role_fields().consumer_flag()),
        old(seen)@.contains(producer.required_view()), old(seen)@.contains(consumer.required_view()),
        old(seen)@.contains(protocol.initial_view()),
        old(seen)@.contains(old(reader)@.seen), old(seen)@.contains(old(writer)@.seen),
        core.initial_allocation_view() matches Some(initial) && old(seen)@.contains(initial),
        old(reader)@.ticket == old(writer)@.end, 0 <= old(reader)@.ticket <= 2,
        tail == 2 * old(writer)@.end,
        old(writer)@.tickets.positions().tail == tail,
        old(writer)@.tickets.positions().epoch == tail + 2,
        old(writer)@.tickets.valid(), !old(writer)@.reserved,
    ensures
        next == tail + 2, events.0@ == producer,
        final(writer).id() == old(writer).id(), final(reader).id() == old(reader).id(),
        final(writer)@.end == old(writer)@.end + 1,
        final(writer)@.tickets.positions() == (ProducerPositions {
            tail: old(writer)@.tickets.positions().tail + 2,
            tail_stamp: final(writer)@.tickets.positions().tail_stamp,
            ..old(writer)@.tickets.positions()
        }),
        final(writer)@.tickets.epoch_word() == old(writer)@.tickets.epoch_word(),
        final(writer)@.floor == old(writer)@.floor,
        final(writer)@.seen.contains(producer.required_view()),
        final(writer)@.tickets.valid(), final(writer)@.tickets.visible(final(writer)@.seen),
        !final(writer)@.reserved, final(writer)@.pending_refresh.is_none(),
        final(reader)@.ticket == final(writer)@.end,
        final(reader)@.at_published_head(), !final(reader)@.parked,
        final(reader)@.seen == final(seen)@,
        final(seen)@.contains(old(seen)@), final(seen)@.contains(final(writer)@.seen),
        ({
            let i = old(reader)@.ticket % 2;
            let (published, cleared) = events.1@;
            &&& published.appends(&protocol.slot_values()[i], item, old(seen)@, published.release.message_view)
            &&& cleared.emptied.loc() == published.after.loc()
            &&& cleared.emptied.loc() == protocol.window_key().cells[i]
            &&& cleared.write.timestamp > published.release.timestamp
            &&& cleared.after.contains(published.release.message_view)
            &&& final(seen)@.contains(cleared.after)
            &&& cleared.emptied.get_timestamp(cleared.after) matches Some(stamp)
                && cleared.write.timestamp <= stamp
            &&& cleared.emptied.hist().get_value(cleared.write.timestamp) == Some(EMPTY)
        }),
)]
fn tagged_turn(core: &Core<u64, TaggedSlot<u64>>, tail: i64, item: u64) -> i64 {
    proof_decl! {
        let tracked shared = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let ghost ticket = reader@.ticket;
        let ghost position = writer@.tickets.positions().tail;
        let ghost before = seen@;
        let ghost reader_seen = reader@.seen;
        let tracked returned;
        let ghost write;
        let ghost _tail_release;
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        core.index_at_ticket(tail, ticket, 1);
    }
    // SAFETY: The matching producer owns the stationary rear cursor.
    let rear = unsafe {
        proof_with! { Ghost(binding), Tracked(&producer), Tracked(&mut *seen) }
        core.bounded_tail_slot(tail)
    };
    // SAFETY: Credit authorizes initialization of this exact vacant rear.
    unsafe {
        proof_with! { Tracked(protocol), Tracked(&mut *writer), Tracked(&mut *seen), Tracked(producer)
        => (Tracked(returned), Ghost(write)) }
        rear.publish_bounded_payload(core, item);
    }
    proof! { assert(INCREMENT == 2) by (compute); }
    let next = {
        proof_with! { Ghost(position) }
        crate::queues::queue_utils::sp_next_ticket(tail)
    };
    // SAFETY: This role owns the tail and just published the selected rear.
    unsafe {
        proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(&mut *seen), Tracked(&returned) => Ghost(_tail_release) }
        core.commit_bounded_tail::<PublicationParts<u64>, Vacancy<u64>, u8>(next);
    }
    proof_decl! {
        let ghost head_read;
        let tracked cursor;
    }
    // SAFETY: The original reader holds the sole cursor and fixed head allocation.
    let (slot, head) = unsafe {
        proof_with! { Ghost(binding), Tracked(shared), Tracked(consumer), Tracked(&*reader), Tracked(&mut *seen)
        => (Tracked(cursor), Ghost(head_read)) }
        core.bounded_front_slot::<PublicationParts<u64>, Vacancy<u64>, u8>()
    };
    proof_decl! { let ghost poll; }
    // SAFETY: This is the exact front sampled with the original consumer right.
    let recovered = unsafe {
        proof_with! { Tracked(protocol), Tracked(consumer), Tracked(&mut *reader), Tracked(&mut *seen),
        Tracked(cursor), Ghost(head_read) => Ghost(poll) }
        slot.poll_bounded_payload(core, head)
    };
    proof! {
        assert(*slot == *rear);
        slot.bounded_word_is_tag();
        assert(poll.front.point.loc() == write.after.loc());
        ThreadView::contains_trans(write.seen_before, before, reader_seen);
        cannot_read_the_preceding_vacancy(poll.front, write, reader_seen);
        assert(recovered.is_some());
        assert(poll.front.word == FULL);
        assert(write.release.timestamp <= poll.front.read.timestamp);
        assert(write.appends(&protocol.slot_values()[ticket % 2], item, before, write.release.message_view));
    }
    proof_decl! { let ghost completed = (write, poll.consumed.unwrap().clear); }
    proof_with! { |= (Tracked(returned), Ghost(completed)) }
    next
}

#[verus_verify]
fn the_same_tagged_slot_is_reused_after_its_previous_item_is_polled(
    first: u64,
    second: u64,
    third: u64,
) {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked producer_seen;
        let tracked consumer;
        let tracked consumer_seen;
        let tracked start;
        let tracked pending;
    }
    let mut core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer),
        Tracked(consumer_seen), Tracked(start), Tracked(pending)) }
        Core::<u64, TaggedSlot<u64>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_tagged_bounded_protocol();
    }
    let owner = Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, mut entry, words, allocation, slots, mut writer) = attached;
        let tracked producer = producer.tracked_unwrap();
        let tracked consumer = consumer.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked shared = protocol.borrow_slots(core);
        let tracked mut seen = producer_seen.join(consumer_seen).join(words).join(allocation).join(slots);
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(protocol.window_key().cells.len() == 2);
        let ghost original;
        let ghost _first_renewal;
        let ghost _second_renewal;
        let tracked producer_after_first;
    }
    let tail = {
        proof_with! { Tracked(protocol), Tracked(&mut writer), Tracked(&mut reader),
        Tracked(producer), Tracked(&consumer), Tracked(&mut seen) => (Tracked(producer_after_first), Ghost(original)) }
        tagged_turn(core, 0, first)
    };
    // SAFETY: The matching producer has exhausted its original credit.
    let refreshed = unsafe {
        proof_with! { Tracked(shared), Tracked(&mut writer), Tracked(&mut entry), Tracked(&producer_after_first),
        Tracked(&mut seen), Tracked(Some(&reader)) => Ghost(_first_renewal) }
        core.refresh_bounded_offer::<PublicationParts<u64>, Vacancy<u64>, u8>(tail)
    };
    proof_decl! {
        assert(refreshed.is_some());
        let tracked producer_after_second;
    }
    let tail = {
        proof_with! { Tracked(protocol), Tracked(&mut writer), Tracked(&mut reader),
        Tracked(producer_after_first), Tracked(&consumer), Tracked(&mut seen) => (Tracked(producer_after_second), _) }
        tagged_turn(core, tail, second)
    };
    // SAFETY: The matching producer exhausted the renewed credit at the second slot.
    let refreshed = unsafe {
        proof_with! { Tracked(shared), Tracked(&mut writer), Tracked(&mut entry), Tracked(&producer_after_second),
        Tracked(&mut seen), Tracked(Some(&reader)) => Ghost(_second_renewal) }
        core.refresh_bounded_offer::<PublicationParts<u64>, Vacancy<u64>, u8>(tail)
    };
    proof_decl! {
        assert(refreshed.is_some());
        let ghost wrapped;
    }
    {
        proof_with! { Tracked(protocol), Tracked(&mut writer), Tracked(&mut reader),
        Tracked(producer_after_second), Tracked(&consumer), Tracked(&mut seen) => (_, Ghost(wrapped)) }
        tagged_turn(core, tail, third);
    }
    proof! {
        assert(wrapped.0.after.loc() == original.0.after.loc());
        assert(wrapped.0.before.loc() == original.1.emptied.loc());
        assert(wrapped.0.seen_before.contains(original.1.after));
        wrapped.0.before.get_timestamp_loc(original.1.emptied, original.1.after);
        wrapped.0.before.get_timestamp_monotonic(wrapped.0.seen_before, original.1.after);
        assert(original.1.write.timestamp < wrapped.0.release.timestamp);
    }
    {
        proof_with! { Tracked(reader) }
        core.return_tagged_bounded_reader();
    }
}
