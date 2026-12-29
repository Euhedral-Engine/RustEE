// verus: proven
//! A capacity-one compact queue peeks each publication before clearing and reusing its slot.

use crate::queues::chunk::compact_payload::physical::{
    CompactBoundedState, CompactCommit, PublicationParts, packed_item,
};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::queue_utils::{INCREMENT, LINK_ADDRESS, MAX_SIZE};
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::ProducerPositions;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::front_history::poll::SlotClear;
use crate::queues::verus::front_history::read_after_publication;
use crate::queues::verus::sp_credit::represents;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::ptr::null_mut;
use std::sync::Arc;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(next =>
    with Tracked(protocol): Tracked<&CompactBoundedState<T>>,
        Tracked(writer): Tracked<PhysicalWriter>, Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(producer): Tracked<RoleRight>, Tracked(consumer): Tracked<&RoleRight>,
        Tracked(seen): Tracked<&mut ViewSeen>
        -> events: (Tracked<RoleRight>, Tracked<PhysicalWriter>, Ghost<(CompactCommit<T>, SlotClear<*mut u8>, ThreadView)>)
    requires
        !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
        protocol.matches_core(core), protocol.window_key().cells.len() == 2,
        writer.id() == protocol.writer_id(), old(reader).id() == protocol.reader_id(),
        old(reader)@.at_published_head(), !old(reader)@.republished, !old(reader)@.front_parked, !old(reader)@.parked,
        producer.matches(&core.role_fields().producer_flag()),
        consumer.matches(&core.role_fields().consumer_flag()),
        old(seen)@.contains(producer.required_view()), old(seen)@.contains(consumer.required_view()),
        old(seen)@.contains(protocol.initial_view()),
        old(seen)@.contains(old(reader)@.seen), old(seen)@.contains(writer@.seen),
        core.initial_allocation_view() matches Some(initial) && old(seen)@.contains(initial),
        old(reader)@.ticket == writer@.end, 0 <= old(reader)@.ticket <= 2,
        tail == 2 * writer@.end,
        writer@.tickets.positions().tail == tail,
        writer@.tickets.positions().epoch == tail + 2,
        writer@.tickets.valid(), !writer@.reserved,
    ensures
        next == tail + 2, events.0@ == producer,
        events.1@.id() == writer.id(), final(reader).id() == old(reader).id(),
        events.1@@.end == writer@.end + 1,
        events.1@@.tickets.positions() == (ProducerPositions {
            tail: writer@.tickets.positions().tail + 2,
            tail_stamp: events.1@@.tickets.positions().tail_stamp,
            ..writer@.tickets.positions()
        }),
        events.1@@.tickets.epoch_word() == writer@.tickets.epoch_word(),
        events.1@@.floor == writer@.floor,
        events.1@@.seen.contains(producer.required_view()),
        events.1@@.tickets.valid(), events.1@@.tickets.visible(events.1@@.seen),
        !events.1@@.reserved, events.1@@.pending_refresh.is_none(),
        final(reader)@.ticket == events.1@@.end,
        final(reader)@.at_published_head(), !final(reader)@.republished, !final(reader)@.front_parked, !final(reader)@.parked,
        final(reader)@.seen == final(seen)@,
        final(seen)@.contains(old(seen)@), final(seen)@.contains(events.1@@.seen),
        ({
            let i = old(reader)@.ticket % 2;
            let (published, cleared, borrowed_at) = events.2@;
            &&& borrowed_at.contains(old(reader)@.seen)
            &&& borrowed_at.contains(published.history().release.message_view)
            &&& cleared.after.contains(borrowed_at)
            &&& published.appends(protocol.slot_values(), i as usize, item, old(seen)@, published.history().release.message_view)
            &&& cleared.emptied.loc() == published.history().after.loc()
            &&& cleared.emptied.loc() == protocol.window_key().cells[i]
            &&& cleared.write.timestamp > published.history().release.timestamp
            &&& cleared.after.contains(published.history().release.message_view)
            &&& final(seen)@.contains(cleared.after)
            &&& cleared.emptied.get_timestamp(cleared.after) matches Some(stamp)
                && cleared.write.timestamp <= stamp
            &&& cleared.emptied.hist().get_value(cleared.write.timestamp) == Some(null_mut::<u8>())
        }),
)]
fn compact_turn<T: CompactPointer>(core: &Core<T, PointerSlot<T>>, tail: i64, item: T) -> i64 {
    proof_decl! {
        let tracked shared = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let ghost ticket = reader@.ticket;
        let ghost position = writer@.tickets.positions().tail;
        let ghost before = seen@;
        let ghost reader_seen = reader@.seen;
        let tracked returned;
        let tracked mut next_writer;
        let ghost write;
        let tracked enqueued;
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
        proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut *seen), Tracked(producer)
        => (Tracked(returned), Tracked(next_writer), Ghost(write), Tracked(enqueued)) }
        rear.publish_bounded_payload(core, item);
    }
    proof! { assert(INCREMENT == 2) by (compute); }
    let next = {
        proof_with! { Ghost(position) }
        crate::queues::queue_utils::sp_next_ticket(tail)
    };
    // SAFETY: This role owns the tail and just published the selected rear.
    unsafe {
        proof_with! { Tracked(shared), Tracked(&mut next_writer), Tracked(&mut *seen), Tracked(&returned) => Ghost(_tail_release) }
        core.commit_bounded_tail::<PublicationParts<T>, (), *mut u8>(next);
    }
    proof_decl! {
        let ghost head_read;
        let tracked cursor;
    }
    // SAFETY: The original reader holds the sole cursor and fixed head allocation.
    let (slot, head) = unsafe {
        proof_with! { Ghost(binding), Tracked(shared), Tracked(consumer), Tracked(&*reader), Tracked(&mut *seen)
        => (Tracked(cursor), Ghost(head_read)) }
        core.bounded_front_slot::<PublicationParts<T>, (), *mut u8>()
    };
    proof_decl! {
        let ghost observed;
        let tracked held;
        let ghost prior_view = seen@;
        let tracked claim_credit = vstd::invariant::create_open_invariant_credit();
    }
    // SAFETY: The sole reader still owns this published front, including its vacancy view.
    let acquired = unsafe {
        proof_with! {
            Tracked(consumer), Tracked(&mut *reader), Tracked(&mut *seen), Tracked(claim_credit)
                => (Tracked(held), Ghost(observed))
        }
        core.claim_compact_front()
    };
    proof_decl! {
        let ghost history = write.history();
        slot.bounded_word_is_tag();
        assert(slot.ptr.loc() == history.after.loc());
        assert(observed.slot.point.loc() == history.after.loc());
        ThreadView::contains_trans(history.seen_before, before, reader_seen);
        ThreadView::contains_trans(observed.slot.before, prior_view, history.release.message_view);
        read_after_publication(observed.slot, null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader_seen);
        assert(acquired.is_some());
        let tracked front = held.tracked_unwrap();
        front.project_core(core, *reader);
        assert(front.matches(slot, *reader));
        let ghost borrowed_at = seen@;
        ThreadView::contains_trans(borrowed_at, prior_view, reader_seen);
        let tracked restore = vstd::invariant::create_open_invariant_credit();
    }
    proof_decl! { let ghost peeked; }
    {
        // SAFETY: The reader carries the complete earlier clear, and holds the word until the borrow ends.
        let item = unsafe {
            proof_with! { Tracked(&front), Tracked(&*reader), Tracked(&*seen) }
            slot.peek_retained()
        };
        proof! { peeked = *item; }
    }
    proof_decl! { let ghost poll; let tracked claimed; }
    // SAFETY: This is the exact front sampled with the original consumer right.
    let recovered = unsafe {
        proof_with! { Tracked(protocol), Tracked(consumer), Tracked(&mut *reader), Tracked(&mut *seen),
        Tracked(cursor), Ghost(head_read), Tracked(Some(front)), Tracked(Some(restore)) => (Ghost(poll), Tracked(claimed)) }
        slot.poll_bounded_payload(core, head)
    };
    proof! {
        let ghost history = write.history();
        assert(*slot == *rear);
        slot.bounded_word_is_tag();
        assert(poll.front.point.loc() == history.after.loc());
        ThreadView::contains_trans(history.seen_before, before, reader_seen);
        read_after_publication(poll.front, null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader_seen);
        assert(recovered.is_some());
        assert(claimed.is_some());
        let tracked claimed = claimed.tracked_unwrap();
        claimed.agrees_with(&enqueued);
        let hit = poll.consumed.unwrap();
        assert(hit.publication == write.payload);
        write.item_matches_record();
        assert(write.item() == item);
        assert(recovered.unwrap() == item);
        assert(peeked == item);
        assert(hit.publication.1@.value() == poll.front.word);
        assert(hit.reload.word == poll.front.word);
        assert(hit.reload.read.timestamp == poll.front.read.timestamp);
        assert(recovered.unwrap() == packed_item(hit.publication));
        assert(poll.front.word.addr() != 0 && poll.front.word.addr() != LINK_ADDRESS);
        assert(poll.front.read.timestamp == history.release.timestamp);
        assert(poll.front.word == history.message.word);
        assert(hit.reload.word == write.raw());
        assert(write.appends(protocol.slot_values(), (ticket % 2) as usize, item, before, history.release.message_view));
    }
    proof_decl! { let ghost completed = (write, poll.consumed.unwrap().clear, borrowed_at); }
    proof_with! { |= (Tracked(returned), Tracked(next_writer), Ghost(completed)) }
    next
}

#[verus_verify]
fn the_same_compact_slot_is_reused_after_its_previous_item_is_polled<T: CompactPointer>(
    first: T,
    second: T,
    third: T,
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
        Tracked(consumer_seen), Tracked(start), Tracked(pending), _) }
        Core::<T, PointerSlot<T>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_compact_bounded_protocol();
    }
    let owner = Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, mut entry, words, allocation, slots, writer) = attached;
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
        let ghost intervening;
        let tracked producer_after_first;
        let tracked mut writer_after_first;
    }
    let tail = {
        proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut reader),
        Tracked(producer), Tracked(&consumer), Tracked(&mut seen) => (Tracked(producer_after_first), Tracked(writer_after_first), Ghost(original)) }
        compact_turn(core, 0, first)
    };
    // SAFETY: The matching producer has exhausted its original credit.
    let refreshed = unsafe {
        proof_with! { Tracked(shared), Tracked(&mut writer_after_first), Tracked(&mut entry), Tracked(&producer_after_first),
        Tracked(&mut seen), Tracked(Some(&reader)) => Ghost(_first_renewal) }
        core.refresh_bounded_offer::<PublicationParts<T>, (), *mut u8>(tail)
    };
    proof_decl! {
        assert(refreshed.is_some());
        let tracked producer_after_second;
        let tracked mut writer_after_second;
    }
    let tail = {
        proof_with! { Tracked(protocol), Tracked(writer_after_first), Tracked(&mut reader),
        Tracked(producer_after_first), Tracked(&consumer), Tracked(&mut seen) => (Tracked(producer_after_second), Tracked(writer_after_second), Ghost(intervening)) }
        compact_turn(core, tail, second)
    };
    // SAFETY: The matching producer exhausted the renewed credit at the second slot.
    let refreshed = unsafe {
        proof_with! { Tracked(shared), Tracked(&mut writer_after_second), Tracked(&mut entry), Tracked(&producer_after_second),
        Tracked(&mut seen), Tracked(Some(&reader)) => Ghost(_second_renewal) }
        core.refresh_bounded_offer::<PublicationParts<T>, (), *mut u8>(tail)
    };
    proof_decl! {
        assert(refreshed.is_some());
        let ghost wrapped;
    }
    {
        proof_with! { Tracked(protocol), Tracked(writer_after_second), Tracked(&mut reader),
        Tracked(producer_after_second), Tracked(&consumer), Tracked(&mut seen) => (_, _, Ghost(wrapped)) }
        compact_turn(core, tail, third);
    }
    proof! {
        assert(intervening.2.contains(original.1.after));
        assert(wrapped.2.contains(intervening.1.after));
        ThreadView::contains_trans(wrapped.2, intervening.1.after, intervening.2);
        ThreadView::contains_trans(wrapped.2, intervening.2, original.1.after);
        assert(wrapped.2.contains(original.1.after));
        assert(wrapped.2.contains(wrapped.0.history().release.message_view));
        assert(wrapped.0.history().after.loc() == original.0.history().after.loc());
        assert(wrapped.0.history().before.loc() == original.1.emptied.loc());
        assert(wrapped.0.history().seen_before.contains(original.1.after));
        wrapped.0.history().before.get_timestamp_loc(original.1.emptied, original.1.after);
        wrapped.0.history().before.get_timestamp_monotonic(wrapped.0.history().seen_before, original.1.after);
        assert(original.1.write.timestamp < wrapped.0.history().release.timestamp);
    }
    {
        proof_with! { Tracked(reader) }
        core.return_compact_bounded_reader();
    }
}
