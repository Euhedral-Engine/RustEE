// verus: proven
//! Checked bounded poll calls through native front selection for both slot types.

use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{CompactPointer, EMPTY, FULL, PointerSlot, TaggedSlot};
use crate::queues::core::Core;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn releases_the_original_compact_item_into_the_adopted_bounded_allocation<T: CompactPointer>(
    item: T,
) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked producer_seen;
        let tracked consumer;
        let tracked consumer_seen;
        let tracked start;
        let tracked pending;
        let ghost original = item;
    }
    let mut core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), _) }
        Core::<T, PointerSlot<T>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_compact_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, _, words, allocation, slot_view, writer) = attached;
        let tracked producer = producer.tracked_unwrap();
        let tracked consumer = consumer.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = producer_seen.join(consumer_seen).join(words).join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(writer@.end) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
        let tracked returned;
        let tracked mut next_writer;
        let ghost publication;
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&producer), Tracked(&mut seen) }
        core.bounded_tail_slot(0)
    };
    // SAFETY: The producer owns this original vacant rear slot.
    unsafe {
        proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut seen), Tracked(producer) => (Tracked(returned), Tracked(next_writer), Ghost(publication), _) }
        slot.publish_bounded_payload(core, item);
    }
    proof! {
        assert(next_writer@.end == 1);
        assert(next_writer@.tickets.positions().tail == 0);
        assert(returned.matches(&core.role_fields().producer_flag()));
        assert(publication.item() == original);
        assert(publication.history().message.word.addr() != 0);
        assert(seen@.contains(publication.history().message.message));
    }
    let next = {
        proof_with! { Ghost(0) }
        crate::queues::queue_utils::sp_next_ticket(0)
    };
    proof_decl! {
        assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
        assert(crate::queues::verus::sp_credit::represents(next, 2));
        let ghost previous_tickets = next_writer@.tickets;
        let ghost before_commit = seen@;
        let ghost commit;
    }
    // SAFETY: The producer owns the tail and has published exactly this slot.
    unsafe {
        proof_with! {
            Tracked(invariant), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(&returned) => Ghost(commit)
        }
        core.commit_bounded_tail::<compact::PublicationParts<T>, (), *mut u8>(next);
    }
    proof! {
        assert(commit.order == Ordering::Release);
        assert(next_writer@.end == 1);
        let tickets = next_writer@.tickets;
        assert(previous_tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.valid() && tickets.visible(seen@));
        assert(previous_tickets.positions().tail_stamp < commit.timestamp);
        assert(tickets.positions() == (crate::queues::sp_access::verus::ProducerPositions {
            tail: 2, tail_stamp: commit.timestamp, ..previous_tickets.positions()
        }));
        assert(tickets.epoch_word() == previous_tickets.epoch_word());
        assert(euhedral_weak_memory::atomic_weak::store_release(
            previous_tickets.tail_word(), tickets.tail_word(), before_commit, seen@,
            next, commit.timestamp, commit.message_view));
        assert(seen@.contains(publication.history().message.message));
    }
    proof_decl! { let tracked cursor; let ghost head_read; }
    // SAFETY: This reader owns the stationary front cursor of the original bounded allocation.
    let (front, head) = unsafe {
        proof_with! {
            Ghost(binding), Tracked(invariant), Tracked(&consumer), Tracked(&reader),
            Tracked(&mut seen) => (Tracked(cursor), Ghost(head_read))
        }
        core.bounded_front_slot::<compact::PublicationParts<T>, (), *mut u8>()
    };
    proof! { front.bounded_word_is_tag(); }
    proof_decl! {
        let ghost prior_reader = reader@;
        let ghost before_poll = seen@;
        let ghost events;
    }
    // SAFETY: The same consumer holds the original slot and the sampled bounded head.
    let recovered = unsafe {
        proof_with! {
            Tracked(protocol), Tracked(&consumer), Tracked(&mut reader), Tracked(&mut seen),
            Tracked(cursor), Ghost(head_read), Tracked(None), Tracked(None) => (Ghost(events), _)
        }
        front.poll_bounded_payload(core, head)
    };
    proof! {
        assert(seen@.contains(before_poll));
        assert(!reader@.claimed() && reader@.at_published_head());
        if recovered.is_some() {
            let hit = events.consumed.unwrap();
            assert(reader@.ticket == prior_reader.ticket + 1);
            assert(reader@.published == prior_reader.published + 1);
            assert(compact::records(protocol.slot_values(), events.front.index, hit.publication,
                events.front.point, events.front.publication.unwrap()));
            assert(recovered.unwrap() == compact::packed_item(hit.publication));
            assert(events.front.word.addr() != 0);
            assert(events.front.word.addr() != crate::queues::queue_utils::LINK_ADDRESS);
            assert(hit.publication.1@.value() == events.front.word);
            assert(hit.publication.1@.timestamp() == events.front.read.timestamp);
            assert(hit.publication.1@.message_view() == events.front.read.message_view);
            assert(hit.reload.point == events.front.point);
            assert(hit.reload.word == events.front.word);
            assert(hit.reload.read.timestamp == events.front.read.timestamp);
            assert(hit.reload.read.message_view == events.front.read.message_view);
            assert(euhedral_weak_memory::atomic_weak::load_relaxed(hit.reload.point, events.front.after,
                hit.clear.before, events.front.word, hit.reload.read.timestamp, hit.reload.read.message_view));
            assert(hit.clear.prior == events.front.point);
            assert(hit.clear.emptied.loc() == front.bounded_word());
            assert(euhedral_weak_memory::atomic_weak::store_relaxed(hit.clear.prior, hit.clear.emptied,
                hit.clear.before, hit.clear.after, core::ptr::null_mut::<u8>(), hit.clear.write.timestamp, hit.clear.write.message_view));
            assert(hit.clear.emptied.hist() == hit.clear.prior.hist().insert(
                hit.clear.write.timestamp, core::ptr::null_mut::<u8>(), hit.clear.write.message_view));
            assert(hit.head.prior.word().loc() == core.head_counter().loc());
            assert(hit.head.published.word().loc() == core.head_counter().loc());
            assert(hit.head.word == vstd::wrapping::i64_specs::wrapping_add(head, 2));
            assert(hit.head.published.positions() == hit.head.prior.positions().insert(
                hit.head.write.timestamp, 2 * reader@.published));
            assert(hit.head.published.word().hist() == hit.head.prior.word().hist().insert(
                hit.head.write.timestamp, hit.head.word, hit.head.write.message_view));
            assert(euhedral_weak_memory::atomic_weak::store_release(hit.head.prior.word(), hit.head.published.word(),
                hit.clear.after, seen@, hit.head.word, hit.head.write.timestamp, hit.head.write.message_view));
            assert(hit.head.write.message_view.contains(hit.clear.after));
        } else {
            assert(reader@ == prior_reader && events.consumed.is_none());
            assert(events.front.publication.is_none() && events.front.word == core::ptr::null_mut::<u8>());
            assert(events.front.after == seen@);
        }
    }
    {
        proof_with! { Tracked(reader) }
        core.return_compact_bounded_reader();
    }
}

#[verus_verify]
fn releases_the_original_tagged_item_into_the_adopted_bounded_allocation(item: u64) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked producer_seen;
        let tracked consumer;
        let tracked consumer_seen;
        let tracked start;
        let tracked pending;
        let ghost original = item;
    }
    let mut core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), _) }
        Core::<u64, TaggedSlot<u64>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_tagged_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, _, words, allocation, slot_view, mut next_writer) = attached;
        let tracked producer = producer.tracked_unwrap();
        let tracked consumer = consumer.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = producer_seen.join(consumer_seen).join(words).join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(next_writer@.end) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
        let tracked returned;
        let ghost publication;
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&producer), Tracked(&mut seen) }
        core.bounded_tail_slot(0)
    };
    proof_decl! { let ghost before = seen@; }
    // SAFETY: The producer owns this original vacant rear slot.
    unsafe {
        proof_with! { Tracked(protocol), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(producer) => (Tracked(returned), Ghost(publication), _) }
        slot.publish_bounded_payload(core, item);
    }
    proof! {
        assert(next_writer@.end == 1);
        assert(next_writer@.tickets.positions().tail == 0);
        assert(returned.matches(&core.role_fields().producer_flag()));
        assert(publication.payload.0.value().value() == original);
        assert(publication.message.word == FULL);
        assert(publication.before.loc() == key.window.cells[0]);
        assert(publication.after.loc() == key.window.cells[0]);
        assert(publication.before.hist().get_value(publication.empty) == Some(EMPTY));
        assert(publication.empty < publication.release.timestamp);
        assert(publication.release.order == Ordering::Release);
        assert(publication.after.hist() == publication.before.hist().insert(
            publication.release.timestamp, FULL, publication.release.message_view));
        assert(publication.release.message_view == seen@);
        assert(!publication.before.hist().contains_timestamp(publication.release.timestamp));
        assert(publication.seen_before.contains(before));
    }
    let next = {
        proof_with! { Ghost(0) }
        crate::queues::queue_utils::sp_next_ticket(0)
    };
    proof_decl! {
        assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
        assert(crate::queues::verus::sp_credit::represents(next, 2));
        let ghost commit;
    }
    // SAFETY: The producer owns the tail and has published exactly this slot.
    unsafe {
        proof_with! {
            Tracked(invariant), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(&returned) => Ghost(commit)
        }
        core.commit_bounded_tail::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>, u8>(next);
    }
    proof! {
        assert(commit.order == Ordering::Release);
        assert(next_writer@.tickets.tail_word().loc() == core.tail_counter().loc());
        assert(next_writer@.tickets.positions().tail == 2);
        assert(seen@.contains(publication.message.message));
    }
    proof_decl! { let tracked cursor; let ghost head_read; }
    // SAFETY: This reader owns the stationary front cursor of the original bounded allocation.
    let (front, head) = unsafe {
        proof_with! {
            Ghost(binding), Tracked(invariant), Tracked(&consumer), Tracked(&reader),
            Tracked(&mut seen) => (Tracked(cursor), Ghost(head_read))
        }
        core.bounded_front_slot::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>, u8>()
    };
    proof! { front.bounded_word_is_tag(); }
    proof_decl! {
        let ghost prior_reader = reader@;
        let ghost before_poll = seen@;
        let ghost events;
    }
    // SAFETY: The same consumer holds the original slot and the sampled bounded head.
    let recovered = unsafe {
        proof_with! {
            Tracked(protocol), Tracked(&consumer), Tracked(&mut reader), Tracked(&mut seen),
            Tracked(cursor), Ghost(head_read) => (Ghost(events), _)
        }
        front.poll_bounded_payload(core, head)
    };
    proof! {
        assert(seen@.contains(before_poll));
        assert(!reader@.claimed() && reader@.at_published_head());
        if recovered.is_some() {
            let hit = events.consumed.unwrap();
            assert(reader@.ticket == prior_reader.ticket + 1);
            assert(reader@.published == prior_reader.published + 1);
            assert(tagged::records(protocol.slot_values(), events.front.index, hit.publication,
                events.front.point, events.front.publication.unwrap()));
            assert(recovered.unwrap() == hit.publication.0.value().value());
            assert(events.front.word == FULL);
            assert(hit.publication.0.value().id() == front.value.id());
            assert(hit.publication.1@.0.timestamp == events.front.read.timestamp);
            assert(hit.publication.1@.0.message_view == events.front.read.message_view);
            assert(hit.clear.prior == events.front.point);
            assert(hit.clear.emptied.loc() == front.bounded_word());
            assert(euhedral_weak_memory::atomic_weak::store_relaxed(hit.clear.prior, hit.clear.emptied,
                hit.clear.before, hit.clear.after, EMPTY, hit.clear.write.timestamp, hit.clear.write.message_view));
            assert(hit.clear.emptied.hist() == hit.clear.prior.hist().insert(
                hit.clear.write.timestamp, EMPTY, hit.clear.write.message_view));
            assert(hit.head.prior.word().loc() == core.head_counter().loc());
            assert(hit.head.published.word().loc() == core.head_counter().loc());
            assert(hit.head.word == vstd::wrapping::i64_specs::wrapping_add(head, 2));
            assert(hit.head.published.positions() == hit.head.prior.positions().insert(
                hit.head.write.timestamp, 2 * reader@.published));
            assert(hit.head.published.word().hist() == hit.head.prior.word().hist().insert(
                hit.head.write.timestamp, hit.head.word, hit.head.write.message_view));
            assert(euhedral_weak_memory::atomic_weak::store_release(hit.head.prior.word(), hit.head.published.word(),
                hit.clear.after, seen@, hit.head.word, hit.head.write.timestamp, hit.head.write.message_view));
            assert(hit.head.write.message_view.contains(hit.clear.after));
        } else {
            assert(reader@ == prior_reader && events.consumed.is_none());
            assert(events.front.publication.is_none() && events.front.word == EMPTY);
            assert(events.front.after == seen@);
        }
    }
    {
        proof_with! { Tracked(reader) }
        core.return_tagged_bounded_reader();
    }
}
