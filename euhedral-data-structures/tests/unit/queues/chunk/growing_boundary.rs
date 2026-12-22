// verus: proven
//! A tagged consumer enters the successor and recycles the previous chunk before the tail moves.

use crate::queues::chunk::{EMPTY, FULL, TaggedSlot};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn the_consumer_recycles_after_link_before_the_tail_cursor_moves() {
    use crate::queues::chunk::empty_slots::{
        tagged_initialization_matches, tagged_physical_cell_matches,
    };
    use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw, recover_raw};
    use crate::queues::chunk::tagged_allocation::project_initial_tag;
    use crate::queues::chunk::{Chunk, ring::Ring};
    use crate::queues::core::{ConsumerState, ProducerState};
    use crate::queues::core_config::Config;
    use crate::queues::queue_utils::{INCREMENT, LINK, rounded_power_of_two};
    use crate::queues::sp_access::{ChunkEntry, QueueWord};
    use crate::queues::verus::sp_credit::{represents, sees_latest};
    use euhedral_weak_memory::atomic_weak::{load_acquire, store_relaxed};
    use vstd::arithmetic::power2::pow2;

    proof_decl! {
        let tracked initial;
        let tracked mut first_entry;
        let tracked first_entry_seen;
        let tracked mut tickets;
        let tracked mut head_right;
        let tracked credit_seen;
        let tracked mut cache;
        let tracked mut next;
        let tracked next_seen;
        let ghost null_stamp;
        let tracked owned_seen;
        let tracked owner;
        let tracked recycle_parts;
    }
    let old_box = {
        proof_with! { => (Tracked(first_entry), Tracked(first_entry_seen), Tracked(initial), Tracked(next), Tracked(next_seen), Ghost(null_stamp)) }
        Chunk::<u64>::new(2)
    };
    let config = Config::new(2);
    proof! {
        assert(pow2(1) == 2) by { reveal(vstd::arithmetic::power::pow); }
        rounded_power_of_two(2, 1);
        ThreadView::contains_refl(first_entry_seen@);
        assert(config.credit_window() == 2);
    }
    let (tail_word, initial_head, initial_epoch) = {
        proof_with! { Tracked(&mut first_entry), Tracked(first_entry_seen) => (Tracked(tickets), Tracked(head_right), Tracked(cache), Tracked(credit_seen)) }
        QueueWord::new_tickets(&config)
    };
    let old_owner = {
        proof_with! { => Tracked(owned_seen) }
        DetachedChunk::from_box(old_box)
    };
    let old_pointer = {
        proof_with! { => Tracked(owner) }
        old_owner.into_raw_parts()
    };
    proof_decl! { let tracked mut head_point; }
    let consumer = {
        proof_with! { => Tracked(head_point) }
        ConsumerState::new(initial_head, old_pointer)
    };
    let head_word = consumer.head_word_ref();
    proof_decl! {
        let tracked mut tail_point;
        let tracked tail_initial_view;
        let ghost tail_stamp;
        let tracked mut waiting;
    }
    let producer = {
        proof_with! { => (Tracked(tail_point), Tracked(tail_initial_view), Ghost(tail_stamp), Tracked(waiting)) }
        ProducerState::new(initial_epoch, old_pointer)
    };
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        assert(exists |shift: nat| shift < usize::BITS && 1 == #[trigger] pow2(shift)) by {
            assert(0nat < usize::BITS);
            assert(pow2(0) == 1);
        };
        let ghost original = owner;
        let ghost accepts = |chunk: Chunk<u64>| chunk == original.chunk_value();
    }
    let recycler = {
        proof_with! { Ghost(1), Ghost(accepts), Ghost(71) => Tracked(recycle_parts) }
        Ring::<Chunk<u64>>::new(1)
    };
    proof_decl! {
        tagged_initialization_matches(original.chunk_value().slot_values(), initial);
        project_initial_tag(original.chunk_value().slot_values(), initial, 0);
        project_initial_tag(original.chunk_value().slot_values(), initial, 1);
        let tracked (mut slots, slot_view) = initial;
        let tracked (last_value, mut last_tag, Ghost(last_start)) = slots.tracked_remove(0);
        let tracked (_value, mut tag, Ghost(start)) = slots.tracked_remove(1);
        let tracked (ring, _, mut ring_tail, recycler_seen) = recycle_parts;
        let tracked mut seen = owned_seen.join(next_seen).join(slot_view).join(recycler_seen).join(credit_seen).join(tail_initial_view);
        ThreadView::contains_refl(owned_seen@);
        let ghost last_clear;
        let ghost prior_slot_seen;
        let tracked filled;
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
        proof_decl! {
            last_tag.get_timestamp_monotonic(seen@, slot_view@);
        }
        {
            proof_with! { Tracked(last_value), Tracked(&mut last_tag), Tracked(&mut seen), Ghost(last_start.0) => Tracked(filled) }
            slot.publish_payload(37);
        }
        proof_decl! {
            assert(tickets.positions().tail == 0);
            assert(INCREMENT == 2) by (compute);
            assert(represents(2, tickets.positions().tail + 1 * INCREMENT as int));
            let ghost stamps = (tickets.positions().tail_stamp, tickets.positions().epoch_stamp);
        }
        {
            proof_with! { Tracked(&mut tickets), Tracked(&mut seen), Ghost(stamps), Ghost(1) => _ }
            tail_word.sp_publish_tail(2);
        }
    }
    proof_decl! { let tracked mut cursor; }
    let first_head = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
        proof_decl! {
            let ghost acquired;
            let ghost before_read = seen@;
        }
        let state = {
            proof_with! { Tracked(&last_tag), Tracked(&mut seen), Tracked(None) => (_, Ghost(acquired)) }
            slot.state.observe_link::<Chunk<u64>>()
        };
        proof_decl! {
            assert(load_acquire(last_tag, before_read, seen@, state, acquired.timestamp, acquired.message_view));
            assert(acquired.timestamp == filled.receipt().timestamp);
            assert(state == FULL);
            let tracked readable = filled.access(slot, last_tag, seen);
        }
        let item = {
            proof_with! { Tracked(readable), Tracked(&mut last_tag), Tracked(&mut seen) => (_, Ghost(last_clear), Ghost(prior_slot_seen)) }
            slot.take_payload()
        };
        proof! { assert(item == 37); }
    }
    let boundary_ticket = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(first_head)
    };
    {
        proof_with! { Tracked(&mut head_right), Tracked(&mut seen), Tracked(cursor) => _ }
        head_word.sc_publish_head(boundary_ticket);
    }
    proof_decl! {
        let tracked mut pending_tickets = Some(tickets);
        let tracked mut successor_entry;
        let tracked marker_view;
    }
    proof_decl! { let ghost original_cursor = tail_point; }
    let successor_slots = {
        proof_with! { => _ }
        crate::queues::chunk::empty_slots::boxed_empty::<TaggedSlot<u64>>(2)
    };
    let successor_box = {
        proof_with! { Tracked(&mut pending_tickets), Ghost(2) => (_, _, _, Tracked(successor_entry), Tracked(marker_view)) }
        Chunk::<u64>::assemble(successor_slots, false)
    };
    proof_decl! { let tracked new_lease; let tracked new_view; }
    let successor_owner = {
        proof_with! { => Tracked(new_view) }
        DetachedChunk::from_box(successor_box)
    };
    let new_pointer = {
        proof_with! { => Tracked(new_lease) }
        successor_owner.into_raw_parts()
    };
    proof_decl! { let tracked mut next_tickets = pending_tickets.tracked_unwrap(); }
    {
        // The sole producer changes its local cache before publishing the link.
        let waiting_for_entry = unsafe {
            proof_with! { Tracked(&mut waiting) }
            producer.waiting()
        };
        proof_with! { Tracked(&next_tickets), Tracked(&mut cache) }
        ChunkEntry::wait_for_entry(waiting_for_entry);
    }
    proof_decl! {
        seen = seen.join(marker_view);
        let tracked staged;
        let tracked staged_link;
        let tracked published;
        let tracked released;
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            next.get_timestamp_monotonic(seen@, next_seen@);
            tag.get_timestamp_monotonic(seen@, slot_view@);
        }
        {
            proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(new_lease), Tracked(new_view), Tracked(Some(&successor_entry)), Ghost(slot.state.loc()), Ghost(null_stamp) => (Tracked(staged), Tracked(staged_link), _) }
            chunk.successor().stage(new_pointer);
        }
        proof_decl! {
            let ghost before_link = seen@;
            tail_point.get_timestamp_monotonic(seen@, tail_initial_view@);
            next_tickets.tail_word().get_timestamp_monotonic(seen@, credit_seen@);
            next_tickets.epoch_word().get_timestamp_monotonic(seen@, credit_seen@);
            slot.bounded_word_is_tag();
            tagged_physical_cell_matches(*slot);
            let tracked bound = staged_link.bind_cursor(
                &tail_point, &owner, &first_entry, &next_tickets, &seen, config.ring_layout(), 2, tail_stamp,
            );
            let tracked producer_receipt;
        }
        {
            proof_with! { Tracked(&mut tag), Tracked(&mut seen), Tracked(bound), Tracked(&next), Ghost(start.0) => (Tracked(published), Tracked(producer_receipt)) }
            slot.state.publish_link::<Chunk<u64>>();
        }
        proof! {
            assert(seen@.contains(before_link));
            released = producer_receipt.tracked_unwrap();
        }
    }
    proof_decl! {
        let tracked mut producer_view = seen;
        let tracked new_owner;
        let ghost cleared;
        let ghost reset;
    }
    proof_decl! { let tracked mut cursor; }
    let head_ticket = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    let followed = {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            let ghost before_link_read = seen@;
            let tracked observed;
            let ghost link_read;
        }
        let word = {
            proof_with! { Tracked(&tag), Tracked(&mut seen), Tracked(Some(&published)) => (Tracked(observed), Ghost(link_read)) }
            slot.state.observe_link::<Chunk<u64>>()
        };
        proof_decl! {
            assert(load_acquire(tag, before_link_read, seen@, word, link_read.timestamp, link_read.message_view));
            assert(link_read.timestamp == published.receipt().timestamp);
            assert(word == LINK);
            let tracked acquired = observed.tracked_unwrap();
            let tracked reset_right;
        }
        let successor = {
            proof_with! { Tracked(&next), Tracked(&mut seen), Tracked(staged), Tracked(acquired), Ghost(Some(successor_entry.activation())) => (Tracked(new_owner), Tracked(reset_right)) }
            chunk.successor().follow()
        };
        {
            proof_with! { Tracked(&mut tag), Tracked(&mut seen) => Ghost(cleared) }
            slot.state.store(EMPTY, Ordering::Relaxed);
        }
        {
            proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(reset_right) => Ghost(reset) }
            chunk.successor().clear();
        }
        successor
    };
    unsafe {
        proof_with! { Tracked(&mut head_point) }
        consumer.write_chunk(followed);
    }
    proof_decl! { let tracked boundary; let ghost boundary_write; }
    {
        proof_with! { Tracked(&mut head_right), Tracked(&mut seen), Tracked(&mut cursor), Tracked(&successor_entry) => (Tracked(boundary), Ghost(boundary_write)) }
        head_word.publish_boundary(head_ticket);
    }
    proof_decl! { let ghost floor = boundary.floor(); let ghost marker_event; }
    let successor = verus_exec_expr! {
        unsafe { borrow_raw(followed, Tracked(&new_owner), Tracked(&seen)) }
    };
    let entry = successor.entry_marker();
    {
        proof_with! { Tracked(&mut successor_entry), Tracked(&mut seen), Tracked(boundary) => Ghost(marker_event) }
        entry.publish();
    }
    proof_decl! {
        assert(*head_point.value() == new_pointer);
        assert(followed == new_pointer);
        assert(boundary_write.order == Ordering::Release);
        assert(floor.position == 2);
        assert(floor.seen.contains(prior_slot_seen));
        assert(successor_entry.entry().unwrap().floor == floor);
        assert(marker_event.write.unwrap().message_view.contains(floor.seen));
        assert(marker_event.write.unwrap().order == Ordering::Release);
        let ghost marker_after = seen@;
        assert(sees_latest(successor_entry.word(), marker_after, successor_entry.latest()));
        assert(tag.hist().get_value(cleared.timestamp) == Some(EMPTY));
        assert(last_tag.hist().get_value(last_clear.timestamp) == Some(EMPTY));
        assert(next.hist().get_value(reset.timestamp) == Some(ptr::null_mut::<Chunk<u64>>()));
    }
    let retired =
        verus_exec_expr! { unsafe { recover_raw(old_pointer, Tracked(owner), Tracked(seen)) } };
    proof_decl! {
        let tracked mut consumer_view = seen;
        let ghost inserted;
    }
    {
        proof_with! { Tracked(&ring), Tracked(&mut ring_tail), Tracked(&mut consumer_view) => Ghost(inserted) }
        recycler.push(1, 0, retired);
    }
    proof! {
        assert(ring_tail@.position == 1);
        assert(inserted.unwrap().1.lease.value() == original.chunk_value());
        assert(tail_point == original_cursor);
        assert(tail_point.hist().is_singleton(tail_stamp, (old_pointer, tail_initial_view@)));
    }
    proof_decl! {
        let ghost prior_epoch = next_tickets.epoch_word();
        let ghost prior_cursor = tail_point;
        let ghost before_commit = producer_view@;
        let ghost cursor_write;
        let ghost epoch_write;
        let ghost after_cursor;
        tail_point.get_timestamp_monotonic(producer_view@, tail_initial_view@);
        assert(sees_latest(tail_point, producer_view@, tail_stamp));
        next_tickets.tail_word().get_timestamp_monotonic(producer_view@, credit_seen@);
        next_tickets.epoch_word().get_timestamp_monotonic(producer_view@, credit_seen@);
    }
    let epoch = unsafe {
        proof_with! { Tracked(&mut tail_point), Tracked(&mut producer_view), Tracked(&mut next_tickets), Tracked(&cache),
        Tracked(released), Ghost(tail_stamp) => (Ghost(cursor_write), Ghost(epoch_write), Ghost(after_cursor)) }
        producer.advance_linked_chunk(new_pointer, 2, &config)
    };
    proof! {
        assert(tail_point.loc() == producer.tail_chunk_loc());
        assert(sees_latest(tail_point, producer_view@, cursor_write.timestamp));
        assert(tail_point.hist().get_value(cursor_write.timestamp) == Some(followed));
        assert(store_relaxed(prior_cursor, tail_point, before_commit, after_cursor,
            followed, cursor_write.timestamp, cursor_write.message_view));
        assert(store_relaxed(prior_epoch, next_tickets.epoch_word(), after_cursor, producer_view@,
            epoch, epoch_write.timestamp, epoch_write.message_view));
        assert(epoch == 4);
        assert(next_tickets.valid() && next_tickets.visible(producer_view@));
        assert(next_tickets.active() == successor_entry.activation());
        assert(cache.current_for(next_tickets));
        assert(cache.floor().is_none() && cache.renewed().is_none());
    }
    proof_decl! {
        let ghost before_join = producer_view@;
        producer_view = producer_view.join(consumer_view);
        assert(producer_view@.contains(consumer_view@));
        assert(producer_view@.contains(marker_after));
        tail_point.get_timestamp_monotonic(producer_view@, before_join);
        successor_entry.word().get_timestamp_monotonic(producer_view@, marker_after);
        let ghost tail_sample;
        let ghost entry_sample;
    }
    {
        let waiting_for_entry = unsafe {
            proof_with! { Tracked(&mut waiting) }
            producer.waiting()
        };
        unsafe {
            proof_with! { Ghost(followed), Ghost(cursor_write.timestamp), Tracked(&new_owner), Tracked(&tail_point),
            Tracked(&mut producer_view), Tracked(&successor_entry), Tracked(&mut cache), Tracked(&next_tickets)
            => (Ghost(tail_sample), Ghost(entry_sample), _) }
            producer.observe_tail_entry(waiting_for_entry);
        }
        proof! {
            assert(tail_sample.order == Ordering::Relaxed);
            assert(tail_sample.timestamp == cursor_write.timestamp);
            assert(entry_sample.order == Ordering::Acquire);
            assert(!*waiting_for_entry);
            assert(entry_sample.timestamp == marker_event.write.unwrap().timestamp);
            assert(cache.floor() == Some(floor));
            assert(producer_view@.contains(floor.seen));
        }
    }
    let _successor_box = verus_exec_expr! {
        unsafe { recover_raw(followed, Tracked(new_owner), Tracked(consumer_view)) }
    };
}
