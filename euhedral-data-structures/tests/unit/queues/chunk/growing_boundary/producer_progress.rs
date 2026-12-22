// verus: proven
//! The producer installs its cursor and receives the successor entry after LINK.

use super::{
    AtomicPointsTo, Chunk, ChunkLease, EntryPublication, EntryRight, HeadChunkPointsTo, HeadFloor,
    Ordering, ThreadView, ViewSeen, sees_latest, store_relaxed,
};
use crate::queues::chunk::raw_owner::recover_raw;
use crate::queues::chunk::successor::verus::ReleasedSuccessor;
use crate::queues::core::ProducerState;
use crate::queues::core_config::Config;
use crate::queues::sp_access::verus::{EntryCache, ProducerTickets};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(
    with Tracked(initial_pointer): Tracked<AtomicPointsTo<*mut Chunk<u64>>>,
        Tracked(initial_view): Tracked<ViewSeen>, Tracked(pending): Tracked<ProducerTickets>,
        Tracked(initial_cache): Tracked<EntryCache>, Tracked(released): Tracked<ReleasedSuccessor<Chunk<u64>>>,
        Ghost(tail_stamp): Ghost<nat>, Tracked(new_owner): Tracked<ChunkLease<u64>>,
        Tracked(successor_entry): Tracked<EntryRight>, Tracked(consumer_view): Tracked<ViewSeen>,
        Ghost(marker_after): Ghost<ThreadView>, Ghost(marker_event): Ghost<EntryPublication>,
        Ghost(floor): Ghost<HeadFloor>, Tracked(initial_waiting): Tracked<HeadChunkPointsTo<bool>>
    requires
        initial_pointer.loc() == producer.tail_chunk_loc(), initial_pointer == released.source().0,
        tail_stamp == released.source().1, pending == released.source().2,
        config.ring_layout().slots() == released.source().3,
        sees_latest(initial_pointer, initial_view@, tail_stamp),
        released.valid(), released.successor().cell.lease.pointer() == followed,
        initial_view@.contains(released.receipt().message_view),
        producer.epoch_word().loc() == pending.epoch_word().loc(),
        pending.valid(), pending.visible(initial_view@), !pending.positions().bounded,
        config.credit_window() == 2, config.credit_window() == pending.positions().window,
        pending.positions().epoch == pending.positions().tail == 2,
        pending.tail_word().hist().value(pending.positions().tail_stamp) == 2,
        pending.positions().pending == Some(successor_entry.activation()),
        released.successor().activation == pending.positions().pending,
        initial_cache.matches(successor_entry, true), initial_cache.renewed().is_none(),
        initial_cache.owner() == pending.positions().head, initial_cache.start() == pending.positions().tail,
        initial_waiting.id() == producer.waiting_id(), *initial_waiting.value(),
        new_owner.binds(followed), consumer_view@.contains(new_owner.initialized_at()),
        new_owner.chunk_value().entry_location() == successor_entry.activation().0,
        successor_entry.valid(), successor_entry.entry().is_some(),
        successor_entry.entry().unwrap().floor == floor,
        consumer_view@.contains(successor_entry.reset_seen()),
        consumer_view@.contains(marker_after), sees_latest(successor_entry.word(), marker_after, successor_entry.latest()),
        marker_event.write.is_some(), marker_event.write.unwrap().timestamp == successor_entry.latest(),
    opens_invariants any
)]
pub(super) fn finish_producer_progress(
    producer: &ProducerState<Chunk<u64>>,
    config: &Config,
    followed: *mut Chunk<u64>,
) {
    proof_decl! {
        let tracked mut tail_point = initial_pointer;
        let tracked mut producer_view = initial_view;
        let tracked mut next_tickets = pending;
        let tracked mut cache = initial_cache;
        let tracked mut waiting = initial_waiting;
    }
    proof_decl! {
        let ghost prior_epoch = next_tickets.epoch_word();
        let ghost prior_cursor = tail_point;
        let ghost before_commit = producer_view@;
        let ghost cursor_write;
        let ghost epoch_write;
        let ghost after_cursor;
    }
    let epoch = unsafe {
        proof_with! { Tracked(&mut tail_point), Tracked(&mut producer_view), Tracked(&mut next_tickets), Tracked(&cache),
        Tracked(released), Ghost(tail_stamp) => (Ghost(cursor_write), Ghost(epoch_write), Ghost(after_cursor)) }
        producer.advance_linked_chunk(followed, 2, config)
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
