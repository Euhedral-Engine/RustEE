// verus: proven
//! Advances the producer only after the ordered fixture has retired the predecessor.

use crate::queues::chunk::Chunk;
use crate::queues::chunk::successor::verus::ReleasedSuccessor;
use crate::queues::core::ProducerState;
use crate::queues::core_config::Config;
use crate::queues::sp_access::verus::{EntryCache, ProducerTickets};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_relaxed,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(
    with Tracked(points): Tracked<&mut AtomicPointsTo<*mut Chunk<u64>>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(cache): Tracked<&EntryCache>,
        Tracked(linked): Tracked<ReleasedSuccessor<Chunk<u64>>>, Ghost(previous): Ghost<nat>
        -> written: Ghost<StoreData>
    requires
        old(points).loc() == producer.tail_chunk_loc(),
        linked.source() == (*old(points), previous, *old(tickets), config.ring_layout().slots()),
        sees_latest(*old(points), old(view)@, previous),
        linked.successor().cell.lease.pointer() == next, linked.valid(),
        old(view)@.contains(linked.receipt().message_view),
        producer.epoch_word().loc() == old(tickets).epoch_word().loc(),
        old(tickets).valid(), old(tickets).visible(old(view)@),
        !old(tickets).positions().bounded,
        config.credit_window() == old(tickets).positions().window == 2,
        old(tickets).positions().epoch == old(tickets).positions().tail == 2,
        old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == 2,
        old(tickets).positions().pending.is_some(),
        linked.successor().activation == old(tickets).positions().pending,
        cache.owner() == old(tickets).positions().head,
        cache.marker() == old(tickets).positions().pending,
        cache.floor().is_none(), cache.renewed().is_none(),
        cache.start() == old(tickets).positions().tail,
    ensures
        final(points).loc() == producer.tail_chunk_loc(),
        sees_latest(*final(points), final(view)@, written@.timestamp),
        final(points).hist().get_value(written@.timestamp) == Some(next),
        final(view)@.contains(old(view)@),
        final(tickets).valid(), final(tickets).visible(final(view)@),
        final(tickets).active() == old(tickets).positions().pending.unwrap(),
        cache.current_for(*final(tickets)),
        cache.floor().is_none(), cache.renewed().is_none(),
    opens_invariants none
    no_unwind
)]
pub(super) fn install_successor(
    producer: &ProducerState<Chunk<u64>>,
    next: *mut Chunk<u64>,
    config: &Config,
) {
    proof_decl! {
        let ghost prior_epoch = tickets.epoch_word();
        let ghost prior_cursor = *points;
        let ghost before_commit = view@;
        let ghost cursor_write;
        let ghost epoch_write;
        let ghost after_cursor;
    }
    let epoch = unsafe {
        proof_with! { Tracked(points), Tracked(view), Tracked(tickets), Tracked(cache),
        Tracked(linked), Ghost(previous) => (Ghost(cursor_write), Ghost(epoch_write), Ghost(after_cursor)) }
        producer.advance_linked_chunk(next, 2, config)
    };
    proof! {
        assert(store_relaxed(prior_cursor, *points, before_commit, after_cursor,
            next, cursor_write.timestamp, cursor_write.message_view));
        assert(store_relaxed(prior_epoch, tickets.epoch_word(), after_cursor, view@,
            epoch, epoch_write.timestamp, epoch_write.message_view));
        assert(epoch == 4);
        ThreadView::contains_trans(view@, after_cursor, before_commit);
    }
    proof_with! { |= Ghost(cursor_write) }
    ()
}
