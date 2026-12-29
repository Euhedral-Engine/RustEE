// verus: proven
//! Native single-producer reads, commits, and credit renewal.

use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_add_mod_noop_right;
use vstd::prelude::*;

use super::QueueWord;
use crate::queues::queue_utils::sp_credit_epoch;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    CreditRenewal, EntryCache, HeadFloor, HeadRight, ProducerPositions, ProducerTickets,
    cache_fields, head_fields, ticket_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    credit_epoch, exact_wrapping_credit, published_latest, refreshed_credit_is_safe, represents,
    sees_latest,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {
broadcast use {group_view_history, head_fields, ticket_fields, cache_fields};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires
            self.loc() == tickets.tail_word().loc(),
            tickets.valid(),
            tickets.owns_tail(),
            tickets.visible(old(view)@),
        ensures
            read@.order == Ordering::Relaxed,
            read@.timestamp == tickets.positions().tail_stamp,
            value == tickets.tail_word().hist().value(read@.timestamp),
            load_relaxed(tickets.tail_word(), old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            tickets.visible(final(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "used by Verus single-producer credit proof clients"
    )]
    pub(in crate::queues) fn sp_load_tail(&self) -> i64 {
        proof_decl! { let ghost read; let ghost before = view@; }
        let value = {
            proof_with! {
                Tracked(tickets.tail.tracked_borrow()), Tracked(view), Ghost(tickets.positions.tail_stamp) => Ghost(read)
            }
            self.load_latest_relaxed()
        };
        proof! {
            tickets.epoch.get_timestamp_monotonic(view@, before);
        }
        proof_with! { |= Ghost(read) }
        value
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires
            self.loc() == tickets.epoch_word().loc(),
            tickets.valid(),
            tickets.visible(old(view)@),
        ensures
            read@.order == Ordering::Relaxed,
            read@.timestamp == tickets.positions().epoch_stamp,
            value == tickets.epoch_word().hist().value(read@.timestamp),
            load_relaxed(tickets.epoch_word(), old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            tickets.visible(final(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "used by Verus single-producer credit proof clients"
    )]
    pub(in crate::queues) fn sp_load_epoch(&self) -> i64 {
        proof_decl! { let ghost read; let ghost before = view@; }
        let value = {
            proof_with! {
                Tracked(&tickets.epoch), Tracked(view), Ghost(tickets.positions.epoch_stamp) => Ghost(read)
            }
            self.load_latest_relaxed()
        };
        proof! {
            tickets.tail_word().get_timestamp_monotonic(view@, before);
        }
        proof_with! { |= Ghost(read) }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(stamps): Ghost<(nat, nat)>, Ghost(count): Ghost<usize> -> write: Ghost<StoreData>
        requires
            self.loc() == old(tickets).tail_word().loc(),
            old(tickets).valid(),
            old(tickets).owns_tail(),
            old(tickets).visible(old(view)@),
            old(tickets).positions().pending.is_none(),
            stamps == (old(tickets).positions().tail_stamp, old(tickets).positions().epoch_stamp),
            0 < count,
            old(tickets).positions().tail + count as int * INCREMENT as int <= old(tickets).positions().epoch,
            represents(value, old(tickets).positions().tail + count as int * INCREMENT as int),
        ensures
            final(tickets).valid(),
            final(tickets).owns_tail(),
            final(tickets).visible(final(view)@),
            final(tickets).epoch_word() == old(tickets).epoch_word(),
            final(tickets).positions() == (ProducerPositions {
                tail: old(tickets).positions().tail + count as int * INCREMENT as int,
                tail_stamp: write@.timestamp,
                ..old(tickets).positions()
            }),
            write@.order == Ordering::Release,
            old(tickets).positions().tail_stamp < write@.timestamp,
            store_release(old(tickets).tail_word(), final(tickets).tail_word(), old(view)@, final(view)@,
                value, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "Verus returns the tail write receipt with unit and tests publish directly"
    )]
    pub(in crate::queues) fn sp_publish_tail(&self, value: i64) {
        proof_decl! { let ghost before = *tickets; let ghost seen = view@; }
        let _write = verus_exec_expr! {{
            let tracked mut tail = tickets.tail.tracked_take();
            let write = self.0.store(value, Ordering::Release, Tracked(view), Tracked(&mut tail));
            proof { tickets.tail = Some(tail); }
            write
        }};
        proof! {
            assert(INCREMENT == 2) by (compute);
            tickets.record_tail(before, seen, view@, value, count as nat, _write@);
        }
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_verify(rlimit(36))]
    #[verus_spec(result =>
        with Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&EntryCache> -> write: Ghost<StoreData>
        requires
            self.loc() == old(tickets).epoch_word().loc(),
            old(tickets).valid(),
            old(tickets).visible(old(view)@),
            !old(tickets).positions().bounded,
            window == old(tickets).positions().window,
            old(tickets).positions().epoch == old(tickets).positions().tail,
            old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == tail,
            old(tickets).positions().pending.is_some(),
            cache.owner() == old(tickets).positions().head,
            cache.marker() == old(tickets).positions().pending,
            cache.floor().is_none(),
            cache.renewed().is_none(),
            cache.start() == old(tickets).positions().tail,
        ensures
            final(tickets).valid(),
            final(tickets).owns_tail() == old(tickets).owns_tail(),
            final(tickets).visible(final(view)@),
            final(tickets).tail_word() == old(tickets).tail_word(),
            final(tickets).positions() == (ProducerPositions {
                epoch: old(tickets).positions().tail + window,
                current: old(tickets).positions().pending,
                pending: None,
                epoch_stamp: write@.timestamp,
                ..old(tickets).positions()
            }),
            cache.current_for(*final(tickets)),
            represents(result, cache.start() + window),
            write@.order == Ordering::Relaxed,
            old(tickets).positions().epoch_stamp < write@.timestamp,
            store_relaxed(old(tickets).epoch_word(), final(tickets).epoch_word(), old(view)@, final(view)@,
                result, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the window write receipt"
    )]
    pub(in crate::queues) fn grant_window(&self, tail: i64, window: i64) -> i64 {
        let granted = tail.wrapping_add(window);
        proof_decl! {
            let ghost positions = tickets.positions;
            assert(represents(tail, positions.tail));
            assert(cache.start == positions.tail);
            exact_wrapping_credit(tail, tail, window, positions.tail, positions.tail);
            let ghost write;
            let ghost before = tickets.epoch;
            let ghost seen = view@;
        }
        {
            proof_with! { Tracked(&mut tickets.epoch), Tracked(view) => Ghost(write) }
            self.store_relaxed(granted)
        };
        proof! {
            published_latest(before, tickets.epoch, seen, view@, granted, tickets.positions.epoch_stamp, write);
            tickets.tail_word().get_timestamp_monotonic(view@, seen);
            assert((positions.tail + window) % 2 == 0) by {
                lemma_add_mod_noop_right(positions.tail, window as int, 2);
            }
            tickets.positions = ProducerPositions {
                epoch: positions.tail + window,
                current: positions.pending,
                pending: None,
                epoch_stamp: write.timestamp,
                ..positions
            };
            assert(tickets.valid());
            assert(tickets.visible(view@));
            assert(cache.current_for(*tickets));
        }
        proof_with! { |= Ghost(write) }
        granted
    }

    #[inline(always)]
    #[verus_verify(rlimit(20))]
    #[verus_spec(result =>
        with Tracked(head): Tracked<&HeadRight>, Tracked(tickets): Tracked<&mut ProducerTickets>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(cache): Tracked<&mut EntryCache>
            -> renewal: Ghost<CreditRenewal>
        requires
            self.loc() == head.word().loc(),
            self.loc() == old(tickets).positions().head,
            epoch.loc() == old(tickets).epoch_word().loc(),
            old(tickets).valid(),
            old(tickets).visible(old(view)@),
            old(tickets).positions().epoch == old(tickets).positions().tail,
            old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == tail,
            window == old(tickets).positions().window,
            head.valid(),
            old(cache).current_for(*old(tickets)),
            old(cache).entered(*head),
            old(view)@.contains(old(cache).origin().seen),
            old(tickets).positions().tail == old(cache).origin().position + window,
            head.positions()[head.tip()] <= old(tickets).positions().tail,
        ensures
            final(view)@.contains(old(view)@),
            final(tickets).valid(),
            final(tickets).visible(final(view)@),
            final(tickets).tail_word() == old(tickets).tail_word(),
            final(tickets).epoch_word().loc() == epoch.loc(),
            final(cache).current_for(*final(tickets)),
            final(cache).entered(*head),
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).floor() == old(cache).floor(),
            renewal@.read.order == Ordering::Acquire,
            renewal@.floor.matches(*head),
            renewal@.floor.stamp == renewal@.read.timestamp,
            load_acquire(head.word(), old(view)@, renewal@.floor.seen, renewal@.sampled,
                renewal@.read.timestamp, renewal@.read.message_view),
            result == credit_epoch(renewal@.sampled, tail, window),
            if result.is_some() {
                &&& renewal@.epoch_write.is_some()
                &&& renewal@.epoch_write.unwrap().order == Ordering::Relaxed
                &&& old(tickets).positions().epoch_stamp < renewal@.epoch_write.unwrap().timestamp
                &&& final(tickets).positions() == (ProducerPositions {
                    epoch_stamp: renewal@.epoch_write.unwrap().timestamp,
                    epoch: renewal@.floor.position + window,
                    ..old(tickets).positions()
                })
                &&& final(cache).renewed() == Some(renewal@.floor)
                &&& final(view)@.contains(final(cache).origin().seen)
                &&& old(cache).origin().position < final(cache).origin().position <= head.positions()[head.tip()]
                &&& represents(result.unwrap(), final(cache).origin().position + window)
                &&& 0 < final(cache).origin().position + window - old(tickets).positions().tail <= window
                &&& store_relaxed(old(tickets).epoch_word(), final(tickets).epoch_word(), renewal@.floor.seen, final(view)@,
                    result.unwrap(), renewal@.epoch_write.unwrap().timestamp, renewal@.epoch_write.unwrap().message_view)
            } else {
                &&& renewal@.epoch_write.is_none()
                &&& final(view)@ == renewal@.floor.seen
                &&& *final(cache) == *old(cache)
                &&& *final(tickets) == *old(tickets)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        clippy::unnecessary_operation,
        reason = "the block captures the epoch write receipt and tests refresh directly"
    )]
    pub(in crate::queues) fn refresh(
        &self,
        epoch: &QueueWord,
        tail: i64,
        window: i64,
    ) -> Option<i64> {
        proof_decl! {
            let ghost _renewal;
            let ghost observation;
            let ghost origin = cache.origin();
            let ghost before = tickets.epoch;
            let ghost seen = view@;
            let ghost logical_tail = tickets.positions.tail;
        }
        let value = verus_exec_expr! {{
            proof { head.point.get_timestamp_monotonic(view@, origin.seen); }
            let (value, Ghost(read)) = read_credit_head!(self, view, &head.point);
            proof {
                let stamp = read.timestamp;
                assert(head.logical@.contains_key(stamp));
                assert(origin.position <= head.logical@[stamp] <= head.logical@[head.tip@]);
                refreshed_credit_is_safe(value, tail, window, head.logical@[stamp], logical_tail,
                    head.logical@[head.tip@]);
                tickets.epoch.get_timestamp_monotonic(view@, seen);
                tickets.tail_word().get_timestamp_monotonic(view@, seen);
                observation = read;
                _renewal = HeadFloor { head: self.loc(), stamp, position: head.logical@[stamp], seen: view@ };
            }
            value
        }};
        if let Some(granted) = sp_credit_epoch(value, tail, window) {
            proof_decl! { let ghost write; }
            {
                proof_with! { Tracked(&mut tickets.epoch), Tracked(view) => Ghost(write) }
                epoch.store_relaxed(granted)
            };
            proof! {
                published_latest(before, tickets.epoch, _renewal.seen, view@, granted, tickets.positions.epoch_stamp, write);
                tickets.tail_word().get_timestamp_monotonic(view@, _renewal.seen);
                tickets.positions = ProducerPositions {
                    epoch: _renewal.position + window,
                    epoch_stamp: write.timestamp,
                    ..tickets.positions
                };
                cache.renewed = Some(_renewal);
                assert(tickets.valid());
                assert(tickets.visible(view@));
                assert(cache.current_for(*tickets));
                assert(cache.entered(*head));
            }
            proof_decl! {
                let ghost renewal = CreditRenewal {
                    sampled: value, read: observation, floor: _renewal, epoch_write: Some(write),
                };
            }
            proof_with! { |= Ghost(renewal) }
            Some(granted)
        } else {
            proof_decl! {
                let ghost renewal = CreditRenewal {
                    sampled: value, read: observation, floor: _renewal, epoch_write: None,
                };
            }
            proof_with! { |= Ghost(renewal) }
            None
        }
    }
}
