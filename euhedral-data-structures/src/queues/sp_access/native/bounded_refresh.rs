// verus: proven
//! Refreshes bounded producer credit from the actual consumer head publication.

use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    EntryCache, HeadFloor, HeadRight, ProducerPositions, cache_fields, head_fields, ticket_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, assemble, live_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalReader, pack_physical, physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::{after_head_acquire, covers_head_message};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::Window;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, represents};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, head_fields, ticket_fields, cache_fields};
}

#[verus_verify]
impl QueueWord {
    /// Acquires the head that authorizes a renewal, keeping the message in the
    /// shared interval until the producer commits the new epoch. A matching
    /// reader whose publication view is covered identifies the latest head.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the bounded interval and its history are erased from the native read"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(reader_hint): Tracked<Option<&PhysicalReader>>
            -> observed: Ghost<(HeadRight, HeadFloor, LoadData)>
        requires
            shared.is_bounded(),
            self.loc() == shared.constant().window.head,
            old(writer).id() == shared.constant().writer,
            !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2,
            old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
            old(view)@.contains(old(writer)@.seen),
            reader_hint matches Some(reader) ==> reader.id() == shared.constant().reader
                && old(view)@.contains(reader@.seen),
        ensures
            final(writer).id() == old(writer).id(),
            old(writer)@.tickets.owns_tail(),
            final(writer)@ == (WriterProgress {
                pending_refresh: if observed@.1.position > old(writer)@.floor.position {
                    Some(observed@.1)
                } else { None },
                ..old(writer)@
            }),
            observed@.0.valid(), observed@.0.word().loc() == self.loc(),
            old(writer)@.floor.position <= observed@.1.position <= observed@.0.positions()[observed@.0.tip()],
            observed@.0.positions()[observed@.0.tip()] <= old(writer)@.tickets.positions().tail,
            observed@.2.order == Ordering::Acquire, observed@.1.stamp == observed@.2.timestamp,
            covers_head_message(observed@.0, observed@.1),
            represents(value, observed@.1.position),
            observed@.1.seen == final(view)@,
            load_acquire(observed@.0.word(), old(view)@, final(view)@, value,
                observed@.2.timestamp, observed@.2.message_view),
            reader_hint matches Some(reader) ==> observed@.2.timestamp == observed@.0.tip()
                && observed@.1.position == 2 * reader@.published,
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn acquire_bounded_credit_head<R: Objective, E: Objective, V>(
        &self,
    ) -> i64 {
        proof_decl! { let ghost observed; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    live.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, (parked, journal))) = live;
                let tracked (words, (cells, (Ghost(publication), ((reader_authority, Ghost(loan)), vacant)))) = parts;
                let tracked window = Window::unpack(words, key.window);
                let tracked head = &window.head;
                let ghost prior = writer@;
                let ghost before = view@;
                proof {
                    assert(window.released == 0);
                    assert(window.head_ticket() <= window.tail_ticket());
                    head.point.get_timestamp_monotonic(before, prior.floor.seen);
                    if reader_hint.is_some() {
                        let tracked reader = reader_hint.tracked_unwrap();
                        reader_authority.agree(reader);
                        head.point.get_timestamp_monotonic(before, reader@.seen);
                        assert(head.point.get_timestamp(before) matches Some(stamp) && head.tip() <= stamp);
                        assert(head.positions().contains_key(head.tip()));
                        assert(head.positions()[head.tip()] % 2 == 0);
                        assert(head.positions()[head.tip()] == 2 * reader@.published);
                    }
                }
                let (actual, Ghost(read)) = read_credit_head!(self, view, &head.point);
                value = actual;
                proof {
                    assert(head.positions().contains_key(read.timestamp));
                    assert(prior.floor.stamp <= read.timestamp <= head.tip());
                    let ghost sampled_head = *head;
                    let ghost floor = HeadFloor {
                        head: self.loc(), stamp: read.timestamp, position: head.positions()[read.timestamp], seen: view@,
                    };
                    after_head_acquire(*head, floor, before, actual, read);
                    let tracked next = pack_physical(key, window, cells, publication, reader_authority, vacant, loan);
                    if floor.position > prior.floor.position {
                        authority.update(writer, WriterProgress {
                            pending_refresh: Some(floor), ..prior
                        });
                    }
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(
                        key, assemble(key, next, authority, parked, journal),
                    );
                    observed = (sampled_head, floor, read);
                }
            });
        }};
        proof_with! { |= Ghost(observed) }
        value
    }

    /// Commits the epoch justified by the pending Acquire.
    ///
    /// # Safety
    ///
    /// This must be the bounded queue's epoch word. The producer owns this
    /// epoch and may only install the credit granted by its pending head read.
    #[inline(always)]
    #[verus_verify(rlimit(20))]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the writer and refresh receipt are erased from the native store"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreData>
        requires
            shared.is_bounded(),
            self.loc() == shared.constant().window.epoch,
            old(writer).id() == shared.constant().writer,
            old(writer)@.pending_refresh.is_some(),
            old(view)@.contains(old(writer)@.seen),
            old(view)@.contains(old(writer)@.pending_refresh.unwrap().seen),
            old(cache).current_for(old(writer)@.tickets),
            old(cache).origin() == old(writer)@.floor,
            represents(value, old(writer)@.pending_refresh.unwrap().position
                + 2 * shared.constant().window.capacity),
        ensures
            final(writer).id() == old(writer).id(),
            old(writer)@.tickets.owns_tail(),
            final(writer)@.end == old(writer)@.end, !final(writer)@.reserved,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.pending_refresh.is_none(),
            final(writer)@.floor == old(writer)@.pending_refresh.unwrap(),
            final(writer)@.seen == final(view)@,
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.tickets.epoch_word().loc() == self.loc(),
            final(writer)@.tickets.valid(), final(writer)@.tickets.owns_tail(), final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(writer)@.tickets.positions() == (ProducerPositions {
                epoch: final(writer)@.floor.position + 2 * shared.constant().window.capacity,
                epoch_stamp: receipt@.timestamp,
                ..old(writer)@.tickets.positions()
            }),
            final(cache).current_for(final(writer)@.tickets),
            final(cache).origin() == final(writer)@.floor,
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).floor() == old(cache).floor(),
            final(view)@.contains(old(view)@),
            old(writer)@.tickets.positions().epoch_stamp < receipt@.timestamp,
            receipt@.order == Ordering::Relaxed,
            store_relaxed(old(writer)@.tickets.epoch_word(), final(writer)@.tickets.epoch_word(),
                old(view)@, final(view)@, value, receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn install_bounded_credit<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost installed; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    live.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, (parked, journal))) = live;
                let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))) = parts;
                let tracked mut window = Window::unpack(words, key.window);
                let ghost prior = writer@;
                let ghost start = view@;
                let ghost floor = prior.pending_refresh.unwrap();
                let ghost before = window.tickets;
                proof {
                    before.tail_word().get_timestamp_monotonic(start, prior.seen);
                    before.epoch_word().get_timestamp_monotonic(start, prior.seen);
                    assert(before.visible(start));
                    assert(self.loc() == window.tickets.epoch.loc());
                    assert(window.head.positions().contains_key(floor.stamp));
                    assert(window.head.word().hist().contains_timestamp(floor.stamp));
                    assert(floor.stamp <= window.head.tip());
                    assert(floor.position <= window.head.positions()[window.head.tip()]);
                }
                let Ghost(write) = write_credit_epoch!(self, value, view, &mut window.tickets.epoch);
                proof {
                    published_latest(before.epoch_word(), window.tickets.epoch, start, view@,
                        value, before.positions().epoch_stamp, write);
                    before.tail_word().get_timestamp_monotonic(view@, start);
                    window.tickets.positions = ProducerPositions {
                        epoch: floor.position + 2 * key.window.capacity,
                        epoch_stamp: write.timestamp, ..before.positions()
                    };
                    assert(window.tickets.valid());
                    assert(window.tickets.visible(view@));
                    assert(window.valid(key.window));
                    let tracked parts = pack_physical(key, window, cells, publication, reader, vacant, loan);
                    authority.update(writer, WriterProgress {
                        tickets: window.tickets, seen: view@, floor, pending_refresh: None, ..prior
                    });
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(
                        key, assemble(key, parts, authority, parked, journal),
                    );
                    cache.renewed = Some(floor);
                    installed = write;
                }
            });
        }};
        proof_with! { |= Ghost(installed) }
        ()
    }
}
