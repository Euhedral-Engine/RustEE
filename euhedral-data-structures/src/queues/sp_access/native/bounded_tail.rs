// verus: proven
//! The actual tail Release after publication in the bounded interval.

#[cfg(verus_keep_ghost)]
use super::super::verus::{ProducerPositions, ProducerTickets, ticket_fields};
use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, assemble, live_parts_valid, writer_matches_key,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, pack_physical, physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::Window;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_relaxed, store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_fields};
}

#[verus_verify]
impl QueueWord {
    /// Reads the live producer's tail or epoch through the same Relaxed load used by ordinary offers.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the slot representation is carried by the erased bounded invariant"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<LoadData>
        requires
            shared.is_bounded(),
            self.loc() == if TAIL { shared.constant().window.tail } else { shared.constant().window.epoch },
            writer.id() == shared.constant().writer, old(view)@.contains(writer@.seen),
        ensures
            ({
                let tickets = writer@.tickets;
                let point = if TAIL { tickets.tail_word() } else { tickets.epoch_word() };
                let stamp = if TAIL { tickets.positions().tail_stamp } else { tickets.positions().epoch_stamp };
                let logical = if TAIL { tickets.positions().tail } else { tickets.positions().epoch };
                &&& point.loc() == self.loc()
                &&& observed@.order == Ordering::Relaxed &&& observed@.timestamp == stamp
                &&& represents(value, logical)
                &&& load_relaxed(point, old(view)@, final(view)@, value, stamp, observed@.message_view)
            }),
            final(view)@.contains(old(view)@),
            writer@.tickets.valid(), writer@.tickets.visible(final(view)@),
            writer_matches_key(writer@, shared.constant().window),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sp_load_bounded<R: Objective, E: Objective, V, const TAIL: bool>(
        &self,
    ) -> i64 {
        proof_decl! { let ghost received; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked state = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost prior = view@;
                proof {
                    live_parts_valid(key, *state);
                    physical_parts_valid(key, state.0);
                    state.1.0.agree(writer);
                }
                let ghost tickets = writer@.tickets;
                let tracked words = &state.0.0.0.1;
                let ghost stamp = if TAIL { tickets.positions().tail_stamp } else { tickets.positions().epoch_stamp };
                let tracked point = if TAIL { &words.0.0 } else { &words.0.1 };
                proof {
                    Window::packed_tickets(state.0.0);
                    ProducerTickets::packed_words(*words);
                    assert(tickets == ProducerTickets::from_parts(*words));
                    assert(*point == if TAIL { tickets.tail_word() } else { tickets.epoch_word() });
                    tickets.tail_word().get_timestamp_monotonic(prior, writer@.seen);
                    tickets.epoch_word().get_timestamp_monotonic(prior, writer@.seen);
                    assert(sees_latest(*point, prior, stamp));
                }
                let (sample, _read) = read_credit_word!(self, view, point);
                value = sample;
                proof {
                    assert(point.hist().contains_timestamp(_read@.timestamp));
                    assert(_read@.timestamp == stamp);
                    tickets.tail_word().get_timestamp_monotonic(view@, prior);
                    tickets.epoch_word().get_timestamp_monotonic(view@, prior);
                    received = _read@;
                }
            });
        }};
        proof_with! { |= Ghost(received) }
        value
    }

    /// Publishes the bounded queue's tail.
    ///
    /// # Safety
    ///
    /// `self` must be the tail word of the bounded queue whose producer role
    /// the caller owns. `value` must advance it by one ticket after the
    /// corresponding slot has been published under current credit.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "bounded proof clients supply the erased slot history and receive the real tail receipt"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Ghost<StoreData>
        requires
            shared.is_bounded(),
            self.loc() == shared.constant().window.tail,
            old(writer).id() == shared.constant().writer, !old(writer)@.reserved,
            old(view)@.contains(old(writer)@.seen),
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2 + 1,
            old(writer)@.tickets.positions().tail + 2 <= old(writer)@.tickets.positions().epoch,
            represents(value, old(writer)@.tickets.positions().tail + 2),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@.end == old(writer)@.end, !final(writer)@.reserved,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.floor == old(writer)@.floor,
            final(writer)@.pending_refresh.is_none(),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.seen == final(view)@,
            final(view)@.contains(old(view)@),
            final(writer)@.tickets.tail_word().loc() == self.loc(),
            old(writer)@.tickets.tail_word().loc() == self.loc(),
            final(writer)@.tickets.valid(),
            final(writer)@.tickets.owns_tail(),
            final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.positions() == (ProducerPositions {
                tail: old(writer)@.tickets.positions().tail + 2,
                tail_stamp: receipt@.timestamp,
                ..old(writer)@.tickets.positions()
            }),
            final(writer)@.tickets.epoch_word() == old(writer)@.tickets.epoch_word(),
            old(writer)@.tickets.positions().tail_stamp < receipt@.timestamp,
            receipt@.order == Ordering::Release,
            store_release(old(writer)@.tickets.tail_word(), final(writer)@.tickets.tail_word(),
                old(view)@, final(view)@, value, receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn sp_publish_bounded_tail<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost published; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked state = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, state);
                    physical_parts_valid(key, state.0);
                    state.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, (parked, journal))) = state;
                let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))) = parts;
                let tracked mut window = Window::unpack(words, key.window);
                let ghost prior = window;
                let ghost progress = writer@;
                let ghost seen = view@;
                proof {
                    window.tickets.tail_word().get_timestamp_monotonic(seen, progress.seen);
                    window.tickets.epoch.get_timestamp_monotonic(seen, progress.seen);
                    assert(prior.tickets.visible(seen));
                    assert(window.tickets.owns_tail());
                    assert(self.0.loc() == window.tickets.tail.unwrap().loc());
                    assert(window.released == 1);
                }
                let Ghost(write) = (self.0).store(value, Ordering::Release, Tracked(view), Tracked(window.tickets.tail.tracked_borrow_mut()));
                proof {
                    window.tickets.record_tail(prior.tickets, seen, view@, value, 1, write);
                    window.commit_tail(key.window, prior.tickets, write, value, 1);
                    let tracked parts = pack_physical(key, window, cells, publication, reader, vacant, loan);
                    authority.update(writer, WriterProgress {
                        tickets: window.tickets, seen: view@, ..progress
                    });
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(
                        key, assemble(key, parts, authority, parked, journal),
                    );
                    published = write;
                }
            });
        }};
        proof_with! { |= Ghost(published) }
        ()
    }
}
