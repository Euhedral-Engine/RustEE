// verus: proven
//! The actual tail Release after publication in the bounded interval.

#[cfg(verus_keep_ghost)]
use super::super::verus::{ProducerPositions, ticket_fields};
use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, assemble, live_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, pack_physical, physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::Window;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_fields};
}

#[verus_verify]
impl QueueWord {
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
            self.loc() == shared.constant().window.tail,
            old(writer).id() == shared.constant().writer, !old(writer)@.reserved,
            old(view)@.contains(old(writer)@.seen),
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2 + 1,
            old(writer)@.tickets.positions().tail + 2 <= old(writer)@.tickets.positions().epoch,
            represents(value, old(writer)@.tickets.positions().tail + 2),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@.end == old(writer)@.end, !final(writer)@.reserved,
            final(writer)@.floor == old(writer)@.floor,
            final(writer)@.seen == final(view)@,
            final(view)@.contains(old(view)@),
            final(writer)@.tickets.tail_word().loc() == self.loc(),
            old(writer)@.tickets.tail_word().loc() == self.loc(),
            final(writer)@.tickets.valid(),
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
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, state);
                    physical_parts_valid(key, state.0);
                    state.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, parked)) = state;
                let tracked (words, (cells, (Ghost(publication), (reader, vacant)))) = parts;
                let tracked mut window = Window::unpack(words, key.window);
                let ghost prior = window;
                let ghost progress = writer@;
                let ghost seen = view@;
                proof {
                    window.tickets.tail.get_timestamp_monotonic(seen, progress.seen);
                    window.tickets.epoch.get_timestamp_monotonic(seen, progress.seen);
                    assert(prior.tickets.visible(seen));
                    assert(self.0.loc() == window.tickets.tail.loc());
                    assert(window.released == 1);
                }
                let Ghost(write) = (self.0).store(value, Ordering::Release, Tracked(view), Tracked(&mut window.tickets.tail));
                proof {
                    window.tickets.record_tail(prior.tickets, seen, view@, value, 1, write);
                    window.commit_tail(key.window, prior.tickets, write, value, 1);
                    let tracked parts = pack_physical(key, window, cells, publication, reader, vacant);
                    authority.update(writer, WriterProgress {
                        tickets: window.tickets, seen: view@, ..progress
                    });
                    state = assemble(key, parts, authority, parked);
                    published = write;
                }
            });
        }};
        proof_with! { |= Ghost(published) }
        ()
    }
}
