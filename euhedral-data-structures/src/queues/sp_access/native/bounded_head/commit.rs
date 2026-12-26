// verus: proven
//! Advertises a consumed bounded slot through the original head Release.

use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadRight, head_fields};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{assemble, live_parts_valid, writer_matches};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::parked::parked_reader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalReader, agrees_with_window, cell_valid, current, pack_physical,
    physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::retain_acquired_head;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::Window;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, head_fields};
}

#[verus_verify]
impl QueueWord {
    /// Advances the advertised head after emptying the selected slot.
    ///
    /// # Safety
    ///
    /// The caller must own the bounded queue's sole consumer cursor and have emptied exactly
    /// the front slot selected from the current head. The new word must advance one item.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the consumer advances erased reader and slot custody while storing the head"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>
            -> commit: Ghost<(HeadRight, HeadRight, StoreData)>
        requires
            shared.is_bounded(),
            self.loc() == shared.constant().window.head,
            old(reader).id() == shared.constant().reader,
            !old(reader)@.parked, !old(reader)@.claimed(),
            old(reader)@.ticket == old(reader)@.published + 1,
            old(view)@.contains(old(reader)@.seen),
            represents(value, 2 * old(reader)@.ticket),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress {
                published: old(reader)@.ticket, seen: final(view)@, ..old(reader)@
            }),
            final(view)@.contains(old(view)@),
            commit@.0.valid(), commit@.1.valid(),
            commit@.0.word().loc() == self.loc(), commit@.1.word().loc() == self.loc(),
            sees_latest(commit@.0.word(), old(view)@, commit@.0.tip()),
            sees_latest(commit@.1.word(), final(view)@, commit@.1.tip()),
            commit@.1.positions() == commit@.0.positions().insert(
                commit@.2.timestamp, 2 * old(reader)@.ticket),
            commit@.1.positions()[commit@.1.tip()] == 2 * final(reader)@.published,
            commit@.0.positions()[commit@.0.tip()] == 2 * old(reader)@.published,
            commit@.2.order == Ordering::Release,
            commit@.0.tip() < commit@.2.timestamp == commit@.1.tip(),
            commit@.2.message_view.contains(old(reader)@.seen),
            store_release(commit@.0.word(), commit@.1.word(), old(view)@, final(view)@,
                value, commit@.2.timestamp, commit@.2.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn sc_commit_bounded_head<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost published; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    live.0.1.1.1.0.0.agree(reader);
                    assert(parked_reader(live.1.1.0).is_none());
                }
                let tracked (parts, (writer, (parked, journal))) = live;
                let tracked (words, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
                let tracked mut window = Window::unpack(words, key.window);
                let ghost prior = window;
                let ghost old_reader = reader@;
                let ghost before = view@;
                let ghost position = 2 * reader@.ticket;
                proof {
                    assert(position % 2 == 0);
                    assert(prior.cleared == 1);
                    assert(prior.head.positions()[prior.head.tip()] == 2 * reader@.published);
                    prior.head.word().get_timestamp_monotonic(before, reader@.seen);
                    assert(sees_latest(prior.head.word(), before, prior.head.tip()));
                    assert(self.0.loc() == window.head.point.loc());
                }
                let Ghost(write) = self.release_head_word(value, Tracked(view), Tracked(&mut window.head.point));
                proof {
                    window.head.record_head_release(prior.head, value, position, before, view@, write);
                    let ghost after_head = window.head;
                    assert forall |i: int| #[trigger] prior.retired.contains_key(i)
                        && 2 * prior.retired[i]@.ticket < position
                        implies write.message_view.contains(prior.retired[i]@.seen) by {
                        assert(0 <= i < key.window.cells.len());
                        let index = i as usize;
                        assert(cells[index].1@.1 == prior.retired[i]@.seen);
                        assert(cell_valid(key, index, cells[index], current(publication, index), old_reader.seen));
                    };
                    window.commit_head(key.window, prior.head, write, value, 1);
                    authority.update(reader, ReaderProgress {
                        published: old_reader.ticket, seen: view@, ..old_reader
                    });
                    assert forall |i: usize| i < key.window.cells.len() implies {
                        let cell = #[trigger] cells[i];
                        cell_valid(key, i, cell, current(publication, i), reader@.seen)
                    } by {
                        assert(cell_valid(key, i, cells[i], current(publication, i), old_reader.seen));
                    };
                    assert forall |i: usize| #[trigger] publication.contains_key(i) implies
                        agrees_with_window(key, window, cells, publication, i) by {
                        assert(agrees_with_window(key, prior, cells, publication, i));
                    };
                    retain_acquired_head(prior.head, window.head, writer@.floor, value, position, write);
                    if let Some(pending) = writer@.pending_refresh {
                        retain_acquired_head(prior.head, window.head, pending, value, position, write);
                    }
                    assert(writer_matches(window, key.window.capacity, writer@));
                    let tracked parts = pack_physical(key, window, cells, publication, authority, vacant, loan);
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(
                        key, assemble(key, parts, writer, parked, journal),
                    );
                    published = (prior.head, after_head, write);
                }
            });
        }};
        proof_with! { |= Ghost(published) }
        ()
    }
}
