// verus: proven
//! Single-producer offer, batch fill, credit renewal, and chunk growth.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod state;

use super::growth::Growing;
use super::{Core, SlotStorage, padded_get};
use crate::queues::chunk::Chunk;
use crate::queues::chunk::raw_owner::borrow_raw;
use crate::queues::chunk::spsc_ops_types::{GrowingHandoffExtra, SpBatchProgress, SpFillState};
use crate::queues::queue_utils;
use crate::queues::queue_utils::sp_credit_epoch;
use crate::queues::sp_access::ChunkEntry;
use crate::queues::vec_prefix::VecPrefixDrain;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::activation::bounded_slot_namespace;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::GrowingSpscProtocol;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::cursor::{ProducerCursor, park_cursor, unpark_cursor};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops::{spsc_link_ready, spsc_publish_done, spsc_publish_ready};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{SpscEnqueued, SpscShared, SpscWriter, SpscWriterToken};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::Loan;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::producer_writer::{SpscRefusal, WriterState};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{refreshed_credit_is_safe, represents};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use state::{
    CursorBody, SpBatchState, SpFillContext, begin_grow_state, bind_and_release_link,
    borrow_spsc_tail_cursor, finish_grow_state, prepare_next_chunk_life_and_marker,
    same_batch_origin, same_fill_origin, sp_batch_valid, sp_fill_state_valid, spsc_active_ready,
};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    /// Allocates and links a successor chunk at `tail`, advancing the tail cursor and granting a fresh window.
    ///
    /// # Safety
    ///
    /// The sole producer must own the entry cache and have exhausted the tail chunk at `tail`.
    #[inline]
    #[verus_spec(epoch =>
        with Tracked(proto): Tracked<&GrowingSpscProtocol<T, S>>,
            Tracked(writer): Tracked<&mut SpscWriter>,
            Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(body): Tracked<CursorBody<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> next_body: Tracked<CursorBody<T, S>>
        requires
            proto.matches_core(self.target()),
            old(writer).id() == proto.writer_id,
            !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
            old(writer)@.tickets.valid(), old(writer)@.tickets.owns_tail(),
            old(writer)@.tickets.visible(old(writer)@.seen),
            !old(writer)@.tickets.positions().bounded,
            old(writer)@.tickets.positions().head == self.target().head_counter().loc(),
            old(writer)@.tickets.tail_word().loc() == self.target().tail_counter().loc(),
            old(writer)@.tickets.epoch_word().loc() == self.target().epoch_counter().loc(),
            old(writer)@.tickets.positions().window == proto.shared.growing_key().window_size(),
            old(writer)@.tickets.positions().first == proto.shared.growing_key().first_marker,
            old(writer)@.tickets.positions().pending.is_none(),
            2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
            old(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().epoch,
            old(writer)@.tickets.tail_word().hist().value(old(writer)@.tickets.positions().tail_stamp) == tail,
            represents(tail, old(writer)@.tickets.positions().tail),
            old(writer)@.park_token == Some(proto.park_token_id),
            old(writer)@.seen.contains(old(writer)@.floor.seen),
            old(writer)@.seen.contains(body.wmeta@.life_key.initial),
            2 * body.wmeta@.life_key.first <= old(writer)@.tickets.positions().tail,
            body.wmeta@.generation == 0 ==> body.wmeta@.entered,
            body.wmeta@.entered ==> old(writer)@.tickets.positions().epoch
                == old(writer)@.floor.position + proto.shared.growing_key().window_size()
                && 2 * body.wmeta@.life_key.first <= old(writer)@.floor.position,
            !body.wmeta@.entered ==> old(writer)@.tickets.positions().epoch
                == 2 * body.wmeta@.life_key.first + proto.shared.growing_key().window_size()
                && old(writer)@.floor.position <= 2 * body.wmeta@.life_key.first,
            old(cache).current_for(old(writer)@.tickets),
            old(cache).floor().is_some() ==> old(cache).origin() == old(writer)@.floor,
            old(cache).floor().is_none() ==> old(cache).renewed().is_none(),
            body.valid_for(proto.cursor_park.constant(), *old(waiting_for_entry), old(view)@),
            body.matches_entry(proto.cursor_park.constant(), *old(cache)),
            old(view)@.contains(old(writer)@.seen),
        ensures
            final(writer).id() == old(writer).id(),
            !final(writer)@.reserved, final(writer)@.pending_refresh.is_none(),
            final(writer)@.end == old(writer)@.end,
            final(writer)@.floor == old(writer)@.floor,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.seen == final(view)@,
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.seen.contains(next_body@.wmeta@.life_key.initial),
            final(writer)@.tickets.valid(),
            final(writer)@.tickets.owns_tail(),
            final(writer)@.tickets.visible(final(view)@),
            !final(writer)@.tickets.positions().bounded,
            final(writer)@.tickets.positions().head == self.target().head_counter().loc(),
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(writer)@.tickets.epoch_word().loc() == self.target().epoch_counter().loc(),
            final(writer)@.tickets.positions().window == proto.shared.growing_key().window_size(),
            final(writer)@.tickets.positions().first == proto.shared.growing_key().first_marker,
            final(writer)@.tickets.positions().pending.is_none(),
            final(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().tail,
            final(writer)@.tickets.positions().tail_stamp == old(writer)@.tickets.positions().tail_stamp,
            final(writer)@.tickets.positions().epoch
                == old(writer)@.tickets.positions().tail + proto.shared.growing_key().window_size(),
            final(writer)@.tickets.positions().tail < final(writer)@.tickets.positions().epoch,
            represents(epoch, final(writer)@.tickets.positions().epoch),
            final(cache).current_for(final(writer)@.tickets),
            final(cache).floor().is_none(),
            final(cache).renewed().is_none(),
            *final(waiting_for_entry),
            next_body@.valid_for(proto.cursor_park.constant(), *final(waiting_for_entry), final(view)@),
            next_body@.matches_entry(proto.cursor_park.constant(), *final(cache)),
            !next_body@.wmeta@.entered,
            next_body@.wmeta@.generation == body.wmeta@.generation + 1,
            2 * next_body@.wmeta@.life_key.first == final(writer)@.tickets.positions().tail,
            final(writer)@.floor.position <= 2 * next_body@.wmeta@.life_key.first,
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    unsafe fn sp_grow(self, tail: i64, waiting_for_entry: &mut bool) -> i64 {
        let core = self.core();
        proof_decl! {
            let ghost before = view@;
            let ghost gkey = proto.shared.growing_key();
            let ghost head_loc = core.head_counter().loc();
            let ghost slots_len = core.ring_layout().slots();
            let ghost start_pos = writer@.tickets.positions().tail;
            let ghost start_ticket = writer@.end;
            let ghost old_gen = body.wmeta@.generation;
            let ghost old_entered = body.wmeta@.entered;
            let tracked CursorBody {
                share: old_share,
                tail_word: mut tail_word,
                tail_stamp,
                next_word: mut old_next_word,
                next_stamp: old_next_stamp,
                marker: old_marker,
                active: old_active,
                wmeta: mut wmeta,
                instance: old_instance,
                take: mut take,
                seen: old_cursor_seen,
            } = body;
            let ghost old_slots = old_share.resource().chunk_value().slot_values();
            let ghost old_ptr = old_share.resource().pointer();
            let ghost old_first = wmeta@.life_key.first;
            // Prove `old_first < start_ticket` because window size >= 2.
            assert(gkey.window_size() >= 2);
            assert(old_first < start_ticket);
            // Prove `old_marker@.constant().activation == writer@.tickets.active()`.
            if wmeta@.generation == 0 {
                assert(cache.marker().is_none());
                assert(writer@.tickets.positions().current.is_none());
                assert(writer@.tickets.active() == old_marker@.constant().activation);
            } else {
                assert(cache.marker() == Some(old_marker@.constant().activation));
                assert(writer@.tickets.positions().current == Some(old_marker@.constant().activation));
                assert(writer@.tickets.active() == old_marker@.constant().activation);
            }
            let tracked begin_credit = create_open_invariant_credit();
            let tracked (tks, link_right, link_vacancy) = begin_grow_state(
                proto, old_instance, writer, &mut wmeta, view@, begin_credit,
            );
            let tracked mut tickets_opt: Option<ProducerTickets> = Some(tks);
            tickets_opt.unwrap().visible_later(writer@.seen, view@);
            assert(tickets_opt.unwrap().ready_to_stage(start_pos));
            let ghost cursor_read;
        }
        let old = {
            proof_with! { Tracked(&tail_word), Tracked(&mut *view) => Ghost(cursor_read) }
            padded_get(&core.producer).read_chunk()
        };
        proof_decl! {
            tail_word.get_timestamp_monotonic(before, old_cursor_seen);
            assert(tail_word.hist().contains_timestamp(cursor_read.timestamp));
            assert(cursor_read.timestamp == tail_stamp);
            assert(old == old_ptr);
            ThreadView::contains_trans(view@, before, old_cursor_seen);
            ThreadView::contains_trans(view@, old_cursor_seen, take@.view);
            tickets_opt.unwrap().visible_later(before, view@);
            let tracked distinct_credit = create_open_invariant_credit();
            let tracked next_lease;
            let tracked next_vacant;
        }
        let next = {
            proof_with! {
                Tracked(proto.ring.borrow()), Tracked(&mut take), Tracked(&mut *view),
                Tracked(&mut tickets_opt),
                Tracked(Some((old_marker.borrow(), &old_active, distinct_credit))),
                Ghost(start_pos)
                => (Tracked(next_lease), Tracked(next_vacant))
            }
            self.allocate_chunk::<false>()
        };
        proof_decl! {
            let tracked mut tickets = tickets_opt.tracked_unwrap();
            let tracked (next_init, next_next_word, Ghost(next_next_stamp), next_entry_right) = next_vacant;
            next_lease.binds_pointer(next);
            let ghost next_slots = next_lease.chunk_value().slot_values();
            let ghost next_activation = next_entry_right.activation();
        }
        {
            proof_with! { Tracked(&tickets), Tracked(&mut *cache) }
            ChunkEntry::wait_for_entry(waiting_for_entry);
        }
        core.ring_config().slots_are_power_of_two();
        proof_decl! {
            let ghost after_alloc = view@;
            ThreadView::contains_trans(after_alloc, before, old_cursor_seen);
            ThreadView::contains_trans(after_alloc, old_cursor_seen, old_share.resource().initialized_at());
            ThreadView::contains_trans(after_alloc, before, writer@.seen);
            let tracked mut full_next = Frac::new(next_lease);
            let tracked next_prod_share = full_next.split();
            let tracked next_cons_share = full_next;
            let tracked next_ready_view = view.weaken(next_cons_share.resource().initialized_at());
            let ghost old_init_view = old_share.resource().initialized_at();
            let tracked old_loan = Loan::start(old_share, view);
            let ghost after_loan = view@;
            ThreadView::contains_trans(after_loan, after_alloc, old_init_view);
            ThreadView::contains_trans(after_loan, after_alloc, next_entry_right.reset_seen());
            old_next_word.get_timestamp_monotonic(after_loan, old_cursor_seen);
            core.index_in_ring(tail, start_ticket);
            let ghost link_index = core.slot_index(tail);
            assert(0 <= link_index < old_slots.len());
            let ghost link_slot_loc = old_slots[link_index].link_location();
            let tracked staged_share;
            let tracked staged_link;
            let ghost _stage_write;
        }
        // SAFETY: `old_loan` keeps the producer's share of `old` live for the successor stage.
        {
            let old_chunk = verus_exec_expr! {
                unsafe { borrow_raw(old, Tracked(old_loan.borrow().borrow()), Tracked(&*view)) }
            };
            proof_with! {
                Tracked(&mut old_next_word), Tracked(&mut *view), Tracked(next_cons_share),
                Tracked(next_ready_view), Tracked(Some(&next_entry_right)),
                Ghost(link_slot_loc), Ghost(old_next_stamp)
                => (Tracked(staged_share), Tracked(staged_link), Ghost(_stage_write))
            }
            old_chunk.successor().stage_share(next);
        }
        proof_decl! {
            let ghost after_stage = view@;
            ThreadView::contains_trans(after_stage, after_loan, after_alloc);
            ThreadView::contains_trans(after_stage, after_alloc, next_entry_right.reset_seen());
            next_entry_right.word().get_timestamp_monotonic(after_stage, after_alloc);
            // Prepare next chunk's `Life` and bound `MarkerInvariant`.
            let tracked (
                next_marker_shared, next_active, next_entry_seen, next_bound,
                next_life, next_life_reader, next_inst_prod, next_inst_cons, life_seen,
            ) = prepare_next_chunk_life_and_marker::<T, S>(
                next_slots, next_init, next_entry_right, *view, head_loc, start_ticket, slots_len,
            );
            *view = life_seen;
            let tracked next_marker_cons = next_marker_shared.clone();
            let ghost next_ids = (next_prod_share.id(), next_marker_shared@.constant().claim);
            ThreadView::contains_trans(view@, after_stage, after_alloc);
            // Bind `staged_link` to the producer's cursor and active entry marker.
            ThreadView::contains_trans(view@, after_alloc, before);
            ThreadView::contains_trans(view@, before, old_cursor_seen);
            ThreadView::contains_trans(view@, old_cursor_seen, old_init_view);
            tail_word.get_timestamp_monotonic(view@, old_cursor_seen);
            tickets.visible_later(after_alloc, view@);
            S::physical_is_link_word(old_slots[link_index]);
            let tracked bind_credit = create_open_invariant_credit();
            let tracked rel_credit = create_open_invariant_credit();
            let tracked (bound_link, old_rel_at, next_meta_at) = bind_and_release_link(
                staged_link, &tail_word, old_loan.borrow().borrow(), old_marker, old_active,
                &tickets, next_marker_cons, next_entry_seen, next_inst_cons, view,
                core.ring_layout(), tail, tail_stamp, bind_credit, rel_credit,
            );
            let ghost after_meta = view@;
            ThreadView::contains_trans(view@, life_seen@, after_stage);
            ThreadView::contains_trans(view@, after_stage, bound_link.write().cell.stored_at());
            ThreadView::contains_trans(view@, after_stage, after_loan);
            ThreadView::contains_trans(view@, after_stage, after_alloc);
            ThreadView::contains_trans(view@, after_alloc, before);
            ThreadView::contains_trans(view@, before, writer@.seen);
            ThreadView::contains_trans(view@, before, link_right.mark@.seen);
            ThreadView::contains_trans(view@, before, link_right.mark@.granted);
            ThreadView::contains_trans(view@, after_alloc, next_prod_share.resource().initialized_at());
            ThreadView::contains_trans(view@, life_seen@, next_marker_shared@.constant().bound_reset_seen());
            assert(next_life.records =~= Map::<int, Option<S::Record>>::empty());
            assert(bound_link.write().activation == bound_link.source().unwrap().2.positions().pending);
            old_rel_at.value().expose_of(old_marker@);
            S::spsc_word_axioms(old_slots);
            let ghost extra_view = view@;
            let ghost old_next_ghost = old_next_word;
            let tracked extra: GrowingHandoffExtra<T, S> = (
                (staged_share.pack(), old_next_word),
                ((old_rel_at, link_vacancy), next_meta_at),
            );
            let ghost staged_write = bound_link.write();
            let ghost next_life_ghost = next_life;
            let ghost next_bound_id = next_bound.id();
            assert forall |parts: crate::queues::chunk::successor::verus::LinkPublicationParts<Chunk<T, S>, S::MarkerWord>,
                r: crate::queues::verus::growing_physical::loan::Released<Frac<crate::queues::chunk::raw_owner::ChunkLease<T, S>>>|
                crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).successor() == staged_write
                && crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).marker() == S::spsc_link_word()
                && crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).receipt().order == core::sync::atomic::Ordering::Release
                && crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).receipt().message_view.contains(extra_view)
                && crate::queues::verus::growing_physical::loan::valid(r)
                && crate::queues::verus::growing_physical::loan::value(r) == old_loan.value()
                && r.0.thread_view() == old_loan.thread_view()
                implies #[trigger] (proto.handoff.constant().entry_valid)(
                    wmeta@.generation,
                    crate::queues::verus::growing_spsc::HandoffMeta {
                        position: writer@.end,
                        link_stamp: crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).receipt().timestamp,
                        link_word: S::spsc_link_word(),
                        link_view: crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts).receipt().message_view,
                        link_cell: old_slots[link_index].link_location(),
                        old_share_id: wmeta@.share_id,
                        old_marker_claim: wmeta@.marker_claim,
                        next_first: next_life_ghost.key.first,
                        next_initial: next_life_ghost.key.initial,
                        next_cells: next_life_ghost.key.cells,
                        next_vacant: next_life_ghost.key.vacant,
                        next_records: next_life_ghost.key.records,
                        next_link_records: next_life_ghost.key.link_records,
                        next_entry_bound: next_bound_id,
                        next_instance: next_life_ghost.instance,
                        next_share_id: next_ids.0,
                        next_marker_claim: next_ids.1,
                    },
                    extra, parts, r,
                ) by {
                let p = crate::queues::chunk::successor::verus::LinkPublication::from_parts(parts);
                let mv = p.receipt().message_view;
                ThreadView::contains_trans(mv, extra_view, staged_write.cell.stored_at());
                ThreadView::contains_trans(mv, extra_view, next_prod_share.resource().initialized_at());
                ThreadView::contains_trans(mv, extra_view, old_rel_at.thread_view());
                ThreadView::contains_trans(mv, extra_view, next_meta_at.thread_view());
                ThreadView::contains_trans(mv, extra_view, life_seen@);
                ThreadView::contains_trans(mv, extra_view, next_marker_shared@.constant().bound_reset_seen());
                ThreadView::contains_trans(mv, extra_view, old_loan.thread_view());
                ThreadView::contains_trans(mv, extra_view, link_right.mark@.seen);
            };
            assert(spsc_link_ready::<T, S, Chunk<T, S>, GrowingHandoffExtra<T, S>>(
                core, old, tail, old_loan, &proto.handoff, extra, &proto.shared, *writer, wmeta,
                old_instance, link_right, bound_link, old_next_ghost, next_life, next_life_reader,
                next_bound, next_ids, view@, old_slots,
            ));
        }
        // SAFETY: `old` is the producer's active chunk, `tail` selects its frozen `LINK` slot, and `next` is staged.
        let _released_succ = verus_exec_expr! {
            unsafe {
                S::link_spsc::<Chunk<T, S>, GrowingHandoffExtra<T, S>>(
                    core, old, tail,
                    Tracked(old_loan), Tracked(&proto.handoff), Tracked(extra),
                    Tracked(&proto.shared), Tracked(&mut *writer), Tracked(&mut wmeta),
                    Tracked(old_instance), Tracked(link_right), Tracked(bound_link),
                    Ghost(old_next_ghost), Tracked(next_life), Tracked(next_life_reader),
                    Tracked(next_bound), Ghost(next_ids), Tracked(&mut *view), Ghost(old_slots),
                )
            }
        };
        proof_decl! {
            let tracked released_successor = _released_succ.get().tracked_unwrap();
            ThreadView::contains_trans(view@, after_meta, life_seen@);
            ThreadView::contains_trans(view@, life_seen@, after_stage);
            ThreadView::contains_trans(view@, after_stage, after_alloc);
            ThreadView::contains_trans(view@, after_alloc, before);
            ThreadView::contains_trans(view@, before, old_cursor_seen);
            tail_word.get_timestamp_monotonic(view@, old_cursor_seen);
            tickets.visible_later(after_alloc, view@);
            assert(released_successor.valid());
            assert(view@.contains(released_successor.receipt().message_view));
            let ghost advance_tail_write;
            let ghost _advance_epoch_write;
            let ghost _advance_view;
        }
        // SAFETY: This producer just published the successor at its exhausted tail.
        let epoch = unsafe {
            proof_with! {
                Tracked(&mut tail_word), Tracked(&mut *view), Tracked(&mut tickets),
                Tracked(&*cache), Tracked(released_successor), Ghost(tail_stamp)
                => (Ghost(advance_tail_write), Ghost(_advance_epoch_write), Ghost(_advance_view))
            }
            padded_get(&core.producer).advance_linked_chunk(next, tail, padded_get(&core.config))
        };
        proof_decl! {
            let ghost after_advance = view@;
            ThreadView::contains_trans(after_advance, writer@.seen, before);
            let tracked finish_credit = create_open_invariant_credit();
            finish_grow_state(proto, tickets, after_advance, writer, &mut wmeta, finish_credit);
            ThreadView::contains_trans(after_advance, writer@.seen, after_meta);
            ThreadView::contains_trans(after_advance, after_meta, life_seen@);
            ThreadView::contains_trans(after_advance, life_seen@, after_stage);
            ThreadView::contains_trans(after_advance, after_stage, after_alloc);
            ThreadView::contains_trans(after_advance, after_alloc, next_prod_share.resource().initialized_at());
            ThreadView::contains_trans(after_advance, after_alloc, take@.view);
            ThreadView::contains_trans(after_advance, life_seen@, next_marker_shared@.constant().bound_reset_seen());
            next_next_word.get_timestamp_monotonic(after_advance, after_alloc);
            let tracked built_body = CursorBody {
                share: next_prod_share,
                tail_word,
                tail_stamp: advance_tail_write.timestamp,
                next_word: next_next_word,
                next_stamp: next_next_stamp,
                marker: next_marker_shared,
                active: next_active,
                wmeta,
                instance: next_inst_prod,
                take,
                seen: after_advance,
            };
            // Prove `writer@.floor.position <= 2 * built_body.wmeta@.life_key.first`.
            if old_gen == 0 || old_entered {
                assert(writer@.floor.position <= 2 * start_ticket);
            }
        }
        proof_with! { |= Tracked(built_body) }
        epoch
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Renews exhausted credit from the consumer head in either a bounded queue or an entered growing chunk.
    ///
    /// # Safety
    ///
    /// The sole producer has exhausted the epoch at `tail` and established entry into this chunk.
    #[inline]
    #[verus_spec(epoch =>
        with Tracked(shared): Tracked<&SpscShared<S>>,
            Tracked(writer): Tracked<&mut SpscWriter>,
            Tracked(wmeta): Tracked<Option<&SpscWriterToken<S>>>,
            Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> refusal: Tracked<Option<SpscRefusal>>
        requires
            self.spsc_attached(),
            shared.is_bounded() == self.configuration().bounded_mode(),
            shared.namespace() == bounded_slot_namespace(),
            shared.spsc_key().head() == self.head_counter().loc(),
            shared.spsc_key().tail() == self.tail_counter().loc(),
            shared.spsc_key().epoch() == self.epoch_counter().loc(),
            shared.spsc_key().writer() == self.spsc_writer_id(),
            shared.spsc_key().window_size() == self.configuration().credit_window(),
            old(writer).id() == self.spsc_writer_id(),
            !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
            old(writer)@.tickets.valid(), old(writer)@.tickets.owns_tail(),
            old(writer)@.tickets.visible(old(writer)@.seen),
            old(writer)@.tickets.positions().head == self.head_counter().loc(),
            old(writer)@.tickets.tail_word().loc() == self.tail_counter().loc(),
            old(writer)@.tickets.epoch_word().loc() == self.epoch_counter().loc(),
            old(writer)@.tickets.positions().window == self.configuration().credit_window(),
            2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
            old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
            old(writer)@.tickets.positions().epoch
                == old(writer)@.floor.position + self.configuration().credit_window(),
            old(writer)@.seen.contains(old(writer)@.floor.seen),
            old(view)@.contains(old(writer)@.seen),
            old(cache).current_for(old(writer)@.tickets),
            old(cache).floor().is_some(),
            old(cache).origin() == old(writer)@.floor,
            represents(tail, old(writer)@.tickets.positions().tail),
            !self.configuration().bounded_mode() ==> (
                wmeta matches Some(wm) && wm.id() == shared.growing_key().writer_meta && wm@.entered
            ),
        ensures
            refusal@ matches Some(sample) ==> sample.observed.1.position == final(writer)@.floor.position,
            refusal@.is_some() == (self.configuration().bounded_mode() && epoch.is_none()),
            refusal@ matches Some(sample) ==> sample.full(
                self.head_counter().loc(), 2 * old(writer)@.end, self.bounded_capacity(), old(view)@, final(view)@,
            ),
            final(writer).id() == old(writer).id(),
            !final(writer)@.reserved, final(writer)@.pending_refresh.is_none(),
            final(writer)@.end == old(writer)@.end,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.tickets.valid(), final(writer)@.tickets.owns_tail(),
            final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(writer)@.tickets.epoch_word().loc() == self.epoch_counter().loc(),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(view)@.contains(old(view)@), final(view)@.contains(final(writer)@.seen),
            final(cache).current_for(final(writer)@.tickets),
            final(cache).floor().is_some(),
            final(cache).origin() == final(writer)@.floor,
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).floor() == old(cache).floor(),
            old(writer)@.floor.position <= final(writer)@.floor.position,
            if let Some(granted) = epoch {
                &&& final(writer)@.seen == final(view)@
                &&& final(writer)@.tickets.positions().tail < final(writer)@.tickets.positions().epoch
                &&& final(writer)@.tickets.positions().epoch
                    == final(writer)@.floor.position + self.configuration().credit_window()
                &&& final(writer)@.tickets.positions().epoch - final(writer)@.tickets.positions().tail
                    <= self.configuration().credit_window()
                &&& final(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().tail
                &&& final(writer)@.tickets.positions().tail_stamp == old(writer)@.tickets.positions().tail_stamp
                &&& final(writer)@.tickets.positions().bounded == old(writer)@.tickets.positions().bounded
                &&& final(writer)@.tickets.positions().head == old(writer)@.tickets.positions().head
                &&& final(writer)@.tickets.positions().window == old(writer)@.tickets.positions().window
                &&& final(writer)@.tickets.positions().first == old(writer)@.tickets.positions().first
                &&& final(writer)@.tickets.positions().current == old(writer)@.tickets.positions().current
                &&& final(writer)@.tickets.positions().pending == old(writer)@.tickets.positions().pending
                &&& represents(granted, final(writer)@.tickets.positions().epoch)
            } else {
                &&& final(writer)@ == old(writer)@
                &&& *final(cache) == *old(cache)
            },
        opens_invariants [bounded_slot_namespace()]
        no_unwind
    )]
    unsafe fn sp_refresh_credit(&self, tail: i64) -> Option<i64> {
        let window = padded_get(&self.config).window();
        proof_decl! {
            let ghost observed;
            let ghost before = writer@;
            let ghost start = view@;
        }
        let head = {
            proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(wmeta), Tracked(&mut *view) => Ghost(observed) }
            self.head_word()
                .acquire_spsc_credit_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! {
            ThreadView::contains_trans(view@, start, before.seen);
            ThreadView::contains_refl(view@);
            refreshed_credit_is_safe(
                head, tail, window, observed.1.position, before.tickets.positions().tail,
                observed.0.positions()[observed.0.tip()],
            );
        }
        let granted = sp_credit_epoch(head, tail, window);
        if let Some(value) = granted {
            proof_decl! {
                assert(observed.1.position > before.floor.position);
                assert(writer@.pending_refresh == Some(observed.1));
                assert(represents(value, observed.1.position + window));
                let ghost _write;
            }
            // SAFETY: The sole producer owns the epoch word and just acquired this head floor.
            unsafe {
                proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(cache), Tracked(&mut *view) => Ghost(_write) }
                self.epoch_word()
                    .install_spsc_credit::<S::Record, S::Vacancy, S::MarkerWord>(value);
            }
            proof! {
                ThreadView::contains_trans(view@, observed.1.seen, start);
                assert(before.tickets.positions().tail < writer@.tickets.positions().epoch);
            }
            return {
                proof_with! { |= Tracked(None) }
                Some(value)
            };
        }
        proof! {
            assert(observed.1.position == before.floor.position);
            assert(writer@ == before);
            before.tickets.tail_word().get_timestamp_monotonic(view@, start);
            before.tickets.epoch_word().get_timestamp_monotonic(view@, start);
            before.tickets.tail_word().get_timestamp_monotonic(start, before.seen);
            before.tickets.epoch_word().get_timestamp_monotonic(start, before.seen);
            assert(before.tickets.visible(view@));
        }
        proof_decl! {
            reveal(SpscRefusal::read_at);
            ThreadView::contains_refl(start);
            let tracked refusal = if self.configuration().bounded_mode() {
                Some(SpscRefusal { observed, wire: head, before: start })
            } else {
                None
            };
        }
        proof_with! { |= Tracked(refusal) }
        None
    }

    /// Grants room for the next offer and returns the new epoch, or `None` if a bounded queue is full.
    ///
    /// # Safety
    ///
    /// The sole producer has exhausted the current chunk's epoch at `tail`.
    #[verus_spec(epoch =>
        with Tracked(shared): Tracked<&SpscShared<S>>,
            Tracked(writer): Tracked<&mut SpscWriter>,
            Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(cursor): Tracked<Option<ProducerCursor<T, S>>>,
            Tracked(role): Tracked<&RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Option<ProducerCursor<T, S>>>, Tracked<Option<SpscRefusal>>)
        requires
            spsc_active_ready(self, *old(writer), *old(cache), cursor, *role, old(view)@),
            shared.is_bounded() == self.configuration().bounded_mode(),
            shared.namespace() == bounded_slot_namespace(),
            shared.spsc_key().head() == self.head_counter().loc(),
            shared.spsc_key().tail() == self.tail_counter().loc(),
            shared.spsc_key().epoch() == self.epoch_counter().loc(),
            shared.spsc_key().writer() == self.spsc_writer_id(),
            shared.spsc_key().window_size() == self.configuration().credit_window(),
            !self.configuration().bounded_mode() ==> *shared == self.growing_protocol_opt().unwrap().shared,
            old(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().epoch,
            old(writer)@.tickets.tail_word().hist().value(old(writer)@.tickets.positions().tail_stamp) == tail,
            represents(tail, old(writer)@.tickets.positions().tail),
        ensures
            self.configuration().bounded_mode() ==> old(writer)@.floor.position <= final(writer)@.floor.position,
            out.1@ matches Some(sample) ==> sample.observed.1.position == final(writer)@.floor.position,
            out.1@.is_some() == epoch.is_none(),
            out.1@ matches Some(sample) ==> sample.full(
                self.head_counter().loc(), 2 * old(writer)@.end, self.bounded_capacity(), old(view)@, final(view)@,
            ),
            spsc_active_ready(self, *final(writer), *final(cache), out.0@, *role, final(view)@),
            final(writer).id() == old(writer).id(),
            final(writer)@.end == old(writer)@.end,
            final(writer)@.initial == old(writer)@.initial,
            final(writer)@.park_token == old(writer)@.park_token,
            final(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().tail,
            final(writer)@.tickets.positions().tail_stamp == old(writer)@.tickets.positions().tail_stamp,
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(view)@.contains(old(view)@),
            !self.configuration().bounded_mode() ==> epoch.is_some(),
            epoch matches Some(granted) ==> {
                &&& final(writer)@.tickets.positions().tail < final(writer)@.tickets.positions().epoch
                &&& final(writer)@.tickets.positions().epoch - final(writer)@.tickets.positions().tail
                    <= self.configuration().credit_window()
                &&& represents(granted, final(writer)@.tickets.positions().epoch)
            },
        opens_invariants any
    )]
    unsafe fn sp_make_room(&self, tail: i64) -> Option<i64> {
        let growing_opt = self.growing();
        if growing_opt.is_none() {
            proof_decl! { let tracked refusal; }
            // SAFETY: a bounded queue stays in its initial chunk.
            let granted = unsafe {
                proof_with! { Tracked(shared), Tracked(&mut *writer), Tracked(None), Tracked(&mut *cache), Tracked(&mut *view) => Tracked(refusal) }
                self.sp_refresh_credit(tail)
            };
            proof! {
                if let Some(_) = granted {
                    ThreadView::contains_trans(view@, old(view)@, self.bounded_meta_opt().unwrap().initial);
                    ThreadView::contains_trans(view@, old(view)@, role.required_view());
                } else {
                    ThreadView::contains_trans(view@, old(view)@, self.bounded_meta_opt().unwrap().initial);
                    ThreadView::contains_trans(view@, old(view)@, role.required_view());
                }
            }
            return {
                proof_with! { |= (Tracked(cursor), Tracked(refusal)) }
                granted
            };
        }
        let growing = growing_opt.unwrap();

        proof_decl! {
            let ghost before = view@;
            let tracked mut cursor = cursor;
            let tracked proto = self.borrow_growing_protocol();
            let tracked (mut body, mut waiting_perm) = CursorBody::split(cursor.tracked_take());
            let ghost park_key = proto.cursor_park.constant();
            assert(body.valid_for(park_key, *waiting_perm.value(), view@));
            assert(body.matches_entry(park_key, *cache));
        }
        // SAFETY: this queue has one active producer, which owns this entry cache.
        let waiting_for_entry = unsafe {
            proof_with! { Tracked(&mut waiting_perm) }
            padded_get(&self.producer).waiting()
        };
        if *waiting_for_entry {
            proof! {
                let ghost wm = body.wmeta@;
                assert(!wm.entered);
                assert(wm.generation > 0);
                assert(cache.marker() == Some(body.marker@.constant().activation));
                assert(!body.marker@.constant().bound_initial_entered());
                ThreadView::contains_trans(view@, body.seen, body.share.resource().initialized_at());
                ThreadView::contains_trans(view@, body.seen, body.marker@.constant().bound_reset_seen());
                body.tail_word.get_timestamp_monotonic(view@, body.seen);
            }
            // SAFETY: this producer cannot retire the tail chunk before linking its successor.
            // Entry orders the following head sample after this activation's boundary store.
            unsafe {
                proof_with! {
                    Ghost(body.share.resource().pointer()), Ghost(body.tail_stamp),
                    Tracked(body.share.borrow()), Tracked(&body.tail_word),
                    Tracked(body.marker.borrow()), Tracked(&body.active),
                    Tracked(&proto.shared), Tracked(&mut *writer), Tracked(&mut body.wmeta),
                    Tracked(&mut *cache), Tracked(&mut *view)
                }
                padded_get(&self.producer).observe_tail_entry_in_spsc(waiting_for_entry);
            }
            proof! {
                ThreadView::contains_trans(view@, before, body.seen);
                if *waiting_for_entry {
                    ThreadView::contains_trans(view@, before, writer@.seen);
                } else {
                    ThreadView::contains_trans(view@, before, body.wmeta@.life_key.initial);
                    ThreadView::contains_trans(view@, before, old(writer)@.seen);
                    ThreadView::contains_trans(view@, old(writer)@.seen, body.wmeta@.life_key.initial);
                }
            }
        }
        // SAFETY: a clear cache means the initial chunk or an acquired entry.
        if !*waiting_for_entry {
            proof! {
                assert(body.wmeta@.entered);
                assert(cache.floor().is_some());
                assert(cache.origin() == writer@.floor);
                assert(writer@.tickets.positions().epoch
                    == writer@.floor.position + self.configuration().credit_window());
                ThreadView::contains_trans(view@, before, body.seen);
            }
            let refreshed = unsafe {
                proof_with! {
                    Tracked(shared), Tracked(&mut *writer), Tracked(Some(&body.wmeta)),
                    Tracked(&mut *cache), Tracked(&mut *view) => _
                }
                self.sp_refresh_credit(tail)
            };
            if let Some(epoch) = refreshed {
                proof_decl! {
                    ThreadView::contains_trans(view@, before, body.seen);
                    ThreadView::contains_trans(view@, before, role.required_view());
                    ThreadView::contains_trans(view@, before, old(writer)@.seen);
                    ThreadView::contains_trans(view@, old(writer)@.seen, body.wmeta@.life_key.initial);
                    assert(body.valid_for(park_key, *waiting_perm.value(), view@));
                    assert(body.matches_entry(park_key, *cache));
                    let tracked rebuilt = Some(body.rejoin(waiting_perm));
                }
                return {
                    proof_with! { |= (Tracked(rebuilt), Tracked(None)) }
                    Some(epoch)
                };
            }
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before, body.seen);
            assert(view@.contains(writer@.seen));
            assert(body.valid_for(park_key, *waiting_for_entry, view@));
            assert(body.matches_entry(park_key, *cache));
            let tracked next_body;
        }
        let granted = unsafe {
            proof_with! {
                Tracked(proto), Tracked(&mut *writer), Tracked(&mut *cache),
                Tracked(body), Tracked(&mut *view)
                => Tracked(next_body)
            }
            growing.sp_grow(tail, waiting_for_entry)
        };
        proof_decl! {
            ThreadView::contains_trans(view@, before, role.required_view());
            let tracked rebuilt = Some(next_body.rejoin(waiting_perm));
        }
        proof_with! { |= (Tracked(rebuilt), Tracked(None)) }
        Some(granted)
    }

    /// Appends `item`, or returns it when a bounded queue has no visible space.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sp_*` methods at a time, and none may call the `mp_*` ones.
    #[inline]
    #[verus_spec(result =>
        with Tracked(state): Tracked<WriterState>,
            Tracked(role): Tracked<RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<WriterState>, Tracked<RoleRight>, Tracked<Option<SpscEnqueued<S>>>, Tracked<Option<SpscRefusal>>,
            )
        requires
            self.spsc_attached(),
            state.valid(),
            state.writer().id() == self.spsc_writer_id(),
            state.head() == self.head_counter().loc(),
            role.matches(&self.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(state.required_view()),
        ensures
            self.bounded_capacity().is_some() ==> state.writer()@.floor.position <= out.0@.writer()@.floor.position,
            out.3@ matches Some(sample) ==> sample.observed.1.position == out.0@.writer()@.floor.position,
            out.3@.is_some() == result.is_err(),
            out.3@ matches Some(sample) ==> sample.full(
                self.head_counter().loc(), 2 * out.0@.writer()@.end, self.bounded_capacity(), old(view)@, final(view)@,
            ),
            out.0@.valid(),
            out.0@.writer().id() == state.writer().id(),
            out.0@.head() == state.head(),
            out.0@.startup() == state.startup(),
            out.1@ == role,
            final(view)@.contains(old(view)@),
            final(view)@.contains(out.0@.required_view()),
            final(view)@.contains(role.required_view()),
            self.bounded_capacity().is_none() ==> result == Ok(()),
            result.is_ok() == out.2@.is_some(),
            match result {
                Ok(()) => {
                    &&& out.0@.writer()@.end == state.writer()@.end + 1
                    &&& out.2@ matches Some(enq)
                        && enq.registry() == self.spsc_registry_id()
                        && enq.record().ticket == state.writer()@.end
                        && S::item(enq.record().payload) == item
                        && final(view)@.contains(enq.record().message.message)
                }
                Err(returned) => {
                    &&& returned == item
                    &&& out.0@.writer()@.end == state.writer()@.end
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sp_offer(&self, item: T) -> Result<(), T> {
        proof_decl! {
            let ghost before = view@;
            let ghost startup = state.startup();
            let ghost orig_end = state.writer()@.end;
            let tracked auth_credit = create_open_invariant_credit();
            self.authenticate_spsc_writer(&state, auth_credit);
            let tracked (shared, registry) = self.borrow_spsc_invariant();
            let tracked (mut writer, mut entry, mut park_token_opt) = state.into_parts_with_cursor();
            let tracked mut cursor_opt: Option<ProducerCursor<T, S>> = if !self.configuration().bounded_mode() {
                let tracked proto = self.borrow_growing_protocol();
                let tracked mut tok = park_token_opt.tracked_take();
                let ghost parked_v = tok@.unwrap().0;
                ThreadView::join_contains(writer@.seen, startup);
                ThreadView::join_contains(writer@.seen.join(startup), parked_v);
                ThreadView::contains_trans(before, state.required_view(), parked_v);
                ThreadView::contains_trans(before, state.required_view(), writer@.seen);
                let tracked unpark_credit = create_open_invariant_credit();
                let tracked c = unpark_cursor(&proto.cursor_park, &mut tok, *view, unpark_credit);
                let tracked cur_auth_credit = create_open_invariant_credit();
                self.authenticate_growing_cursor(&writer, &c.wmeta, cur_auth_credit);
                park_token_opt = Some(tok);
                Some(c)
            } else {
                ThreadView::join_contains(writer@.seen, startup);
                ThreadView::contains_trans(before, state.required_view(), writer@.seen);
                ThreadView::contains_trans(before, state.required_view(), startup);
                None
            };
            assert(spsc_active_ready(self, writer, entry, cursor_opt, role, view@));
            let ghost _tail_read;
            let ghost _epoch_read;
        }
        let tail = {
            proof_with! { Tracked(shared), Tracked(&writer), Tracked(&mut *view) => Ghost(_tail_read) }
            self.tail_word()
                .sp_load_spsc::<S::Record, S::Vacancy, S::MarkerWord, true>()
        };
        proof! {
            ThreadView::contains_trans(view@, before, writer@.seen);
        }
        let epoch = {
            proof_with! { Tracked(shared), Tracked(&writer), Tracked(&mut *view) => Ghost(_epoch_read) }
            self.epoch_word()
                .sp_load_spsc::<S::Record, S::Vacancy, S::MarkerWord, false>()
        };
        proof_decl! {
            let ghost positions = (writer@.tickets.positions().tail, writer@.tickets.positions().epoch);
            let ghost after_loads = view@;
            ThreadView::contains_trans(after_loads, before, role.required_view());
            if !self.configuration().bounded_mode() {
                ThreadView::contains_trans(after_loads, before, cursor_opt.unwrap().seen);
            } else {
                ThreadView::contains_trans(after_loads, before, self.bounded_meta_opt().unwrap().initial);
            }
        }
        let exhausted = {
            proof_with! { Ghost(positions) }
            queue_utils::sp_credit_exhausted(epoch, tail)
        };
        if exhausted {
            proof_decl! { let tracked refusal; }
            // SAFETY: Credit is exhausted at `tail`.
            let made = unsafe {
                proof_with! {
                    Tracked(shared), Tracked(&mut writer), Tracked(&mut entry),
                    Tracked(cursor_opt), Tracked(&role), Tracked(&mut *view)
                    => (Tracked(cursor_opt), Tracked(refusal))
                }
                self.sp_make_room(tail)
            };
            if made.is_none() {
                proof_decl! {
                    assert(self.configuration().bounded_mode());
                    ThreadView::contains_trans(view@, after_loads, before);
                    ThreadView::contains_trans(view@, before, startup);
                    ThreadView::contains_trans(view@, before, role.required_view());
                    let ghost acquired = view@;
                    let tracked next_state = WriterState::new(writer, entry, startup);
                    let tracked covered = view.weaken(next_state.writer()@.seen).join(view.weaken(startup));
                    *view = view.join(covered);
                    let ghost sample = refusal.unwrap();
                    ThreadView::contains_trans(sample.before, after_loads, before);
                    ThreadView::contains_trans(view@, acquired, sample.observed.1.seen);
                    ThreadView::contains_trans(view@, old(view)@, role.required_view());
                }
                return {
                    proof_with! { |= (Tracked(next_state), Tracked(role), Tracked(None), Tracked(refusal)) }
                    Err(item)
                };
            }
        }
        self.ring_config().slots_are_power_of_two();
        proof_decl! {
            let ghost after_room = view@;
            ThreadView::contains_trans(after_room, before, role.required_view());
            assert(2 * writer@.end < writer@.tickets.positions().epoch);
            self.index_in_ring(tail, orig_end);
            let tracked (share_and_tail, mut wmeta_opt, instance_opt, cursor_rest) =
                if !self.configuration().bounded_mode() {
                    let tracked c = cursor_opt.tracked_take();
                    let tracked ProducerCursor {
                        share, tail_word, tail_stamp, next_word, next_stamp, waiting,
                        marker, active, wmeta, instance, take, seen,
                    } = c;
                    let tracked inst_copy = instance.clone();
                    (
                        Some((share, tail_word, Ghost(tail_stamp), Ghost(seen))),
                        Some(wmeta),
                        Some(inst_copy),
                        Some((next_word, Ghost(next_stamp), waiting, marker, active, instance, take)),
                    )
                } else {
                    (None, None, None, None)
                };
            let tracked (tail_lease, tail_points, Ghost(tail_ptr), Ghost(slots)) =
                borrow_spsc_tail_cursor(self, &share_and_tail, view@);
            let ghost _slot_read;
        }
        // SAFETY: Admission grants this ticket in the current tail chunk. Growth has
        // advanced the cursor before returning, and the sole producer keeps that chunk
        // live until it links another successor.
        let slot = unsafe {
            proof_with! { Ghost(tail_ptr), Tracked(tail_lease), Tracked(tail_points), Tracked(&mut *view) => Ghost(_slot_read) }
            self.producer_tail_slot(tail)
        };
        proof_decl! {
            let ghost after_slot = view@;
            ThreadView::contains_trans(after_slot, after_room, writer@.seen);
            ThreadView::contains_trans(after_slot, after_room, role.required_view());
            if self.configuration().bounded_mode() {
                ThreadView::contains_trans(after_slot, after_room, self.bounded_meta_opt().unwrap().initial);
            }
            let ghost producer_flag = self.role_fields().producer_flag();
            assert(spsc_publish_ready(
                slot, shared, registry, writer, wmeta_opt, instance_opt, role, view@, slots, producer_flag,
            ));
        }
        let _published = verus_exec_expr! {
            unsafe {
                slot.publish_spsc(
                    item, Tracked(shared), Tracked(registry), Tracked(&mut writer),
                    Tracked(&mut wmeta_opt), Tracked(instance_opt), Tracked(role),
                    Tracked(&mut *view), Ghost(slots), Ghost(producer_flag),
                )
            }
        };
        proof_decl! {
            let tracked (role, enqueued) = _published.get();
            let ghost after_publish = view@;
            ThreadView::contains_trans(after_publish, after_slot, after_room);
            let ghost logical_tail = writer@.tickets.positions().tail;
            assert(represents(tail, logical_tail));
        }
        let next = {
            proof_with! { Ghost(logical_tail) }
            queue_utils::sp_next_ticket(tail)
        };
        proof_decl! {
            assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
            let ghost _tail_write;
        }
        // SAFETY: The slot at `tail` was just published with Release under valid credit.
        unsafe {
            proof_with! { Tracked(shared), Tracked(&mut writer), Tracked(&mut *view), Ghost(1nat) => Ghost(_tail_write) }
            self.tail_word()
                .sp_publish_spsc_tail::<S::Record, S::Vacancy, S::MarkerWord>(next);
        }
        proof_decl! {
            let ghost after_tail = view@;
            ThreadView::contains_trans(after_tail, after_publish, after_slot);
            ThreadView::contains_trans(after_tail, after_slot, after_room);
            ThreadView::contains_trans(after_tail, after_room, before);
            ThreadView::contains_trans(after_tail, before, startup);
            ThreadView::contains_trans(after_tail, before, role.required_view());
            let tracked next_state = if !self.configuration().bounded_mode() {
                let tracked proto = self.borrow_growing_protocol();
                let tracked (share, tail_word, Ghost(tail_stamp), Ghost(seen)) =
                    share_and_tail.tracked_unwrap();
                let tracked (next_word, Ghost(next_stamp), waiting, marker, active, instance, take) =
                    cursor_rest.tracked_unwrap();
                let tracked wmeta = wmeta_opt.tracked_unwrap();
                let tracked rebuilt = ProducerCursor {
                    share, tail_word, tail_stamp, next_word, next_stamp, waiting,
                    marker, active, wmeta, instance, take, seen,
                };
                ThreadView::contains_trans(after_tail, after_room, seen);
                let tracked mut tok = park_token_opt.tracked_take();
                let tracked park_credit = create_open_invariant_credit();
                park_cursor(&proto.cursor_park, &mut tok, rebuilt, entry, view, park_credit);
                let ghost parked_v = view@;
                ThreadView::contains_trans(parked_v, after_tail, writer@.seen);
                ThreadView::contains_trans(parked_v, after_tail, startup);
                ThreadView::contains_trans(parked_v, after_tail, role.required_view());
                let tracked ws = WriterState::new_with_cursor(writer, entry, startup, tok);
                let tracked req = view.weaken(ws.writer()@.seen).join(view.weaken(startup)).join(view.weaken(parked_v));
                *view = view.join(req);
                ThreadView::contains_trans(view@, parked_v, before);
                ThreadView::contains_trans(view@, parked_v, role.required_view());
                ThreadView::contains_trans(parked_v, after_tail, after_publish);
                ThreadView::contains_trans(view@, parked_v, after_publish);
                ThreadView::contains_trans(view@, after_publish, enqueued.record().message.message);
                ws
            } else {
                let tracked ws = WriterState::new(writer, entry, startup);
                let tracked req = view.weaken(ws.writer()@.seen).join(view.weaken(startup));
                *view = view.join(req);
                ThreadView::contains_trans(view@, after_tail, before);
                ThreadView::contains_trans(view@, after_tail, role.required_view());
                ThreadView::contains_trans(view@, after_tail, after_publish);
                ThreadView::contains_trans(view@, after_publish, enqueued.record().message.message);
                ws
            };
        }
        proof_with! { |= (Tracked(next_state), Tracked(role), Tracked(Some(enqueued)), Tracked(None)) }
        Ok(())
    }

    /// Publishes one element within a verified single-producer batch.
    #[inline(always)]
    #[verus_spec(next =>
        requires
            sp_batch_valid(self, chunk.slot_values(), _index as int, position, _state@),
            self.backed_by(chunk),
            _index < _state@.0.count,
            item == _state@.0.input[_state@.0.cursor + _index as int],
        ensures
            same_batch_origin(_state@, next.1@),
            sp_batch_valid(self, chunk.slot_values(), _index as int + 1, next.0, next.1@),
        opens_invariants any
    )]
    unsafe fn sp_publish_batch_item<'a>(
        &self,
        chunk: &Chunk<T, S>,
        position: i64,
        _index: usize,
        item: T,
        _state: Tracked<SpBatchProgress<'a, T, S>>,
    ) -> (i64, Tracked<SpBatchProgress<'a, T, S>>) {
        self.ring_config().slots_are_power_of_two();
        proof_decl! {
            let tracked (SpBatchState {
                shared, registry, mut writer, mut wmeta, instance, role, mut receipts,
                base_writer, base_wmeta, base_instance, base_role, base_view, input, cursor, count,
            }, mut view) = _state.get();
            let ghost before = view@;
            let ghost prior_seen = writer@.seen;
            self.index_in_ring(position, writer@.end);
            let ghost slots = chunk.slot_values();
            let ghost producer_flag = self.role_fields().producer_flag();
            let ghost logical_pos = 2 * writer@.end;
        }
        // SAFETY: `chunk` has this core's ring layout and `position` is within the reserved batch.
        let slot = unsafe { self.slot_at(chunk, position) };
        proof! {
            assert(spsc_publish_ready(
                slot, shared, registry, writer, wmeta, instance, role, view@, slots, producer_flag,
            ));
        }
        let _published = verus_exec_expr! {
            unsafe {
                slot.publish_spsc(
                    item, Tracked(shared), Tracked(registry), Tracked(&mut writer),
                    Tracked(&mut wmeta), Tracked(instance), Tracked(role),
                    Tracked(&mut view), Ghost(slots), Ghost(producer_flag),
                )
            }
        };
        let next_pos = {
            proof_with! { Ghost(logical_pos) }
            queue_utils::sp_next_ticket(position)
        };
        proof_decl! {
            assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
            let tracked (role, enqueued) = _published.get();
            ThreadView::contains_trans(view@, before, base_view);
            ThreadView::contains_trans(view@, before, prior_seen);
            ThreadView::contains_trans(view@, prior_seen, base_writer.seen);
            ThreadView::contains_trans(view@, before, role.required_view());
            if self.configuration().bounded_mode() {
                ThreadView::contains_trans(view@, before, shared.constant().initial);
            }
            receipts.tracked_insert(cursor + _index as int, enqueued);
            assert(represents(next_pos, 2 * (base_writer.end + _index as int + 1)));
            assert forall |i: int| #[trigger] receipts.contains_key(i)
                <==> cursor <= i < cursor + _index as int + 1 by {};
            assert forall |i: int| cursor <= i < cursor + _index as int + 1 implies {
                let r = #[trigger] receipts[i];
                &&& r.registry() == registry.id()
                &&& r.record().ticket == base_writer.end + (i - cursor)
                &&& S::item(r.record().payload) == input[i]
                &&& view@.contains(r.record().message.message)
            } by {
                if i < cursor + _index as int {
                    ThreadView::contains_trans(view@, before, receipts[i].record().message.message);
                }
            };
            let tracked next_state = (SpBatchState {
                shared, registry, writer, wmeta, instance, role, receipts,
                base_writer, base_wmeta, base_instance, base_role, base_view, input, cursor, count,
            }, view);
        }
        (next_pos, verus_exec_expr! { Tracked(next_state) })
    }

    /// Publishes one contiguous batch for `sp_fill`, returning `false` only if a bounded queue is full.
    #[inline(always)]
    #[verus_spec(out =>
        requires
            old(drain).pending().len() > 0,
            sp_fill_state_valid(self, old(drain), _fill_state@),
        ensures
            final(drain).capacity() == old(drain).capacity(),
            final(drain).restored() == old(drain).restored(),
            same_fill_origin(_fill_state@, out.1@),
            self.configuration().bounded_mode() ==>
                _fill_state@.0.writer@.floor.position <= out.1@.0.writer@.floor.position,
            out.1@.0.refusal.is_some() == !out.0,
            sp_fill_state_valid(self, final(drain), out.1@),
            out.1@.2@.contains(_fill_state@.2@),
            !self.configuration().bounded_mode() ==> out.0,
            if out.0 {
                &&& final(drain).cursor() > old(drain).cursor()
                &&& final(drain).pending().len() < old(drain).pending().len()
            } else {
                &&& final(drain).cursor() == old(drain).cursor()
                &&& final(drain).pending() == old(drain).pending()
            },
        opens_invariants any
    )]
    unsafe fn sp_fill_batch<'a>(
        &self,
        drain: &mut VecPrefixDrain<'_, T>,
        _fill_state: Tracked<SpFillState<'a, T, S>>,
    ) -> (bool, Tracked<SpFillState<'a, T, S>>) {
        proof_decl! {
            let tracked (SpFillContext {
                shared, registry, mut writer, mut entry, role, receipts: mut all_receipts, refusal: _,
                orig_writer_id, orig_end, orig_initial, orig_park_token, orig_role, before, incoming,
            }, mut cursor_opt, mut view) = _fill_state.get();
            let ghost iter_before = view@;
            let ghost iter_cursor = drain.cursor() as int;
            let ghost _tail_read;
            let ghost _epoch_read;
        }
        let tail = {
            proof_with! { Tracked(shared), Tracked(&writer), Tracked(&mut view) => Ghost(_tail_read) }
            self.tail_word()
                .sp_load_spsc::<S::Record, S::Vacancy, S::MarkerWord, true>()
        };
        proof! { ThreadView::contains_trans(view@, iter_before, writer@.seen); }
        let epoch = {
            proof_with! { Tracked(shared), Tracked(&writer), Tracked(&mut view) => Ghost(_epoch_read) }
            self.epoch_word()
                .sp_load_spsc::<S::Record, S::Vacancy, S::MarkerWord, false>()
        };
        proof_decl! {
            let ghost config = self.configuration();
            let ghost positions = (writer@.tickets.positions().tail, writer@.tickets.positions().epoch);
        }
        let mut room = {
            proof_with! { Ghost(config), Ghost(positions) }
            queue_utils::sp_room(epoch, tail)
        };
        proof_decl! {
            let ghost after_loads = view@;
            ThreadView::contains_trans(after_loads, iter_before, role.required_view());
            if !self.configuration().bounded_mode() {
                ThreadView::contains_trans(after_loads, iter_before, cursor_opt.unwrap().seen);
            } else {
                ThreadView::contains_trans(after_loads, iter_before, self.bounded_meta_opt().unwrap().initial);
            }
        }
        if room <= 0 {
            proof_decl! { let tracked refusal; }
            // SAFETY: Credit is exhausted at `tail`.
            let Some(next_epoch) = (unsafe {
                proof_with! {
                    Tracked(shared), Tracked(&mut writer), Tracked(&mut entry),
                    Tracked(cursor_opt), Tracked(&role), Tracked(&mut view)
                    => (Tracked(cursor_opt), Tracked(refusal))
                }
                self.sp_make_room(tail)
            }) else {
                proof_decl! {
                    assert(self.configuration().bounded_mode());
                    ThreadView::contains_trans(view@, after_loads, iter_before);
                    ThreadView::contains_trans(view@, iter_before, before);
                    assert forall |i: int| 0 <= i < drain.cursor() as int implies
                        view@.contains((#[trigger] all_receipts[i]).record().message.message) by {
                        ThreadView::contains_trans(view@, iter_before, all_receipts[i].record().message.message);
                    };
                    let ghost sample = refusal.unwrap();
                    ThreadView::contains_trans(after_loads, iter_before, before);
                    ThreadView::contains_trans(sample.before, after_loads, before);
                    let tracked unchanged = (SpFillContext {
                        refusal,
                        shared, registry, writer, entry, role,
                        receipts: all_receipts, orig_writer_id, orig_end, orig_initial,
                        orig_park_token, orig_role, before, incoming,
                    }, cursor_opt, view);
                }
                return (false, verus_exec_expr! { Tracked(unchanged) });
            };
            proof_decl! {
                let ghost new_positions = (writer@.tickets.positions().tail, writer@.tickets.positions().epoch);
            }
            room = {
                proof_with! { Ghost(config), Ghost(new_positions) }
                queue_utils::sp_room(next_epoch, tail)
            };
        }

        let count = {
            proof_with! { Ghost(config) }
            queue_utils::sp_batch_count(room, drain.remaining())
        };
        proof_decl! {
            let ghost after_room = view@;
            assert(0 < count <= drain.pending().len());
            assert(2 * (writer@.end + count as int) <= writer@.tickets.positions().epoch);
            let tracked (share_and_tail, wmeta_opt, instance_opt, cursor_rest) =
                if !self.configuration().bounded_mode() {
                    let tracked c = cursor_opt.tracked_take();
                    let tracked ProducerCursor {
                        share, tail_word, tail_stamp, next_word, next_stamp, waiting,
                        marker, active, wmeta, instance, take, seen,
                    } = c;
                    let tracked inst_copy = instance.clone();
                    (
                        Some((share, tail_word, Ghost(tail_stamp), Ghost(seen))),
                        Some(wmeta),
                        Some(inst_copy),
                        Some((next_word, Ghost(next_stamp), waiting, marker, active, instance, take)),
                    )
                } else {
                    (None, None, None, None)
                };
            let tracked (tail_lease, tail_points, Ghost(tail_ptr), Ghost(_slots)) =
                borrow_spsc_tail_cursor(self, &share_and_tail, view@);
            let ghost chunk_read;
        }
        let raw_chunk = {
            proof_with! { Tracked(tail_points), Tracked(&mut view) => Ghost(chunk_read) }
            padded_get(&self.producer).read_chunk()
        };
        proof_decl! {
            assert(tail_points.hist().contains_timestamp(chunk_read.timestamp));
            assert(raw_chunk == tail_ptr);
            let ghost after_chunk_ptr = view@;
            ThreadView::contains_trans(after_chunk_ptr, after_room, tail_lease.initialized_at());
            ThreadView::contains_trans(after_chunk_ptr, after_room, writer@.seen);
            ThreadView::contains_trans(after_chunk_ptr, after_room, role.required_view());
        }
        // SAFETY: The sole producer keeps its current tail chunk live for this batch.
        let chunk = verus_exec_expr! {
            unsafe { borrow_raw(raw_chunk, Tracked(tail_lease), Tracked(&view)) }
        };
        proof_decl! {
            if self.configuration().bounded_mode() {
                ThreadView::contains_trans(after_chunk_ptr, after_room, self.bounded_meta_opt().unwrap().initial);
            }
            let ghost base_writer = writer@;
            let ghost base_wmeta = wmeta_opt;
            let ghost base_instance = instance_opt;
            let ghost base_role = role;
            let ghost base_view = view@;
            let tracked init_progress = (SpBatchState {
                shared, registry, writer, wmeta: wmeta_opt, instance: instance_opt,
                role, receipts: Map::tracked_empty(),
                base_writer, base_wmeta, base_instance, base_role, base_view,
                input: incoming, cursor: iter_cursor, count,
            }, view);
            let ghost init_progress_ghost = init_progress;
            drain.locate_prefix();
            assert(sp_batch_valid(self, chunk.slot_values(), 0, tail, init_progress));
        }
        let init_state = (tail, verus_exec_expr! { Tracked(init_progress) });
        let publish = verus_exec_expr! {
            |index: usize, item: T, st: (i64, Tracked<SpBatchProgress<'a, T, S>>)|
                -> (next: (i64, Tracked<SpBatchProgress<'a, T, S>>))
                requires
                    index < count,
                    item == incoming[iter_cursor + index as int],
                    same_batch_origin(init_progress_ghost, st.1@),
                    sp_batch_valid(self, chunk.slot_values(), index as int, st.0, st.1@),
                ensures
                    same_batch_origin(init_progress_ghost, next.1@),
                    sp_batch_valid(self, chunk.slot_values(), index as int + 1, next.0, next.1@),
            {
                // SAFETY: The batch count is bounded by the remaining input and producer credit.
                unsafe { self.sp_publish_batch_item(chunk, st.0, index, item, st.1) }
            }
        };
        // SAFETY: The batch count is bounded by the remaining input and producer credit.
        let (position, _done_state) = unsafe {
            proof_with! {
                Ghost(|step: int, st: (i64, Tracked<SpBatchProgress<'a, T, S>>)| {
                    &&& same_batch_origin(init_progress_ghost, st.1@)
                    &&& sp_batch_valid(self, chunk.slot_values(), step, st.0, st.1@)
                })
            }
            drain.take_batch(count, init_state, publish)
        };
        proof_decl! {
            let tracked (SpBatchState {
                shared: _, registry: _, writer: mut done_writer, wmeta: done_wmeta,
                instance: _, role: done_role, receipts: batch_receipts,
                base_writer: _, base_wmeta: _, base_instance: _, base_role: _, base_view: _,
                input: _, cursor: _, count: _,
            }, mut done_view) = _done_state.get();
            let ghost done_batch_view = done_view@;
            all_receipts.tracked_union_prefer_right(batch_receipts);
            let ghost _tail_write;
        }
        // SAFETY: All `count` slots in `[iter_end, iter_end + count)` were just published with Release.
        unsafe {
            proof_with! {
                Tracked(shared), Tracked(&mut done_writer), Tracked(&mut done_view), Ghost(count as nat)
                => Ghost(_tail_write)
            }
            self.tail_word()
                .sp_publish_spsc_tail::<S::Record, S::Vacancy, S::MarkerWord>(position);
        }
        proof_decl! {
            let ghost after_tail = done_view@;
            ThreadView::contains_trans(after_tail, done_batch_view, base_view);
            ThreadView::contains_trans(after_tail, base_view, after_room);
            ThreadView::contains_trans(after_tail, after_room, iter_before);
            ThreadView::contains_trans(after_tail, iter_before, before);
            ThreadView::contains_trans(after_tail, base_view, done_role.required_view());
            let tracked next_cursor = if !self.configuration().bounded_mode() {
                let tracked (share, tail_word, Ghost(tail_stamp), Ghost(seen)) =
                    share_and_tail.tracked_unwrap();
                let tracked (next_word, Ghost(next_stamp), waiting, marker, active, instance, take) =
                    cursor_rest.tracked_unwrap();
                let tracked wmeta = done_wmeta.tracked_unwrap();
                ThreadView::contains_trans(after_tail, after_room, seen);
                ThreadView::contains_trans(after_tail, done_batch_view, base_writer.seen);
                ThreadView::contains_trans(after_tail, base_writer.seen, wmeta@.life_key.initial);
                Some(ProducerCursor {
                    share, tail_word, tail_stamp, next_word, next_stamp, waiting,
                    marker, active, wmeta, instance, take, seen,
                })
            } else {
                ThreadView::contains_trans(after_tail, base_view, self.bounded_meta_opt().unwrap().initial);
                None
            };
            assert forall |i: int| #[trigger] all_receipts.contains_key(i)
                <==> 0 <= i < drain.cursor() as int by {};
            assert forall |i: int| 0 <= i < drain.cursor() as int implies {
                let enq = #[trigger] all_receipts[i];
                &&& enq.registry() == self.spsc_registry_id()
                &&& enq.record().ticket == orig_end + i
                &&& S::item(enq.record().payload) == incoming[i]
                &&& done_view@.contains(enq.record().message.message)
            } by {
                if i < iter_cursor {
                    assert(!batch_receipts.contains_key(i));
                    ThreadView::contains_trans(after_tail, iter_before, all_receipts[i].record().message.message);
                } else {
                    assert(batch_receipts.contains_key(i));
                    ThreadView::contains_trans(after_tail, done_batch_view, batch_receipts[i].record().message.message);
                }
            };
            let tracked next_state = (SpFillContext {
                refusal: None,
                shared, registry, writer: done_writer, entry,
                role: done_role, receipts: all_receipts,
                orig_writer_id, orig_end, orig_initial, orig_park_token, orig_role, before, incoming,
            }, next_cursor, done_view);
        }
        (true, verus_exec_expr! { Tracked(next_state) })
    }

    /// Moves the available prefix and leaves any unaccepted suffix in order.
    ///
    /// # Safety
    ///
    /// As for [`sp_offer`](Self::sp_offer).
    #[inline]
    #[verus_spec(taken =>
        with Tracked(state): Tracked<WriterState>,
            Tracked(role): Tracked<RoleRight>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<WriterState>, Tracked<RoleRight>, Tracked<Map<int, SpscEnqueued<S>>>, Tracked<Option<SpscRefusal>>,
            )
        requires
            self.spsc_attached(),
            state.valid(),
            state.writer().id() == self.spsc_writer_id(),
            state.head() == self.head_counter().loc(),
            role.matches(&self.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(state.required_view()),
        ensures
            self.bounded_capacity().is_some() ==> state.writer()@.floor.position <= out.0@.writer()@.floor.position,
            out.3@ matches Some(sample) ==> sample.observed.1.position == out.0@.writer()@.floor.position,
            out.3@.is_some() == (taken < old(items)@.len()),
            out.3@ matches Some(sample) ==> sample.full(
                self.head_counter().loc(), 2 * out.0@.writer()@.end, self.bounded_capacity(), old(view)@, final(view)@,
            ),
            out.0@.valid(),
            out.0@.writer().id() == state.writer().id(),
            out.0@.head() == state.head(),
            out.0@.startup() == state.startup(),
            out.1@ == role,
            final(view)@.contains(old(view)@),
            final(view)@.contains(out.0@.required_view()),
            final(view)@.contains(role.required_view()),
            taken <= old(items)@.len(),
            final(items)@ == old(items)@.skip(taken as int),
            allocated_capacity(*final(items)) == allocated_capacity(*old(items)),
            self.bounded_capacity().is_none() ==> taken == old(items)@.len(),
            out.0@.writer()@.end == state.writer()@.end + taken as int,
            forall |i: int| #[trigger] out.2@.contains_key(i) <==> 0 <= i < taken as int,
            forall |i: int| 0 <= i < taken as int && i < old(items)@.len() ==> {
                let enq = #[trigger] out.2@[i];
                &&& enq.registry() == self.spsc_registry_id()
                &&& enq.record().ticket == state.writer()@.end + i
                &&& S::item(enq.record().payload) == old(items)@[i]
                &&& final(view)@.contains(enq.record().message.message)
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            proof_decl! {
                assert(items@ =~= items@.skip(0));
                let tracked empty_map = Map::tracked_empty();
            }
            return {
                proof_with! { |= (Tracked(state), Tracked(role), Tracked(empty_map), Tracked(None)) }
                0
            };
        }
        proof_decl! {
            let ghost before = view@;
            let ghost startup = state.startup();
            let ghost orig_writer_id = state.writer().id();
            let ghost orig_end = state.writer()@.end;
            let ghost orig_initial = state.writer()@.initial;
            let ghost orig_park_token = state.writer()@.park_token;
            let ghost orig_role = role;
            let ghost incoming = items@;
            let tracked auth_credit = create_open_invariant_credit();
            self.authenticate_spsc_writer(&state, auth_credit);
            let tracked (shared, registry) = self.borrow_spsc_invariant();
            let tracked (writer, entry, mut park_token_opt) = state.into_parts_with_cursor();
            let tracked cursor_opt: Option<ProducerCursor<T, S>> = if !self.configuration().bounded_mode() {
                let tracked proto = self.borrow_growing_protocol();
                let tracked mut tok = park_token_opt.tracked_take();
                let ghost parked_v = tok@.unwrap().0;
                ThreadView::join_contains(writer@.seen, startup);
                ThreadView::join_contains(writer@.seen.join(startup), parked_v);
                ThreadView::contains_trans(before, state.required_view(), parked_v);
                ThreadView::contains_trans(before, state.required_view(), writer@.seen);
                let tracked unpark_credit = create_open_invariant_credit();
                let tracked c = unpark_cursor(&proto.cursor_park, &mut tok, *view, unpark_credit);
                let tracked cur_auth_credit = create_open_invariant_credit();
                self.authenticate_growing_cursor(&writer, &c.wmeta, cur_auth_credit);
                park_token_opt = Some(tok);
                Some(c)
            } else {
                ThreadView::join_contains(writer@.seen, startup);
                ThreadView::contains_trans(before, state.required_view(), writer@.seen);
                ThreadView::contains_trans(before, state.required_view(), startup);
                None
            };
            let tracked init_fill = (SpFillContext {
                refusal: None,
                shared, registry, writer, entry, role,
                receipts: Map::tracked_empty(),
                orig_writer_id, orig_end, orig_initial, orig_park_token, orig_role, before, incoming,
            }, cursor_opt, *view);
            let ghost init_fill_ghost = init_fill;
        }
        let mut drain = VecPrefixDrain::new(items);
        proof_decl! { let ghost orig_restored = drain.restored(); }
        let mut _fill_state = verus_exec_expr! { Tracked(init_fill) };
        verus_exec_expr! {
            while drain.remaining() > 0
                invariant_except_break
                    drain.restored() == orig_restored,
                    same_fill_origin(init_fill_ghost, _fill_state@),
                    self.configuration().bounded_mode() ==>
                        init_fill_ghost.0.writer@.floor.position <= _fill_state@.0.writer@.floor.position,
                    sp_fill_state_valid(self, &drain, _fill_state@),
                    _fill_state@.0.refusal.is_none(),
                ensures
                    drain.restored() == orig_restored,
                    same_fill_origin(init_fill_ghost, _fill_state@),
                    self.configuration().bounded_mode() ==>
                        init_fill_ghost.0.writer@.floor.position <= _fill_state@.0.writer@.floor.position,
                    sp_fill_state_valid(self, &drain, _fill_state@),
                    _fill_state@.0.refusal.is_some() == (drain.pending().len() > 0),
                    !self.configuration().bounded_mode() ==> drain.pending().len() == 0,
                decreases drain.pending().len(),
            {
                // SAFETY: The sole producer owns the active SPSC state for this batch.
                let (progressed, next_fill) = unsafe {
                    self.sp_fill_batch(&mut drain, _fill_state)
                };
                _fill_state = next_fill;
                if !progressed {
                    break;
                }
            }
        }
        proof! { drain.locate_prefix(); }
        let taken = drain.taken();
        drain.close();
        proof_decl! {
            let tracked (SpFillContext {
                shared: _, registry: _, writer, entry,
                role, receipts: all_receipts, refusal,
                orig_writer_id: _, orig_end: _, orig_initial: _, orig_park_token: _,
                orig_role: _, before: _, incoming: _,
            }, mut cursor_opt, loop_view) = _fill_state.get();
            *view = loop_view;
            let ghost after_loop = view@;
            ThreadView::contains_trans(after_loop, before, startup);
            ThreadView::contains_trans(after_loop, before, role.required_view());
            let tracked next_state = if !self.configuration().bounded_mode() {
                let tracked proto = self.borrow_growing_protocol();
                let tracked c = cursor_opt.tracked_take();
                let tracked mut tok = park_token_opt.tracked_take();
                let tracked park_credit = create_open_invariant_credit();
                park_cursor(&proto.cursor_park, &mut tok, c, entry, view, park_credit);
                let ghost parked_v = view@;
                ThreadView::contains_trans(parked_v, after_loop, writer@.seen);
                ThreadView::contains_trans(parked_v, after_loop, startup);
                ThreadView::contains_trans(parked_v, after_loop, role.required_view());
                let tracked ws = WriterState::new_with_cursor(writer, entry, startup, tok);
                let tracked req = view.weaken(ws.writer()@.seen).join(view.weaken(startup)).join(view.weaken(parked_v));
                *view = view.join(req);
                ThreadView::contains_trans(view@, parked_v, before);
                ThreadView::contains_trans(view@, parked_v, role.required_view());
                assert forall |i: int| 0 <= i < taken as int implies
                    view@.contains((#[trigger] all_receipts[i]).record().message.message) by {
                    ThreadView::contains_trans(parked_v, after_loop, all_receipts[i].record().message.message);
                    ThreadView::contains_trans(view@, parked_v, all_receipts[i].record().message.message);
                };
                ws
            } else {
                let tracked ws = WriterState::new(writer, entry, startup);
                let tracked req = view.weaken(ws.writer()@.seen).join(view.weaken(startup));
                *view = view.join(req);
                ThreadView::contains_trans(view@, after_loop, before);
                ThreadView::contains_trans(view@, after_loop, role.required_view());
                assert forall |i: int| 0 <= i < taken as int implies
                    view@.contains((#[trigger] all_receipts[i]).record().message.message) by {
                    ThreadView::contains_trans(view@, after_loop, all_receipts[i].record().message.message);
                };
                ws
            };
        }
        proof! {
            if let Some(sample) = &refusal {
                ThreadView::contains_trans(view@, after_loop, sample.observed.1.seen);
            }
        }
        proof_with! { |= (Tracked(next_state), Tracked(role), Tracked(all_receipts), Tracked(refusal)) }
        taken
    }
}
