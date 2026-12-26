// verus: proven
//! The cold consumer transition between two live chunk allocations.

#[cfg(verus_keep_ghost)]
use super::HeadChunkPointsTo;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::consumer_cursor::ConsumerCursor;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::{GrowingHandoffExtra, GrowingSpscProtocol};
use super::{Chunk, Core, SlotStorage};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::SpscLinkObserved;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::SpscReaderToken;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{
    LinkHandoff, LinkPublication, LinkPublicationParts, StagedShare, StagedSuccessor, acquired_link,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{live_accepts, vacant_chunk};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::head_cover::{
    head_append_keeps_from_link, head_covered,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    EntryRight, HeadCursor, HeadRight, MpTailHistory, ResizeClaim,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::{self, Released};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::consumer::growing_take_handoff_meta;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::handoff::{close_handoff_table, open_handoff_table};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{HandoffMeta, spsc_growing, spsc_into_growing};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, store_relaxed, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::{ptr, sync::atomic::Ordering};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

#[cfg(verus_keep_ghost)]
mod receipts;
#[cfg(verus_keep_ghost)]
use self::receipts::{HandoffEvents, returned_predecessor, successor_entry_completed, witnesses};

verus! {
broadcast use group_thread_view_axioms;

/// Atomically withdraws `old_gen`'s handoff entry from `proto.handoff` (ns 20 outer) and clears
/// `pending_handoff` inside `proto.shared` (ns 3 inner), restoring `reader@.loan_floor` tag to `0`.
#[allow(clippy::type_complexity, reason = "proof-only nested handoff withdrawal")]
proof fn withdraw_growing_handoff<T, S: SlotStorage<T>>(
    tracked proto: &GrowingSpscProtocol<T, S>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut SpscReaderToken<S>,
    old_gen: nat,
    meta: HandoffMeta<S::Record, S::Vacancy, S::MarkerWord>,
    tracked handoff_credit: OpenInvariantCredit,
    tracked shared_credit: OpenInvariantCredit,
) -> (tracked out: (
    GrowingHandoffExtra<T, S>,
    LinkPublicationParts<Chunk<T, S>, S::MarkerWord>,
    Released<Frac<ChunkLease<T, S>>>,
))
    requires
        !proto.shared.is_bounded(),
        proto.handoff.namespace() != proto.shared.namespace(),
        proto.handoff.constant().meta_loc == proto.shared.growing_key().handoff_meta,
        old(reader).id() == proto.shared.growing_key().reader,
        old(rmeta).id() == proto.shared.growing_key().reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 1,
        old(rmeta)@.pending_handoff == Some((old_gen, meta)),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((0nat, old(reader)@.seen)), ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (crate::queues::verus::growing_spsc::GrowingReaderMeta {
            pending_handoff: None, ..old(rmeta)@
        }),
        (proto.handoff.constant().entry_valid)(old_gen, meta, out.0, out.1, out.2),
    opens_invariants [proto.handoff.namespace(), proto.shared.namespace()]
{
    let ghost skey = proto.shared.spsc_key();
    let ghost gkey = proto.shared.growing_key();
    let tracked mut taken_opt: Option<((GrowingHandoffExtra<T, S>, LinkPublicationParts<Chunk<T, S>, S::MarkerWord>), Released<Frac<ChunkLease<T, S>>>)> = None;
    open_atomic_invariant_in_proof!(handoff_credit => proto.handoff.inner() => hstate => {
        let tracked (mut meta_auth, mut entries) = open_handoff_table(proto.handoff.constant(), hstate);
        open_atomic_invariant_in_proof!(shared_credit => proto.shared.objective().inner() => spsc => {
            let tracked parts = spsc_into_growing(spsc, skey);
            let tracked next = growing_take_handoff_meta(
                gkey, parts, reader, rmeta, &mut meta_auth, old_gen, meta,
            );
            spsc = spsc_growing(gkey, next);
        });
        assert(entries.contains_key(old_gen));
        let tracked entry = entries.tracked_remove(old_gen);
        assert(entries.dom() =~= meta_auth@.dom());
        taken_opt = Some(entry);
        hstate = close_handoff_table(proto.handoff.constant(), meta_auth, entries);
    });
    let tracked ((extra, pub_parts), old_released) = taken_opt.tracked_unwrap();
    (extra, pub_parts, old_released)
}
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Follows the current head chunk's LINK and retires that chunk.
    ///
    /// # Safety
    ///
    /// The sole consumer owns the current cursor and predecessor, whose slot at `head` has
    /// acquired LINK. The caller must establish vacancy for every other predecessor slot and
    /// that all tagged payload cells are uninitialized. Every earlier access must be ordered
    /// before retirement, and shared references to the predecessor must end before recycling.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns allocation and atomic receipts"
    )]
    #[verus_spec(
        with Tracked(predecessor): Tracked<ChunkLease<T, S>>,
            Tracked(tag): Tracked<AtomicPointsTo<S::MarkerWord>>,
            Tracked(next_word): Tracked<AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(rest): Tracked<S::Initialization>, Tracked(cell): Tracked<S::LinkCell>,
            Tracked(own_entry): Tracked<EntryRight>,
            Tracked(staged): Tracked<StagedSuccessor<T, S>>,
            Tracked(link): Tracked<LinkHandoff<Chunk<T, S>>>,
            Tracked(publication): Tracked<&LinkPublication<Chunk<T, S>, S::MarkerWord>>,
            Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<T, S>>>,
            Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
            Tracked(entry): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>, Tracked(return_side): Tracked<&mut SideRight>
            -> handoff: (Tracked<ChunkLease<T, S>>, Ghost<HandoffEvents<Chunk<T, S>>>,
                Ghost<Option<(int, CellLease<Chunk<T, S>>)>>, Tracked<Option<Dropped<Box<Chunk<T, S>>>>>)
        requires self.growing_handoff_ready(chunk_ptr, head, predecessor, tag, next_word, rest, cell,
            own_entry, staged, link, *publication, *old(pointer), *old(right), *old(cursor),
            *old(entry), old(view)@, *ring, *old(return_side)),
        ensures
            handoff.0@ == staged.custody(), handoff.0@.binds(*final(pointer).value()),
            final(pointer).id() == self.head_chunk_id(),
            final(right).valid(), final(cursor).at(head), final(cursor).current_for(*final(right)),
            final(cursor).position().logical() == old(cursor).position().logical(),
            final(right).word().loc() == self.head_counter().loc(),
            final(right).positions() == old(right).positions().insert(handoff.1@.head.timestamp, old(entry).start()),
            handoff.1@.head.order == Ordering::Release, final(right).tip() == handoff.1@.head.timestamp,
            handoff.1@.boundary.floor().matches(*final(right)),
            handoff.1@.boundary.floor().stamp == handoff.1@.head.timestamp,
            handoff.1@.boundary.activation() == old(entry).activation(),
            store_release(old(right).word(), final(right).word(), handoff.1@.after_reset,
                handoff.1@.boundary.floor().seen, head, handoff.1@.head.timestamp, handoff.1@.head.message_view),
            handoff.1@.head.message_view.contains(publication.receipt().message_view),
            successor_entry_completed(*old(entry), *final(entry), handoff.1@.boundary,
                handoff.1@.entry, handoff.1@.after_entry, final(view)@),
            handoff.1@.followed.before() == old(view)@,
            handoff.1@.followed.matches(next_word), handoff.1@.followed.followed_link(publication),
            handoff.1@.followed.write().cell.lease == handoff.0@.allocation_identity(),
            handoff.1@.tag_clear.order == Ordering::Relaxed,
            link.receipt().timestamp < handoff.1@.tag_clear.timestamp,
            handoff.1@.reset.order == Ordering::Relaxed,
            exists|tag_after: AtomicPointsTo<S::MarkerWord>, next_after: AtomicPointsTo<*mut Chunk<T, S>>,
                full: S::Initialization, mp: bool| #![trigger witnesses(tag_after, next_after, full, mp)] {
                &&& witnesses(tag_after, next_after, full, mp)
                &&& store_relaxed(tag, tag_after, handoff.1@.followed.after(), handoff.1@.before_reset,
                    S::link_vacancy(), handoff.1@.tag_clear.timestamp, handoff.1@.tag_clear.message_view)
                &&& tag_after.loc() == tag.loc()
                &&& tag_after.hist().get_value(handoff.1@.tag_clear.timestamp) == Some(S::link_vacancy())
                &&& sees_latest(tag_after, final(view)@, handoff.1@.tag_clear.timestamp)
                &&& store_relaxed(next_word, next_after, handoff.1@.before_reset, handoff.1@.after_reset,
                    ptr::null_mut::<Chunk<T, S>>(), handoff.1@.reset.timestamp, handoff.1@.reset.message_view)
                &&& next_after.loc() == next_word.loc()
                &&& next_after.hist().get_value(handoff.1@.reset.timestamp) == Some(ptr::null_mut::<Chunk<T, S>>())
                &&& sees_latest(next_after, final(view)@, handoff.1@.reset.timestamp)
                &&& handoff.2@ matches Some((_, lease)) ==> {
                    &&& ring.constant().accepts
                        == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& S::slots_vacant(predecessor.chunk_value().slot_values(), full)
                    &&& lease.lease.value().recycle_ready_for(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& lease.lease.value().holds_vacancy((full, next_after, Ghost(handoff.1@.reset.timestamp), own_entry))
                }
            },
            returned_predecessor(*ring, self.growing_recycler().max_spec(), predecessor.chunk_value(),
                *old(return_side), *final(return_side), handoff.2@, final(view)@),
            handoff.3@.is_some() == handoff.2@.is_none(),
            handoff.3@ matches Some(item) ==> {
                &&& item.value().installed_on(&predecessor.chunk_value())
                &&& item.value().same_cells(&predecessor.chunk_value())
                &&& exists|mp: bool| {
                    &&& ring.constant().accepts
                        == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                    &&& #[trigger] item.value().recycle_ready_for(mp, self.ring_layout().slots(), self.head_counter().loc())
                }
            },
            final(view)@.contains(handoff.0@.initialized_at()), final(view)@.contains(old(view)@),

        opens_invariants any
    )]
    #[allow(
        dead_code,
        reason = "legacy growing handoff retained for unit proof clients"
    )]
    pub(in crate::queues) unsafe fn sc_advance_chunk(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
        head: i64,
    ) {
        proof_decl! {
            self.expose_growing_recycler();
            let tracked mut tag_value = tag;
            let tracked mut next_word = next_word;
            let ghost before = view@;
            let ghost mp = choose|mp: bool| ring.constant().accepts
                == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
                && (mp ==> own_entry.initial_entered());
            let ghost activation = staged.write().activation;
            publication.expose_record(tag_value);
            let tracked tag = &mut tag_value;
            let tracked successor;
            let tracked followed;
            let ghost tag_clear;
            let ghost reset;
            let ghost follow_receipt;
            let ghost before_reset;
            let ghost after_reset;
        }
        let next = {
            // SAFETY: The matched, initialized predecessor is owned through the last clear.
            let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
            let next = {
                proof_with! { Tracked(&next_word), Tracked(view), Tracked(staged), Tracked(link),
                Ghost(activation) => (Tracked(successor), Tracked(followed)) }
                chunk.successor().follow()
            };
            proof_decl! {
                follow_receipt = followed;
                tag.get_timestamp_monotonic(view@, before);
            }
            // SAFETY: The selected slot belongs to this Core's exact current allocation.
            let slot = unsafe { self.slot_at(chunk, head) };
            let _clear = verus_exec_expr! { unsafe {
                slot.clear_followed_link(Tracked(tag), Tracked(view), Ghost(followed.link_receipt()))
            } };
            proof_decl! {
                tag_clear = _clear@;
                before_reset = view@;
                assert(before_reset.contains(follow_receipt.after()));
            }
            {
                proof_with! { Tracked(&mut next_word), Tracked(view), Tracked(followed) => Ghost(reset) }
                chunk.successor().clear();
            }
            proof_decl! { after_reset = view@; }
            next
        };
        proof_decl! {
            ThreadView::contains_trans(after_reset, before_reset, follow_receipt.after());
            ThreadView::contains_trans(after_reset, follow_receipt.after(), before);
            right.word().get_timestamp_monotonic(after_reset, before);
            let tracked boundary;
            let ghost head_write;
            let ghost entry_write;
            let ghost transfer;
            let tracked dropped;
        }
        // SAFETY: The sole consumer installs the live successor before publishing its boundary.
        unsafe {
            proof_with! { Tracked(pointer), Tracked(right), Tracked(cursor), Tracked(&*entry),
            Tracked(view), Tracked(&successor), Ghost(follow_receipt) => (Tracked(boundary), Ghost(head_write)) }
            padded_get(&self.consumer).advance_chunk_boundary(next, head);
        }
        proof_decl! {
            let ghost head_view = view@;
            let ghost boundary_receipt = boundary;
            ThreadView::contains_trans(head_write.message_view, follow_receipt.after(), before);
            ThreadView::contains_trans(head_write.message_view, before, publication.receipt().message_view);
        }
        // SAFETY: The successor is installed in the exact cursor owned by this consumer.
        unsafe {
            proof_with! { Tracked(&*pointer), Tracked(&successor), Tracked(entry), Tracked(view),
            Tracked(boundary) => Ghost(entry_write) }
            padded_get(&self.consumer).publish_successor_entry(next);
        }
        proof_decl! {
            let ghost before_return = view@;
            ThreadView::contains_trans(before_return, head_view, after_reset);
            ThreadView::contains_trans(before_return, after_reset, before);
            assert(before_return.contains(after_reset));
            next_word.get_timestamp_monotonic(before_return, after_reset);
            tag.get_timestamp_monotonic(before_return, before_reset);
            own_entry.word().get_timestamp_monotonic(before_return, before);
            let ghost index = self.slot_index(head) as usize;
            assert(sees_latest(tag_value, before_return, tag_clear.timestamp));
            assert(sees_latest(next_word, before_return, reset.timestamp));
            let ghost tag_after = tag_value;
            let ghost next_after = next_word;
            let tracked now = *view;
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            assert(now@.contains(S::vacancy_view(rest)));
            let tracked full = S::complete_vacancy(predecessor.chunk_value().slot_values(), rest,
                index, cell, tag_value, tag_clear.timestamp, now);
            let ghost full_value = full;
            let tracked vacancy = (full, next_word, Ghost(reset.timestamp), own_entry);
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            ThreadView::contains_trans(before_return, before, own_entry.reset_seen());
            assert(vacant_chunk(predecessor.chunk_value(), vacancy, before_return));
        }
        // SAFETY: No reference to the detached predecessor survives into the recycler.
        unsafe {
            proof_with! { Tracked(predecessor), Tracked(vacancy), Tracked(ring), Tracked(return_side),
            Tracked(view), Ghost(mp), Ghost(self.ring_layout().slots()), Ghost(self.head_counter().loc()) => (Ghost(transfer), Tracked(dropped)) }
            padded_get(&self.shared).pool.return_retired(chunk_ptr);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_return, after_reset);
            ThreadView::contains_trans(view@, before_return, before);
            tag_after.get_timestamp_monotonic(view@, before_return);
            next_after.get_timestamp_monotonic(view@, before_return);
            assert(witnesses(tag_after, next_after, full_value, mp));
        }
        proof_with! { |= (Tracked(successor), Ghost(HandoffEvents {
            followed: follow_receipt, tag_clear, before_reset, reset, after_reset,
            boundary: boundary_receipt, head: head_write, entry: entry_write, after_entry: before_return,
        }), Ghost(transfer), Tracked(dropped)) }
        ()
    }

    /// Follows the growing SPSC head chunk's `LINK`, commits the chunk boundary, announces
    /// consumer entry on the successor, and retires the predecessor to the recycler.
    ///
    /// # Safety
    ///
    /// The sole consumer owns the current growing cursor and just acquired `LINK` at `head`.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the successor ConsumerCursor"
    )]
    #[verus_spec(
        with Tracked(proto): Tracked<&GrowingSpscProtocol<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(cursor): Tracked<ConsumerCursor<T, S>>,
            Tracked(obs): Tracked<SpscLinkObserved<S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> next_cursor: Tracked<ConsumerCursor<T, S>>
        requires
            proto.matches_core(self),
            old(reader).id() == proto.reader_id,
            cursor.head_chunk.id() == self.head_chunk_id(),
            *cursor.head_chunk.value() == chunk_ptr,
            cursor.share.frac() == (1 as real) / (2 as real),
            cursor.share.id() == obs.meta.old_share_id,
            cursor.share.resource().binds(chunk_ptr),
            cursor.share.resource().chunk_value().terminal_empty(),
            cursor.share.resource().chunk_value().recycle_view().is_none(),
            cursor.share.resource().chunk_value().slot_values().len() == self.ring_layout().slots(),
            cursor.marker@.namespace() == proto.consumer_park.constant().entry_ns,
            cursor.marker@.constant().head == self.head_counter().loc(),
            cursor.marker@.constant().claim == obs.meta.old_marker_claim,
            cursor.marker@.constant().activation.0 == cursor.share.resource().chunk_value().entry_location(),
            cursor.entry_seen.of(cursor.marker@),
            cursor.give.id() == proto.ring.constant().tail_owner,
            !cursor.give@.pending,
            cursor.rmeta.id() == proto.reader_meta_id,
            old(view)@.contains(cursor.seen),
            cursor.seen.contains(cursor.share.resource().initialized_at()),
            cursor.seen.contains(cursor.give@.view),
            cursor.seen.contains(cursor.entry_seen@),
            obs.valid_for::<T>(
                &proto.shared,
                cursor.share.resource().chunk_value().slot_values(),
                old(reader)@.ticket,
                obs.old_gen,
                obs.meta.old_share_id,
                obs.meta.old_marker_claim,
                *old(reader),
                cursor.rmeta,
                old(view)@,
            ),
            old(reader)@.published <= old(reader)@.ticket,
            represents(head, 2 * old(reader)@.ticket),
            self.slot_index(head) == obs.old_idx as int,
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress {
                published: old(reader)@.ticket,
                loan_floor: Some((0nat, old(reader)@.seen)),
                seen: final(reader)@.seen,
                ..old(reader)@
            }),
            final(view)@.contains(final(reader)@.seen),
            next_cursor@.valid_for(proto.consumer_park.constant(), final(view)@),
            next_cursor@.rmeta@.generation == obs.old_gen + 1,
            next_cursor@.rmeta@.life_key.first == old(reader)@.ticket,
            next_cursor@.rmeta@.pending_handoff.is_none(),
            next_cursor@.rmeta@.taken_vacancy.is_none(),
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_advance_chunk_spsc(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
        head: i64,
    ) {
        proof_decl! {
            self.expose_growing_recycler();
            let ghost before = view@;
            let ghost slots_len = self.ring_layout().slots();
            let ghost head_loc = self.head_counter().loc();
            let ghost old_ticket = reader@.ticket;
            let tracked ConsumerCursor {
                mut head_chunk,
                mut share,
                marker: old_marker,
                entry_seen: old_entry_seen,
                mut rmeta,
                instance: _old_inst,
                mut give,
                seen: old_cursor_seen,
            } = cursor;
            let ghost old_slots = share.resource().chunk_value().slot_values();
            let tracked handoff_credit = create_open_invariant_credit();
            let tracked shared_credit = create_open_invariant_credit();
            let tracked (extra, pub_parts, old_released) = withdraw_growing_handoff(
                proto, reader, &mut rmeta, obs.old_gen, obs.meta, handoff_credit, shared_credit,
            );
            let tracked ((staged_parts, mut next_word), ((rel_claim_at, link_vac), next_meta_at)) = extra;
            let tracked staged = StagedShare::<T, S>::unpack(staged_parts);
            let tracked publication = LinkPublication::unpack(pub_parts);
            ThreadView::contains_trans(before, obs.handoff.link_view, old_released.0.thread_view());
            ThreadView::contains_trans(before, obs.handoff.link_view, rel_claim_at.thread_view());
            ThreadView::contains_trans(before, obs.handoff.link_view, next_meta_at.thread_view());
            ThreadView::contains_trans(before, obs.handoff.link_view, staged.write().cell.stored_at());
            let tracked old_prod_share = loan::receive(old_released, *view);
            share.combine(old_prod_share);
            let tracked (predecessor, _) = share.take_resource();
            let tracked rel_claim = rel_claim_at.into_inner(*view);
            rel_claim.of_from_id(old_marker@);
            let tracked (next_marker, (mut next_entry_seen, next_inst)) = next_meta_at.into_inner(*view);
            let tracked (rest, cell, mut tag) = S::spsc_handoff_to_retirement(
                old_slots, obs.old_idx, obs.handoff, link_vac, *view,
            );
            assert(tag.hist().get(obs.meta.link_stamp) == Some((obs.meta.link_word, obs.meta.link_view)));
            publication.prove_recorded_by(tag);
            let tracked link = acquired_link(
                &publication, tag, obs.meta.link_word, obs.before, obs.after, obs.load,
            ).tracked_unwrap();
            S::spsc_word_axioms(old_slots);
            assert(S::is_link(obs.meta.link_word));
            let tracked next_share;
            let tracked followed;
            let ghost tag_clear;
            let ghost reset;
            let ghost follow_receipt;
            let ghost before_reset;
            let ghost after_reset;
            ThreadView::contains_trans(before, old_cursor_seen, predecessor.initialized_at());
            ThreadView::contains_trans(before, old_cursor_seen, give@.view);
            ThreadView::contains_trans(before, old_cursor_seen, old_entry_seen@);
        }
        let next = {
            // SAFETY: The matched, initialized predecessor is exclusively owned through the last clear.
            let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
            let next = {
                proof_with! { Tracked(&next_word), Tracked(&mut *view), Tracked(staged), Tracked(link)
                => (Tracked(next_share), Tracked(followed)) }
                chunk.successor().follow_share()
            };
            proof_decl! {
                follow_receipt = followed;
                tag.get_timestamp_monotonic(view@, before);
                assert(sees_latest(tag, view@, followed.link_receipt().timestamp));
            }
            // SAFETY: The selected slot belongs to this Core's exact current allocation.
            let slot = unsafe { self.slot_at(chunk, head) };
            let _clear = verus_exec_expr! { unsafe {
                slot.clear_followed_link(Tracked(&mut tag), Tracked(&mut *view), Ghost(followed.link_receipt()))
            } };
            proof_decl! {
                tag_clear = _clear@;
                before_reset = view@;
                assert(before_reset.contains(follow_receipt.after()));
            }
            {
                proof_with! { Tracked(&mut next_word), Tracked(&mut *view), Tracked(followed) => Ghost(reset) }
                chunk.successor().clear();
            }
            proof_decl! { after_reset = view@; }
            next
        };
        proof_decl! {
            ThreadView::contains_trans(after_reset, before_reset, follow_receipt.after());
            ThreadView::contains_trans(after_reset, follow_receipt.after(), before);
            ThreadView::contains_trans(after_reset, before, reader@.seen);
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = Some(rmeta);
            let tracked boundary_opt;
            let ghost head_info;
            let ghost next_activation = next_marker@.constant().activation;
        }
        // SAFETY: The sole consumer installs the live successor in its cursor before publishing its boundary.
        unsafe {
            proof_with! { Tracked(&mut head_chunk) }
            padded_get(&self.consumer).write_chunk(next);
        }
        // SAFETY: All slots strictly before `head` in the predecessor are retired.
        unsafe {
            proof_with! {
                Tracked(&proto.shared), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                Tracked(&mut *view), Ghost(old_ticket), Ghost(Some(next_activation))
                => (Tracked(boundary_opt), Ghost(head_info))
            }
            self.head_word()
                .sc_commit_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>(head);
        }
        proof_decl! {
            let ghost head_view = view@;
            let tracked rmeta_after = rmeta_opt.tracked_unwrap();
            let tracked boundary = boundary_opt.tracked_unwrap();
            ThreadView::contains_trans(head_view, after_reset, before);
            ThreadView::contains_trans(head_view, before, obs.handoff.link_view);
            ThreadView::contains_trans(head_view, obs.handoff.link_view, next_entry_seen@);
            ThreadView::contains_trans(head_view, obs.handoff.link_view, next_marker@.constant().bound_reset_seen());
            ThreadView::contains_trans(head_view, after_reset, follow_receipt.after());
            ThreadView::contains_trans(head_view, follow_receipt.after(), next_share.resource().initialized_at());
        }
        // SAFETY: The successor is live and installed in the sole consumer's head cursor.
        let next_chunk = verus_exec_expr! { unsafe { borrow_raw(next, Tracked(next_share.borrow()), Tracked(&*view)) } };
        {
            proof_with! {
                Tracked(next_marker.borrow()), Tracked(&mut next_entry_seen), Tracked(&proto.shared),
                Tracked(&rmeta_after), Tracked(boundary), Tracked(&mut *view)
            }
            next_chunk
                .entry_marker()
                .publish_in_spsc::<S::Record, S::Vacancy, S::MarkerWord>();
        }
        proof_decl! {
            let ghost before_return = view@;
            ThreadView::contains_trans(before_return, head_view, after_reset);
            ThreadView::contains_trans(before_return, after_reset, before);
            ThreadView::contains_trans(before_return, before, old_entry_seen@);
            ThreadView::contains_trans(before_return, before, give@.view);
            let tracked retire_credit = create_open_invariant_credit();
            let tracked own_entry = entry_markers::retire(
                old_marker.borrow(), rel_claim, old_entry_seen, before_return, retire_credit,
            );
            next_word.get_timestamp_monotonic(before_return, after_reset);
            tag.get_timestamp_monotonic(before_return, before_reset);
            assert(sees_latest(tag, before_return, tag_clear.timestamp));
            assert(sees_latest(next_word, before_return, reset.timestamp));
            let tracked now = *view;
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            let tracked full = S::complete_vacancy(
                old_slots, rest, obs.old_idx, cell, tag, tag_clear.timestamp, now,
            );
            let tracked vacancy = (full, next_word, Ghost(reset.timestamp), own_entry);
            assert(vacant_chunk(predecessor.chunk_value(), vacancy, before_return));
            let ghost transfer;
            let tracked dropped;
        }
        // SAFETY: No reference to the detached predecessor survives into the recycler.
        unsafe {
            proof_with! {
                Tracked(predecessor), Tracked(vacancy), Tracked(&proto.ring), Tracked(&mut give),
                Tracked(&mut *view), Ghost(false), Ghost(slots_len), Ghost(head_loc)
                => (Ghost(transfer), Tracked(dropped))
            }
            padded_get(&self.shared).pool.return_retired(chunk_ptr);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, before_return, head_view);
            ThreadView::contains_trans(view@, head_view, after_reset);
            ThreadView::contains_trans(view@, after_reset, before);
            ThreadView::contains_trans(view@, head_view, next_share.resource().initialized_at());
            ThreadView::contains_trans(view@, before_return, next_entry_seen@);
            ThreadView::contains_trans(view@, head_view, next_marker@.constant().bound_reset_seen());
            ThreadView::contains_trans(view@, before, rmeta_after@.life_key.initial);
            ThreadView::contains_trans(view@, before_return, reader@.seen);
            ThreadView::contains_refl(view@);
            assert(rmeta_after@.generation == obs.old_gen + 1);
            assert(rmeta_after@.generation != 0);
            assert(!next_marker@.constant().bound_initial_entered());
            let ghost next_slots = next_share.resource().chunk_value().slot_values();
            assert(rmeta_after@.life_key.cells == crate::queues::chunk::empty_slots::sealed::physical_cells(next_slots, |s: S| s.link_location()));
            assert(rmeta_after@.life_key.vacant == S::spsc_vacant(next_slots));
            assert(rmeta_after@.life_key.records == S::spsc_records(next_slots));
            assert(rmeta_after@.life_key.link_records == S::spsc_link_records(next_slots));
            let tracked next_cursor = ConsumerCursor {
                head_chunk,
                share: next_share,
                marker: next_marker,
                entry_seen: next_entry_seen,
                rmeta: rmeta_after,
                instance: next_inst,
                give,
                seen: view@,
            };
            assert(next_cursor.valid_for(proto.consumer_park.constant(), view@));
        }
        proof_with! { |= Tracked(next_cursor) }
        ()
    }
}

verus! {

/// Discharges `head_covered` across `Core::sc_advance_chunk`'s boundary head store at position `L`
/// using the pre-freeze unfrozen tail write `t_unfrozen = claim.freeze().load_timestamp`, without
/// requiring the resizer's reopening `mp_finish_won` / `mp_finish_shared` to have executed yet.
pub(in crate::queues) proof fn sc_advance_chunk_keeps_head_covered<T, S: SlotStorage<T>>(
    tails: MpTailHistory,
    tail: AtomicPointsTo<i64>,
    prior_head: HeadRight,
    after_head: HeadRight,
    head_word: i64,
    handoff: HandoffEvents<Chunk<T, S>>,
    publication: LinkPublication<Chunk<T, S>, S::MarkerWord>,
    claim: ResizeClaim,
    boundary_pos: int,
)
    requires
        head_covered(tails, tail, prior_head),
        prior_head.valid(),
        after_head.valid(),
        after_head.positions() == prior_head.positions().insert(handoff.head.timestamp, boundary_pos),
        !prior_head.positions().contains_key(handoff.head.timestamp),
        store_release(
            prior_head.word(), after_head.word(), handoff.after_reset,
            handoff.boundary.floor().seen, head_word, handoff.head.timestamp, handoff.head.message_view,
        ),
        handoff.head.message_view.contains(publication.receipt().message_view),
        boundary_pos <= claim.sample().logical_tail,
        tails.positions().contains_key(claim.freeze().load_timestamp),
        tails.positions()[claim.freeze().load_timestamp] == claim.sample().logical_tail,
        tail.hist().value(claim.freeze().load_timestamp) & crate::queues::queue_utils::RESIZING == 0,
        claim.freeze().store_message_view.contains(tail.hist().thread_view(claim.freeze().load_timestamp)),
        publication.receipt().message_view.contains(claim.freeze().store_message_view),
    ensures
        head_covered(tails, tail, after_head),
{
    assert(after_head.positions().dom() =~= prior_head.positions().dom().insert(handoff.head.timestamp));
    head_append_keeps_from_link(
        tails, tail, prior_head, after_head, head_word,
        handoff.head.timestamp, handoff.head.message_view, publication.receipt().message_view, claim,
    );
}

} // verus!
