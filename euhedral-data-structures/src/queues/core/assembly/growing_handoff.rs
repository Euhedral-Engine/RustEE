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
use crate::queues::chunk::live_window_types::ConsumerShare;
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
use crate::queues::chunk::vacancy::{live_accepts, live_required_view, vacant_chunk};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::head_cover::{
    head_append_keeps_from_link, head_covered,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor as MpConsumerCursor, HeadRead, LiveOptInv, mp_entry_right_monotonic,
    mp_entry_right_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_consumer_transitions::MpCrossLinkRetirement;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    EntryRight, HeadCursor, HeadRight, MpTailHistory, ResizeClaim,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::BoundedMpOptInv;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::{self, MarkerOptInv};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::visible_front;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Hold;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::{self, Released};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::{self, remaining};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::consumer::growing_take_handoff_meta;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::handoff::{close_handoff_table, open_handoff_table};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    ConsumerMode, HandoffMeta, SpscOptInv, spsc_growing, spsc_into_growing,
};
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
                tag.covers_later(followed.link_receipt().timestamp, before, view@);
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
            ThreadView::contains_trans(before_return, after_reset, before_reset);
            tag.covers_later(tag_clear.timestamp, before_reset, before_return);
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
        dead_code,
        clippy::unused_unit,
        reason = "SPSC-only chunk advance superseded at runtime by unified sc_advance_chunk"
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
            cursor.give.id() == proto.ring@.constant().tail_owner,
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
            ThreadView::contains_refl(before);
            visible_front(
                tag, obs.handoff.empties[obs.old_idx], S::link_vacancy(), obs.handoff.message,
                before, before,
            );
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
                tag.covers_later(followed.link_receipt().timestamp, before, view@);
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
            ThreadView::contains_trans(before_return, after_reset, before_reset);
            tag.covers_later(tag_clear.timestamp, before_reset, before_return);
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
                Tracked(predecessor), Tracked(vacancy), Tracked(proto.ring.borrow()), Tracked(&mut give),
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

    /// Follows the growing head chunk's `LINK`, commits the chunk boundary, announces consumer
    /// entry on the successor, and retires the predecessor to the recycler, uniformly across
    /// growing SPSC and growing multi-producer queues with zero runtime mode branches.
    ///
    /// # Safety
    ///
    /// The sole consumer owns the current growing cursor and just acquired `LINK` at `head`.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::unused_unit,
        clippy::type_complexity,
        reason = "the proof returns the updated SPSC cursor or MP head read receipt"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(
        with Ghost(is_mp): Ghost<bool>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(inactive_marker): Tracked<&MarkerOptInv>,
            Tracked(spsc_proto): Tracked<Option<&GrowingSpscProtocol<T, S>>>,
            Tracked(spsc_reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(spsc_cursor): Tracked<Option<ConsumerCursor<T, S>>>,
            Tracked(spsc_obs): Tracked<Option<SpscLinkObserved<S>>>,
            Tracked(mp_ring): Tracked<Option<&RingInvariant<Chunk<T, S>>>>,
            Tracked(mp_cursor): Tracked<Option<MpConsumerCursor<T, S>>>,
            Tracked(mp_old_share): Tracked<Option<ConsumerShare<T, S>>>,
            Tracked(mp_ret): Tracked<Option<MpCrossLinkRetirement<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Option<ConsumerCursor<T, S>>>, Tracked<Option<MpConsumerCursor<T, S>>>, Tracked<Option<HeadRead>>)
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            bmp_inv.constant().is_none(),
            inactive_marker.constant().is_none(),
            inactive_marker.namespace() != spsc_inv.namespace(),
            !is_mp ==> {
                &&& mp_inv.constant().is_none()
                &&& spsc_proto matches Some(proto)
                &&& *old(spsc_reader) matches Some(reader)
                &&& spsc_cursor matches Some(cursor)
                &&& spsc_obs matches Some(obs)
                &&& proto.matches_core(self)
                &&& spsc_inv.constant() == Some(proto.shared.spsc_key())
                &&& spsc_inv.namespace() == proto.shared.namespace()
                &&& reader.id() == proto.reader_id
                &&& cursor.head_chunk.id() == self.head_chunk_id()
                &&& *cursor.head_chunk.value() == chunk_ptr
                &&& cursor.share.frac() == (1 as real) / (2 as real)
                &&& cursor.share.id() == obs.meta.old_share_id
                &&& cursor.share.resource().binds(chunk_ptr)
                &&& cursor.share.resource().chunk_value().terminal_empty()
                &&& cursor.share.resource().chunk_value().recycle_view().is_none()
                &&& cursor.share.resource().chunk_value().slot_values().len() == self.ring_layout().slots()
                &&& cursor.marker@.namespace() == proto.consumer_park.constant().entry_ns
                &&& cursor.marker@.constant().head == self.head_counter().loc()
                &&& cursor.marker@.constant().claim == obs.meta.old_marker_claim
                &&& cursor.marker@.constant().activation.0 == cursor.share.resource().chunk_value().entry_location()
                &&& cursor.entry_seen.of(cursor.marker@)
                &&& cursor.give.id() == proto.ring@.constant().tail_owner
                &&& !cursor.give@.pending
                &&& cursor.rmeta.id() == proto.reader_meta_id
                &&& old(view)@.contains(cursor.seen)
                &&& cursor.seen.contains(cursor.share.resource().initialized_at())
                &&& cursor.seen.contains(cursor.give@.view)
                &&& cursor.seen.contains(cursor.entry_seen@)
                &&& obs.valid_for::<T>(
                    &proto.shared,
                    cursor.share.resource().chunk_value().slot_values(),
                    reader@.ticket,
                    obs.old_gen,
                    obs.meta.old_share_id,
                    obs.meta.old_marker_claim,
                    reader,
                    cursor.rmeta,
                    old(view)@,
                )
                &&& reader@.published <= reader@.ticket
                &&& represents(head, 2 * reader@.ticket)
                &&& self.slot_index(head) == obs.old_idx as int
            },
            is_mp ==> {
                &&& spsc_inv.constant().is_none()
                &&& mp_inv.constant() matches Some(key)
                &&& !key.words.bounded()
                &&& key.observer.is_none()
                &&& key.slots == self.ring_layout().slots()
                &&& key.words.head() == self.head_counter().loc()
                &&& mp_ring matches Some(ring)
                &&& key.ring == Some(*ring)
                &&& self.growing_recycler().ring_matches(*ring)
                &&& ring.constant().accepts == live_accepts::<T, S>(true, self.ring_layout().slots(), self.head_counter().loc())
                &&& ring.constant().required_view == live_required_view::<T, S>()
                &&& mp_cursor matches Some(cur)
                &&& mp_old_share matches Some(old_sh)
                &&& mp_ret matches Some(ret)
                &&& cur.head_tok.id() == key.consumer_id
                &&& cur.head_tok@.head_pos <= 2 * cur.head_tok@.gen_consumed
                &&& !cur.head_tok@.word_loaned
                &&& cur.head_tok@.word_loan_hist.is_none()
                &&& cur.head_chunk matches Some(hc) && hc.id() == self.head_chunk_id() && *hc.value() == chunk_ptr
                &&& cur.give matches Some(gv) && gv.id() == ring.constant().tail_owner && !gv@.pending && old(view)@.contains(gv@.view)
                &&& observations::gen_issued(cur.gen_receipt, key.gen_log)
                &&& cur.gen_receipt.1@.0 == cur.head_tok@.gen_stamp
                &&& cur.gen_receipt.1@.1.key.first == cur.head_tok@.gen_consumed
                &&& cur.gen_receipt.1@.1.owner.0 == Some(cur.gen_receipt.1@.1.owner.1@)
                &&& cur.gen_receipt.1@.1.owner.1@.binds(cur.gen_receipt.1@.1.pointer)
                &&& cur.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots
                &&& cur.gen_receipt.1@.1.key.slots() == key.slots
                &&& cur.share matches Some(sh)
                    && sh.valid(cur.gen_receipt.1@.1.share_id, remaining(key.slots))
                    && sh.resource() == cur.gen_receipt.1@.1.owner
                &&& cur.entry matches Some(er)
                    && mp_entry_right_valid(er, cur.gen_receipt.1@.1, key.words.head(), old(view)@)
                &&& cur.reader.id() == cur.gen_receipt.1@.1.key.reader
                &&& cur.reader@.consumed == cur.head_tok@.gen_consumed
                &&& cur.reader@.hold == Hold::Free
                &&& old(view)@.contains(key.base)
                &&& old(view)@.contains(cur.head_tok@.head_view)
                &&& old(view)@.contains(cur.head_tok@.gen_cover_view)
                &&& old(view)@.contains(cur.reader@.floor)
                &&& old(view)@.contains(cur.gen_receipt.1@.1.owner.1@.initialized_at())
                &&& forall |i: usize| i < key.slots
                    && #[trigger] cur.head_tok@.gen_vacated.contains_key(i)
                    ==> old(view)@.contains(cur.head_tok@.gen_vacated[i].seen)
                &&& old_sh.valid(ret.old_meta.share_id, remaining(key.slots))
                &&& old_sh.resource() == ret.old_meta.owner
                &&& ret.old_meta.pointer == chunk_ptr
                &&& old(view)@.contains(ret.old_meta.owner.1@.initialized_at())
                &&& ret.valid_for(key, ret.old_meta, cur.gen_receipt.1@.1, old(view)@)
                &&& represents(head, 2 * cur.head_tok@.gen_consumed)
                &&& self.slot_index(head) == ret.link_slot as int
            },
        ensures
            final(view)@.contains(old(view)@),
            !is_mp ==> {
                let proto = spsc_proto.unwrap();
                let or = old(spsc_reader).unwrap();
                let obs = spsc_obs.unwrap();
                &&& out.1@.is_none()
                &&& *final(spsc_reader) matches Some(fr)
                &&& fr.id() == or.id()
                &&& fr@ == (ReaderProgress {
                    published: or@.ticket,
                    loan_floor: Some((0nat, or@.seen)),
                    seen: fr@.seen,
                    ..or@
                })
                &&& final(view)@.contains(fr@.seen)
                &&& out.0@ matches Some(nc) && {
                    &&& nc.valid_for(proto.consumer_park.constant(), final(view)@)
                    &&& nc.rmeta@.generation == obs.old_gen + 1
                    &&& nc.rmeta@.life_key.first == or@.ticket
                    &&& nc.rmeta@.pending_handoff.is_none()
                    &&& nc.rmeta@.taken_vacancy.is_none()
                }
                &&& out.2@.is_none()
            },
            is_mp ==> {
                let key = mp_inv.constant().unwrap();
                let ocur = mp_cursor.unwrap();
                &&& *final(spsc_reader) == *old(spsc_reader)
                &&& out.0@.is_none()
                &&& out.1@ matches Some(fcur) && {
                    &&& key.consumer_cursor_ready(fcur, final(view)@)
                    &&& fcur.head_chunk matches Some(hc) && hc.id() == self.head_chunk_id()
                    &&& fcur.head_tok@.gen_stamp == ocur.head_tok@.gen_stamp
                    &&& fcur.head_tok@.gen_consumed == ocur.head_tok@.gen_consumed
                    &&& fcur.head_tok@.head_pos == 2 * ocur.head_tok@.gen_consumed
                    &&& fcur.gen_receipt == ocur.gen_receipt
                    &&& fcur.expected == ocur.expected
                }
                &&& out.2@ matches Some(hr) && {
                    &&& observations::issued(hr, key.head_reads)
                    &&& hr.1@.0.observation().word == self.head_counter().loc()
                    &&& hr.1@.0.observation().ticket == head
                    &&& hr.1@.0.observation().seen == out.1@.unwrap().head_tok@.head_view
                    &&& hr.1@.1 == 2 * ocur.head_tok@.gen_consumed
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_advance_chunk_unified(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
        head: i64,
    ) {
        proof_decl! {
            self.expose_growing_recycler();
            let ghost before = view@;
            let ghost slots_len = self.ring_layout().slots();
            let ghost head_loc = self.head_counter().loc();
            let ghost mode = if is_mp { ConsumerMode::LiveMp } else { ConsumerMode::Spsc };
            let ghost target_ticket: int;
            let ghost old_idx: usize;
            let ghost old_slots: Seq<S>;
            let ghost link_load: euhedral_weak_memory::atomic_weak::LoadData;
            let ghost mp_next_info: Option<(nat, *mut Chunk<T, S>)>;
            let ghost mp_succ_stamp_opt: Option<nat>;
            let tracked mut predecessor: ChunkLease<T, S>;
            let tracked mut next_word: AtomicPointsTo<*mut Chunk<T, S>>;
            let tracked mut tag: AtomicPointsTo<S::MarkerWord>;
            let tracked mut rest: S::Initialization;
            let tracked mut cell: S::LinkCell;
            let tracked mut head_chunk: HeadChunkPointsTo<*mut Chunk<T, S>>;
            let tracked mut give: SideRight;
            let tracked mut spsc_staged_link: Option<(StagedShare<T, S>, LinkHandoff<Chunk<T, S>>)>;
            let tracked mut spsc_rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut spsc_old_marker_opt = None;
            let tracked mut spsc_old_entry_seen_opt = None;
            let tracked mut spsc_rel_claim_opt = None;
            let tracked mut spsc_next_marker_opt = None;
            let tracked mut spsc_next_entry_seen_opt = None;
            let tracked mut spsc_next_inst_opt = None;
            let ghost mut spsc_link_view = before;
            let tracked mut mp_old_entry_opt = None;
            let tracked mut mp_tok_opt = None;
            let tracked mut mp_cur_share = None;
            let tracked mut mp_cur_reader = None;
            let tracked mut mp_cur_entry = None;
            let tracked mut mp_cur_gen_receipt = None;
            let tracked mut mp_expected = None;
            let tracked mp_cur_in = mp_cursor;
            if !is_mp {
                let tracked proto = spsc_proto.tracked_unwrap();
                let tracked r_ref = spsc_reader.tracked_borrow_mut();
                let tracked obs = spsc_obs.tracked_unwrap();
                target_ticket = r_ref@.ticket;
                old_idx = obs.old_idx;
                spsc_link_view = obs.handoff.link_view;
                let tracked ConsumerCursor {
                    head_chunk: hc,
                    mut share,
                    marker: old_marker,
                    entry_seen: old_entry_seen,
                    mut rmeta,
                    instance: _old_inst,
                    give: gv,
                    seen: old_cursor_seen,
                } = spsc_cursor.tracked_unwrap();
                old_slots = share.resource().chunk_value().slot_values();
                let tracked handoff_credit = create_open_invariant_credit();
                let tracked shared_credit = create_open_invariant_credit();
                let tracked (extra, pub_parts, old_released) = withdraw_growing_handoff(
                    proto, r_ref, &mut rmeta, obs.old_gen, obs.meta, handoff_credit, shared_credit,
                );
                let tracked ((staged_parts, nw), ((rel_claim_at, link_vac), next_meta_at)) = extra;
                let tracked staged = StagedShare::<T, S>::unpack(staged_parts);
                let tracked publication = LinkPublication::unpack(pub_parts);
                ThreadView::contains_trans(before, obs.handoff.link_view, old_released.0.thread_view());
                ThreadView::contains_trans(before, obs.handoff.link_view, rel_claim_at.thread_view());
                ThreadView::contains_trans(before, obs.handoff.link_view, next_meta_at.thread_view());
                ThreadView::contains_trans(before, obs.handoff.link_view, staged.write().cell.stored_at());
                let tracked old_prod_share = loan::receive(old_released, *view);
                share.combine(old_prod_share);
                let tracked (pred, _) = share.take_resource();
                let tracked rel_claim = rel_claim_at.into_inner(*view);
                rel_claim.of_from_id(old_marker@);
                let tracked (next_marker, (next_entry_seen, next_inst)) = next_meta_at.into_inner(*view);
                let tracked (r_init, lc, tg) = S::spsc_handoff_to_retirement(
                    old_slots, obs.old_idx, obs.handoff, link_vac, *view,
                );
                assert(tg.hist().get(obs.meta.link_stamp) == Some((obs.meta.link_word, obs.meta.link_view)));
                ThreadView::contains_refl(before);
                visible_front(
                    tg, obs.handoff.empties[obs.old_idx], S::link_vacancy(), obs.handoff.message,
                    before, before,
                );
                publication.prove_recorded_by(tg);
                let tracked link = acquired_link(
                    &publication, tg, obs.meta.link_word, obs.before, obs.after, obs.load,
                ).tracked_unwrap();
                S::spsc_word_axioms(old_slots);
                assert(S::is_link(obs.meta.link_word));
                ThreadView::contains_trans(before, old_cursor_seen, pred.initialized_at());
                ThreadView::contains_trans(before, old_cursor_seen, gv@.view);
                ThreadView::contains_trans(before, old_cursor_seen, old_entry_seen@);
                predecessor = pred;
                next_word = nw;
                tag = tg;
                rest = r_init;
                cell = lc;
                head_chunk = hc;
                give = gv;
                link_load = obs.load;
                spsc_staged_link = Some((staged, link));
                mp_next_info = None;
                mp_succ_stamp_opt = None;
                spsc_rmeta_opt = Some(rmeta);
                spsc_old_marker_opt = Some(old_marker);
                spsc_old_entry_seen_opt = Some(old_entry_seen);
                spsc_rel_claim_opt = Some(rel_claim);
                spsc_next_marker_opt = Some(next_marker);
                spsc_next_entry_seen_opt = Some(next_entry_seen);
                spsc_next_inst_opt = Some(next_inst);
            } else {
                let tracked mut cur = mp_cur_in.tracked_unwrap();
                let tracked ret = mp_ret.tracked_unwrap();
                let tracked old_sh = mp_old_share.tracked_unwrap();
                let tracked MpCrossLinkRetirement {
                    old_meta,
                    link_pos,
                    link_slot,
                    old_entry,
                    old_vac,
                    old_pts,
                    old_empties,
                    old_floor,
                    link_share,
                    cell: cell_va,
                    link_word,
                    successor: nw,
                    succ_stamp,
                    load,
                    ..
                } = ret;
                target_ticket = link_pos;
                old_idx = link_slot;
                old_slots = old_meta.owner.1@.chunk_value().slot_values();
                S::accepts_implies_spsc_key(old_meta.key, old_slots);
                assert forall |i: usize| #[trigger] old_vac.contains_key(i) implies
                    shares::lends(old_sh.resource(), old_sh.id(), i, old_vac[i].1, before) by {
                    ThreadView::contains_trans(before, old_floor, old_vac[i].1.0.thread_view());
                };
                let tracked (live_lease, unwrapped_vac) = shares::recover_mp(
                    link_slot, slots_len as nat, old_sh, link_share, old_vac, *view,
                );
                assert forall |i: usize| #[trigger] unwrapped_vac.contains_key(i) implies
                    (S::spsc_vacant(old_slots))(i, unwrapped_vac[i], old_floor) by {
                    assert(old_vac.contains_key(i));
                };
                let tracked pred = live_lease.0.tracked_unwrap();
                let tracked r_init = S::mp_rest_to_but(
                    old_slots, link_slot, unwrapped_vac, old_pts, old_empties, old_floor, *view,
                );
                let tracked lc = cell_va.into_inner(*view);
                let tracked hc = cur.head_chunk.tracked_take();
                let tracked gv = cur.give.tracked_take();
                let tracked MpConsumerCursor {
                    head_tok,
                    share: cur_sh,
                    reader: cur_rd,
                    entry: cur_er,
                    give: _,
                    head_chunk: _,
                    gen_receipt: cur_gr,
                    expected, vacancy: _,
                } = cur;
                mp_expected = expected;
                mp_tok_opt = Some(head_tok);
                mp_cur_share = cur_sh;
                mp_cur_reader = Some(cur_rd);
                mp_cur_entry = cur_er;
                mp_cur_gen_receipt = Some(cur_gr);
                predecessor = pred;
                next_word = nw;
                tag = link_word;
                rest = r_init;
                cell = lc;
                head_chunk = hc;
                give = gv;
                link_load = load;
                spsc_staged_link = None;
                mp_next_info = Some((succ_stamp, cur_gr.1@.1.pointer));
                mp_succ_stamp_opt = Some(succ_stamp);
                mp_old_entry_opt = Some(old_entry);
            }
            let tracked mut spsc_next_share_opt = None;
            let tracked mut spsc_followed_opt = None;
            let ghost mut spsc_fl_after = before;
            let ghost _follow_read;
            let ghost tag_clear;
            let ghost reset;
            let ghost before_reset;
            let ghost after_reset;
        }
        let next = {
            // SAFETY: The matched, initialized predecessor is exclusively owned through the last clear.
            let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
            let next = {
                proof_decl! { let tracked mut spsc_follow_out = None; }
                let next = {
                    proof_with! {
                        Tracked(&next_word), Tracked(&mut *view), Tracked(spsc_staged_link), Ghost(mp_next_info)
                        => (Tracked(spsc_follow_out), Ghost(_follow_read))
                    }
                    chunk.successor().follow_unified()
                };
                proof_decl! {
                    if !is_mp {
                        let tracked (ns, fl) = spsc_follow_out.tracked_unwrap();
                        spsc_next_share_opt = Some(ns);
                        spsc_fl_after = fl.after();
                        link_load = fl.link_receipt();
                        spsc_followed_opt = Some(fl);
                    }
                }
                next
            };
            proof_decl! {
                let ghost after_follow = view@;
                tag.get_timestamp_monotonic(after_follow, before);
                tag.covers_later(link_load.timestamp, before, after_follow);
                ThreadView::contains_trans(after_follow, before, link_load.message_view);
            }
            // SAFETY: The selected slot belongs to this Core's exact current allocation.
            let slot = unsafe { self.slot_at(chunk, head) };
            let _clear = verus_exec_expr! { unsafe {
                slot.clear_followed_link(Tracked(&mut tag), Tracked(&mut *view), Ghost(link_load))
            } };
            proof_decl! {
                tag_clear = _clear@;
                before_reset = view@;
                if is_mp {
                    next_word.get_timestamp_monotonic(before_reset, before);
                }
            }
            {
                proof_with! {
                    Tracked(&mut next_word), Tracked(&mut *view), Tracked(spsc_followed_opt), Ghost(mp_succ_stamp_opt)
                    => Ghost(reset)
                }
                chunk.successor().clear_unified();
            }
            proof_decl! { after_reset = view@; }
            next
        };
        proof_decl! {
            ThreadView::contains_trans(after_reset, before_reset, before);
            if !is_mp {
                ThreadView::contains_trans(after_reset, before, spsc_reader.unwrap()@.seen);
            } else {
                let ghost cur_tok = mp_tok_opt.unwrap()@;
                let ghost key = mp_inv.constant().unwrap();
                ThreadView::contains_trans(after_reset, before, cur_tok.head_view);
                ThreadView::contains_trans(after_reset, before, cur_tok.gen_cover_view);
                assert forall |i: usize| i < key.slots
                    && #[trigger] cur_tok.gen_vacated.contains_key(i)
                    && 2 * cur_tok.gen_vacated[i].ticket < 2 * target_ticket
                    implies after_reset.contains(cur_tok.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(after_reset, before, cur_tok.gen_vacated[i].seen);
                };
            }
            let tracked boundary_opt;
            let tracked head_read_opt;
            let ghost head_info;
            let ghost activation_opt = if !is_mp {
                Some(spsc_next_marker_opt.unwrap()@.constant().activation)
            } else {
                None
            };
        }
        // SAFETY: The sole consumer installs the live successor in its cursor before publishing its boundary.
        unsafe {
            proof_with! { Tracked(&mut head_chunk) }
            padded_get(&self.consumer).write_chunk(next);
        }
        // SAFETY: All slots strictly before `head` in the predecessor are retired.
        unsafe {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(None), Tracked(&mut *spsc_reader), Tracked(&mut spsc_rmeta_opt),
                Tracked(&mut mp_tok_opt), Tracked(&mut *view),
                Ghost(target_ticket), Ghost(activation_opt)
                => (Tracked(boundary_opt), Tracked(head_read_opt), Ghost(head_info))
            }
            self.head_word().sc_commit_head_unified::<T, S>(head);
        }
        proof_decl! {
            let ghost head_view = view@;
            ThreadView::contains_trans(head_view, after_reset, before);
            if !is_mp {
                let ghost ns_init = spsc_next_share_opt.unwrap().resource().initialized_at();
                ThreadView::contains_trans(head_view, before, spsc_link_view);
                ThreadView::contains_trans(head_view, spsc_link_view, spsc_next_entry_seen_opt.unwrap()@);
                ThreadView::contains_trans(head_view, spsc_link_view, spsc_next_marker_opt.unwrap()@.constant().bound_reset_seen());
                ThreadView::contains_trans(head_view, after_reset, before_reset);
                ThreadView::contains_trans(head_view, before_reset, spsc_fl_after);
                ThreadView::contains_trans(head_view, spsc_fl_after, ns_init);
            } else {
                let ghost key = mp_inv.constant().unwrap();
                let ghost cur_gr = mp_cur_gen_receipt.unwrap();
                ThreadView::contains_trans(head_view, before, cur_gr.1@.1.owner.1@.initialized_at());
                mp_entry_right_monotonic(
                    mp_cur_entry.unwrap(), cur_gr.1@.1, key.words.head(), before, head_view,
                );
            }
            let tracked next_lease_ref = if !is_mp {
                spsc_next_share_opt.tracked_borrow().borrow()
            } else {
                mp_cur_share.tracked_borrow().borrow().0.tracked_borrow()
            };
        }
        // SAFETY: The successor is live and installed in the sole consumer's head cursor.
        let next_chunk = verus_exec_expr! { unsafe { borrow_raw(next, Tracked(next_lease_ref), Tracked(&*view)) } };
        {
            proof_with! {
                Tracked(if !is_mp { spsc_next_marker_opt.tracked_borrow().borrow().objective() } else { inactive_marker }),
                Tracked(spsc_inv),
                Tracked(if !is_mp { Some(spsc_next_marker_opt.tracked_borrow().borrow()) } else { None }),
                Tracked(&mut spsc_next_entry_seen_opt),
                Tracked(if !is_mp { Some(spsc_rmeta_opt.tracked_borrow()) } else { None }),
                Tracked(boundary_opt),
                Tracked(if is_mp { Some(mp_cur_entry.tracked_borrow()) } else { None }),
                Tracked(&mut *view)
            }
            next_chunk
                .entry_marker()
                .publish_unified::<S::Record, S::Vacancy, S::MarkerWord>();
        }
        proof_decl! {
            let ghost before_return = view@;
            ThreadView::contains_trans(before_return, head_view, after_reset);
            ThreadView::contains_trans(before_return, after_reset, before);
            ThreadView::contains_trans(before_return, before, give@.view);
            let tracked own_entry = if !is_mp {
                let tracked old_marker = spsc_old_marker_opt.tracked_unwrap();
                let tracked rel_claim = spsc_rel_claim_opt.tracked_unwrap();
                let tracked old_entry_seen = spsc_old_entry_seen_opt.tracked_unwrap();
                ThreadView::contains_trans(before_return, before, old_entry_seen@);
                let tracked retire_credit = create_open_invariant_credit();
                entry_markers::retire(
                    old_marker.borrow(), rel_claim, old_entry_seen, before_return, retire_credit,
                )
            } else {
                let tracked oe = mp_old_entry_opt.tracked_unwrap();
                let ghost key = mp_inv.constant().unwrap();
                mp_entry_right_monotonic(oe, mp_ret.unwrap().old_meta, key.words.head(), before, before_return);
                oe
            };
            next_word.get_timestamp_monotonic(before_return, after_reset);
            tag.get_timestamp_monotonic(before_return, before_reset);
            ThreadView::contains_trans(before_return, after_reset, before_reset);
            tag.covers_later(tag_clear.timestamp, before_reset, before_return);
            assert(sees_latest(tag, before_return, tag_clear.timestamp));
            assert(sees_latest(next_word, before_return, reset.timestamp));
            let tracked now = *view;
            ThreadView::contains_trans(before_return, before, S::vacancy_view(rest));
            let tracked full = S::complete_vacancy(
                old_slots, rest, old_idx, cell, tag, tag_clear.timestamp, now,
            );
            let tracked vacancy = (full, next_word, Ghost(reset.timestamp), own_entry);
            assert(vacant_chunk(predecessor.chunk_value(), vacancy, before_return));
            let tracked ring_ref = if !is_mp {
                spsc_proto.tracked_unwrap().ring.borrow()
            } else {
                mp_ring.tracked_unwrap()
            };
            let ghost transfer;
            let tracked dropped;
        }
        // SAFETY: No reference to the detached predecessor survives into the recycler.
        unsafe {
            proof_with! {
                Tracked(predecessor), Tracked(vacancy), Tracked(ring_ref), Tracked(&mut give),
                Tracked(&mut *view), Ghost(is_mp), Ghost(slots_len), Ghost(head_loc)
                => (Ghost(transfer), Tracked(dropped))
            }
            padded_get(&self.shared).pool.return_retired(chunk_ptr);
        }
        proof_decl! {
            let tracked mut spsc_out = None;
            let tracked mut mp_out = None;
            ThreadView::contains_trans(view@, before_return, head_view);
            ThreadView::contains_trans(view@, head_view, after_reset);
            ThreadView::contains_trans(view@, after_reset, before);
            if !is_mp {
                let tracked next_share = spsc_next_share_opt.tracked_unwrap();
                let tracked next_marker = spsc_next_marker_opt.tracked_unwrap();
                let tracked next_entry_seen = spsc_next_entry_seen_opt.tracked_unwrap();
                let tracked rmeta_after = spsc_rmeta_opt.tracked_unwrap();
                let tracked next_inst = spsc_next_inst_opt.tracked_unwrap();
                ThreadView::contains_trans(view@, head_view, next_share.resource().initialized_at());
                ThreadView::contains_trans(view@, before_return, next_entry_seen@);
                ThreadView::contains_trans(view@, head_view, next_marker@.constant().bound_reset_seen());
                ThreadView::contains_trans(view@, before, rmeta_after@.life_key.initial);
                ThreadView::contains_trans(view@, before_return, spsc_reader.unwrap()@.seen);
                ThreadView::contains_refl(view@);
                let ghost next_slots = next_share.resource().chunk_value().slot_values();
                assert(rmeta_after@.life_key.cells == crate::queues::chunk::empty_slots::sealed::physical_cells(next_slots, |s: S| s.link_location()));
                assert(rmeta_after@.life_key.vacant == S::spsc_vacant(next_slots));
                assert(rmeta_after@.life_key.records == S::spsc_records(next_slots));
                assert(rmeta_after@.life_key.link_records == S::spsc_link_records(next_slots));
                spsc_out = Some(ConsumerCursor {
                    head_chunk,
                    share: next_share,
                    marker: next_marker,
                    entry_seen: next_entry_seen,
                    rmeta: rmeta_after,
                    instance: next_inst,
                    give,
                    seen: view@,
                });
            } else {
                let ghost key = mp_inv.constant().unwrap();
                let tracked ftok = mp_tok_opt.tracked_unwrap();
                let tracked cur_rd = mp_cur_reader.tracked_unwrap();
                let tracked cur_gr = mp_cur_gen_receipt.tracked_unwrap();
                let ghost cur_meta = cur_gr.1@.1;
                mp_entry_right_monotonic(mp_cur_entry.unwrap(), cur_meta, key.words.head(), head_view, view@);
                ThreadView::contains_trans(view@, before, key.base);
                ThreadView::contains_trans(view@, before, cur_rd@.floor);
                ThreadView::contains_trans(view@, before, ftok@.gen_cover_view);
                ThreadView::contains_trans(view@, before, cur_meta.owner.1@.initialized_at());
                ThreadView::contains_trans(view@, head_view, ftok@.head_view);
                assert forall |i: usize| i < key.slots
                    && #[trigger] ftok@.gen_vacated.contains_key(i)
                    implies view@.contains(ftok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(view@, before, ftok@.gen_vacated[i].seen);
                };
                mp_out = Some(MpConsumerCursor {
                    head_tok: ftok,
                    share: mp_cur_share,
                    reader: cur_rd,
                    entry: mp_cur_entry,
                    give: Some(give),
                    head_chunk: Some(head_chunk),
                    gen_receipt: cur_gr,
                    expected: mp_expected, vacancy: None,
                });
            }
        }
        proof_with! { |= (Tracked(spsc_out), Tracked(mp_out), Tracked(head_read_opt)) }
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
