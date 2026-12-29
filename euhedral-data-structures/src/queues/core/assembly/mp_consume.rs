// verus: proven
//! Core-level sole-consumer slot consumption and frozen-`LINK` chunk crossing under `LiveShared<T, S>`.

use super::Core;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::Chunk;
use crate::queues::chunk::mp_consume::{LiveConsume, MpConsumeStep};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::core::storage::PointsTo;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::RESIZING;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::obs_floor;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, CycleFloorTok, CycleObserver, LiveShared, mp_entry_right_monotonic,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl<T, S: LiveConsume<T>> Core<T, S> {
    /// Attempts to consume one published slot or cross a frozen `LINK` boundary at `pos_ticket`
    /// under `LiveShared<T, S>`, updating the consumer's chunk cursor when crossing `LINK`.
    ///
    /// # Safety
    /// The caller holds exclusive ownership of the consumer cursor on this `Core`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        dead_code,
        reason = "called by verified multi-producer consumer handles and proof tests"
    )]
    #[verus_spec(step =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(cursor): Tracked<&mut ConsumerCursor<T, S>>,
            Tracked(pub_hint): Tracked<Option<(&PubReceipt<T>, &CycleObserver, &CycleFloorTok)>>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.live_publication_ready(shared),
            shared.constant().words.bounded() ==> {
                &&& self.retains_first_chunk(shared.constant().first_pointer, shared.constant().first_slots)
                &&& self.bounded_lease() == shared.constant().bounded_lease.unwrap()
                &&& old(cursor).gen_receipt.1@.1.pointer == shared.constant().first_pointer
                &&& old(cursor).gen_receipt.1@.1.owner.1@ == self.bounded_lease()
                &&& old(cursor).gen_receipt.1@.1.owner.0.is_none()
            },
            !shared.constant().words.bounded() ==> {
                &&& old(cursor).head_chunk matches Some(hc) && hc.id() == self.head_chunk_id()
                &&& old(cursor).gen_receipt.1@.1.owner.0 == Some(old(cursor).gen_receipt.1@.1.owner.1@)
            },
            old(cursor).gen_receipt.1@.1.owner.1@.binds(old(cursor).gen_receipt.1@.1.pointer),
            old(cursor).gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == shared.constant().slots,
            old(cursor).gen_receipt.1@.1.key.slots() == shared.constant().slots,
            shared.constant().consumer_cursor_ready(*old(cursor), old(view)@),
            represents(pos_ticket, 2 * old(cursor).head_tok@.gen_consumed),
            pos_ticket & RESIZING == 0,
            pub_hint matches Some((pr, obs, floor)) ==> {
                &&& floor.id() == shared.constant().cycle_floor_id
                &&& 0 <= floor@
                &&& observations::pub_issued(*pr, shared.constant().pub_log)
                &&& pr.1@.0 == old(cursor).head_tok@.gen_consumed
                &&& old(view)@.contains(pr.1@.4)
                &&& shared.constant().observer_ready(*obs, old(view)@)
                &&& obs_floor(obs.token) <= 2 * old(cursor).head_tok@.gen_consumed
            },
        ensures
            final(view)@.contains(old(view)@),
            shared.constant().consumer_cursor_ready(*final(cursor), final(view)@),
            final(cursor).head_tok.id() == shared.constant().consumer_id,
            final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
            final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
            final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
            !(step.item.is_some() && step.crossed),
            shared.constant().words.bounded() ==> {
                &&& final(cursor).gen_receipt == old(cursor).gen_receipt
                &&& !step.crossed
            },
            !shared.constant().words.bounded() ==> {
                &&& final(cursor).head_chunk matches Some(hc) && hc.id() == self.head_chunk_id()
                &&& final(cursor).gen_receipt.1@.1.owner.0 == Some(final(cursor).gen_receipt.1@.1.owner.1@)
            },
            final(cursor).gen_receipt.1@.1.owner.1@.binds(final(cursor).gen_receipt.1@.1.pointer),
            final(cursor).gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == shared.constant().slots,
            final(cursor).gen_receipt.1@.1.key.slots() == shared.constant().slots,
            pub_hint matches Some((pr, _, _)) ==> {
                &&& (step.item.is_some() || step.crossed)
                &&& (old(cursor).head_tok@.gen_stamp == pr.1@.1 ==> !step.crossed)
                &&& (step.item matches Some(v) ==> v == pr.1@.3)
                &&& (step.crossed ==> final(cursor).head_tok@.gen_stamp == pr.1@.1)
            },
            if step.crossed {
                &&& old(cursor).head_tok@.gen_stamp < final(cursor).head_tok@.gen_stamp
                &&& final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed
            } else if step.item.is_some() {
                &&& final(cursor).head_tok@.gen_stamp == old(cursor).head_tok@.gen_stamp
                &&& final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed + 1
                &&& final(cursor).gen_receipt == old(cursor).gen_receipt
            } else {
                &&& final(cursor).head_tok@ == old(cursor).head_tok@
                &&& final(cursor).gen_receipt == old(cursor).gen_receipt
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn mp_consume_slot_shared(
        &self,
        pos_ticket: i64,
    ) -> MpConsumeStep<T> {
        proof_decl! {
            let ghost key = shared.constant();
            let ghost before_all = view@;
            let tracked opt_tail_read;
        }
        let has_tail = {
            proof_with! { Tracked(shared), Tracked(&cursor.head_tok), Tracked(pub_hint), Tracked(&mut *view) => Tracked(opt_tail_read) }
            self.tail_word()
                .mp_read_tail_for_consume::<T, S>(pos_ticket)
        };
        if !has_tail {
            proof! {
                ThreadView::contains_trans(view@, before_all, key.base);
                ThreadView::contains_trans(view@, before_all, cursor.head_tok@.head_view);
                ThreadView::contains_trans(view@, before_all, cursor.head_tok@.gen_cover_view);
                ThreadView::contains_trans(view@, before_all, cursor.reader@.floor);
                ThreadView::contains_trans(view@, before_all, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
                if !key.words.bounded() {
                    mp_entry_right_monotonic(
                        cursor.entry.unwrap(), cursor.gen_receipt.1@.1, key.words.head(), before_all, view@,
                    );
                    ThreadView::contains_trans(view@, before_all, cursor.give.unwrap()@.view);
                }
                assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
                    view@.contains(cursor.head_tok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(view@, before_all, cursor.head_tok@.gen_vacated[i].seen);
                };
            }
            return MpConsumeStep {
                item: None,
                crossed: false,
            };
        }
        proof_decl! {
            let ghost after_tail = view@;
            let tracked tail_read = opt_tail_read.tracked_unwrap();
            let tracked old_share = cursor.share.tracked_take();
            let ghost old_meta = cursor.gen_receipt.1@.1;
            ThreadView::contains_trans(after_tail, before_all, key.base);
            ThreadView::contains_trans(after_tail, before_all, cursor.head_tok@.head_view);
            ThreadView::contains_trans(after_tail, before_all, cursor.head_tok@.gen_cover_view);
            ThreadView::contains_trans(after_tail, before_all, cursor.reader@.floor);
            ThreadView::contains_trans(after_tail, before_all, old_meta.owner.1@.initialized_at());
            if !key.words.bounded() {
                mp_entry_right_monotonic(
                    cursor.entry.unwrap(), old_meta, key.words.head(), before_all, after_tail,
                );
                ThreadView::contains_trans(after_tail, before_all, cursor.give.unwrap()@.view);
            }
            assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
                after_tail.contains(cursor.head_tok@.gen_vacated[i].seen) by {
                ThreadView::contains_trans(after_tail, before_all, cursor.head_tok@.gen_vacated[i].seen);
            };
            let tracked ptr_perm: &PointsTo<*mut Chunk<T, S>> =
                if key.words.bounded() {
                    let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                    initial.head_loan(
                        self.head_chunk_id(), self.tail_chunk_loc(),
                        key.first_pointer, key.first_slots,
                    ).1
                } else {
                    cursor.head_chunk.tracked_borrow()
                };
        }
        // SAFETY: The caller holds exclusive ownership of the consumer chunk cursor.
        let chunk_ptr = unsafe {
            proof_with! { Tracked(ptr_perm) }
            padded_get(&self.consumer).read_chunk()
        };
        proof_decl! {
            ThreadView::contains_trans(view@, before_all, old_meta.owner.1@.initialized_at());
            let tracked raw_lease: &ChunkLease<T, S> =
                if key.words.bounded() {
                    let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                    initial.head_loan(
                        self.head_chunk_id(), self.tail_chunk_loc(),
                        key.first_pointer, key.first_slots,
                    ).0
                } else {
                    old_share.borrow().0.tracked_borrow()
                };
            assert(*raw_lease == old_meta.owner.1@);
            assert(raw_lease.chunk_value().slot_values().len() == self.ring_layout().slots());
        }
        // SAFETY: `raw_lease` proves the chunk allocation stays live for the entire borrow.
        let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(raw_lease), Tracked(&*view)) } };
        proof! {
            self.index_in_ring(pos_ticket, cursor.head_tok@.gen_consumed);
            old_meta.key.index_is_mod(cursor.head_tok@.gen_consumed);
        }
        // SAFETY: `chunk` has `self.ring_layout().slots()` slots.
        let slot = unsafe { self.slot_at(chunk, pos_ticket) };
        proof_decl! {
            let tracked slot_hint: Option<&PubReceipt<T>> = match pub_hint {
                Some((pr, _, _)) => {
                    ThreadView::contains_trans(view@, before_all, pr.1@.4);
                    Some(pr)
                },
                None => None,
            };
        }
        let (step, _opt_succ) = verus_exec_expr! { unsafe {
            slot.mp_consume_slot_at(
                pos_ticket, Tracked(shared), Tracked(&mut *cursor), Ghost(old_share),
                Tracked(tail_read), Tracked(slot_hint), Tracked(&mut *view),
            )
        } };
        if step.crossed {
            proof_decl! {
                let ghost after_step = view@;
                let tracked (next_succ, Ghost(succ_stamp)) = _opt_succ.get().tracked_unwrap();
                let ghost read_succ;
            }
            let next_ptr = {
                proof_with! { Tracked(&next_succ), Tracked(&mut *view) => Ghost(read_succ) }
                chunk.successor().load(Ordering::Relaxed)
            };
            proof! {
                assert(read_succ.timestamp == succ_stamp);
                assert(next_ptr == cursor.gen_receipt.1@.1.pointer);
            }
            proof_decl! {
                let tracked mut hc_mut = cursor.head_chunk.tracked_take();
            }
            // SAFETY: The sole consumer advances its chunk cursor to the linked successor chunk.
            unsafe {
                proof_with! { Tracked(&mut hc_mut) }
                padded_get(&self.consumer).write_chunk(next_ptr);
            }
            proof_decl! {
                cursor.head_chunk = Some(hc_mut);
                let ghost after_link = view@;
                ThreadView::contains_trans(after_link, after_step, before_all);
                ThreadView::contains_trans(after_link, after_step, key.base);
                ThreadView::contains_trans(after_link, after_step, cursor.head_tok@.head_view);
                ThreadView::contains_trans(after_link, after_step, cursor.head_tok@.gen_cover_view);
                ThreadView::contains_trans(after_link, after_step, cursor.reader@.floor);
                ThreadView::contains_trans(after_link, after_step, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
                mp_entry_right_monotonic(
                    cursor.entry.unwrap(), cursor.gen_receipt.1@.1, key.words.head(), after_step, after_link,
                );
                ThreadView::contains_trans(after_link, after_step, after_tail);
                ThreadView::contains_trans(after_link, after_tail, cursor.give.unwrap()@.view);
                assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
                    after_link.contains(cursor.head_tok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(after_link, after_step, cursor.head_tok@.gen_vacated[i].seen);
                };
            }
            step
        } else {
            proof_decl! {
                cursor.share = Some(old_share);
                ThreadView::contains_trans(view@, after_tail, before_all);
            }
            step
        }
    }
}
