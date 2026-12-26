// verus: proven
//! Verified single-consumer poll, peek, drain, transfer, and size operations on [`Core`].

use super::super::trusted_drop::{HeadCommit, forget_head_commit};
use super::{Core, SlotStorage};
use crate::queues::chunk::spsc_ops_types::{
    SpscActiveFront as ErasedSpscActiveFront, SpscClaimed, SpscHeadCursor,
};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::queue::Sink;
use crate::queues::queue::sink::TransferStep;
use crate::queues::queue_utils::SHIFT;
use crate::queues::sp_access::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::activation::bounded_slot_namespace;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::consumer_cursor::ConsumerCursor;
#[cfg(verus_keep_ghost)]
use super::{
    SpscActiveFront, spsc_active_chunk_ptr, spsc_active_slots, spsc_consumer_active,
    spsc_consumer_active_later,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{SpscReaderToken, SpscTicketInstance};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::sink::{TransferTrace, sink_transferred};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{GrowingReaderMeta, GrowingReaderToken};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use group_thread_view_axioms;

/// Per-iteration verified drain step kept in a `verus!` trait so `sc_drain` carries no loop attribute.
trait ScDrainStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool>(
        core: &Core<T, S>,
        consume: &mut F,
        stop: &mut G,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        Tracked(head_cursor): Tracked<&mut SpscHeadCursor>,
        Tracked(active): Tracked<&mut ErasedSpscActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(claims): Tracked<&mut Map<int, SpscClaimed<S>>>,
        Ghost(orig_published): Ghost<int>,
    ) -> (continued: bool)
        requires
            *old(total) < limit,
            old(head_cursor).valid(),
            old(head_cursor).at(*old(head)),
            !old(head_cursor).position().pending,
            old(head_cursor).position().word == core.head_counter().loc(),
            old(head_cursor).position().first == 2 * orig_published,
            old(head_cursor).position().completed == *old(total),
            old(head_cursor).position().limit == limit,
            spsc_consumer_active(
                core, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            spsc_front_ticket(*old(reader)) == orig_published + *old(total) as int,
            old(reader)@.published <= spsc_front_ticket(*old(reader)),
            forall |x: T| #[trigger] call_requires(*old(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*old(stop), (x,)),
            forall |i: int| #[trigger] old(claims).contains_key(i) <==> 0 <= i < *old(total) as int,
            forall |i: int| 0 <= i < *old(total) as int ==> {
                let c = #[trigger] old(claims)[i];
                &&& c.registry() == core.spsc_registry_id()
                &&& c.record().ticket == orig_published + i
            },
        ensures
            final(view)@.contains(old(view)@),
            final(head_cursor).valid(),
            final(head_cursor).at(*final(head)),
            !final(head_cursor).position().pending,
            final(head_cursor).position().word == core.head_counter().loc(),
            final(head_cursor).position().first == 2 * orig_published,
            final(head_cursor).position().completed == *final(total),
            final(head_cursor).position().limit == limit,
            spsc_consumer_active(
                core, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            spsc_front_ticket(*final(reader)) == orig_published + *final(total) as int,
            final(reader)@.published <= spsc_front_ticket(*final(reader)),
            forall |x: T| #[trigger] call_requires(*final(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*final(stop), (x,)),
            continued ==> *final(total) == *old(total) + 1 && final(active).held.is_none(),
            !continued ==> *final(total) == *old(total),
            forall |i: int| #[trigger] final(claims).contains_key(i) <==> 0 <= i < *final(total) as int,
            forall |i: int| 0 <= i < *old(total) as int ==> final(claims)[i] == old(claims)[i],
            forall |i: int| 0 <= i < *final(total) as int ==> {
                let c = #[trigger] final(claims)[i];
                &&& c.registry() == core.spsc_registry_id()
                &&& c.record().ticket == orig_published + i
            },
        opens_invariants any;
}

/// Per-iteration verified transfer step kept in a `verus!` trait so `sc_transfer` carries no loop attribute.
trait ScTransferStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_transfer_step<K: Sink<T>, I: FnMut(&T)>(
        core: &Core<T, S>,
        sink: &mut K,
        inspect: &mut I,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        Tracked(head_cursor): Tracked<&mut SpscHeadCursor>,
        Tracked(active): Tracked<&mut ErasedSpscActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(claims): Tracked<&mut Map<int, SpscClaimed<S>>>,
        Ghost(orig_published): Ghost<int>,
    ) -> (res: (bool, Ghost<TransferStep<T>>))
        requires
            *old(total) < limit,
            old(head_cursor).valid(),
            old(head_cursor).at(*old(head)),
            !old(head_cursor).position().pending,
            old(head_cursor).position().word == core.head_counter().loc(),
            old(head_cursor).position().first == 2 * orig_published,
            old(head_cursor).position().completed == *old(total),
            old(head_cursor).position().limit == limit,
            spsc_consumer_active(
                core, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            spsc_front_ticket(*old(reader)) == orig_published + *old(total) as int,
            old(reader)@.published <= spsc_front_ticket(*old(reader)),
            old(sink).sink_ready(old(view)@),
            forall |x: &T| #[trigger] call_requires(*old(inspect), (x,)),
            forall |i: int| #[trigger] old(claims).contains_key(i) <==> 0 <= i < *old(total) as int,
            forall |i: int| 0 <= i < *old(total) as int ==> {
                let c = #[trigger] old(claims)[i];
                &&& c.registry() == core.spsc_registry_id()
                &&& c.record().ticket == orig_published + i
            },
        ensures
            final(view)@.contains(old(view)@),
            final(head_cursor).valid(),
            final(head_cursor).at(*final(head)),
            !final(head_cursor).position().pending,
            final(head_cursor).position().word == core.head_counter().loc(),
            final(head_cursor).position().first == 2 * orig_published,
            final(head_cursor).position().completed == *final(total),
            final(head_cursor).position().limit == limit,
            spsc_consumer_active(
                core, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            final(active).held.is_none(),
            spsc_front_ticket(*final(reader)) == orig_published + *final(total) as int,
            final(reader)@.published <= spsc_front_ticket(*final(reader)),
            final(sink).sink_ready(final(view)@),
            forall |x: &T| #[trigger] call_requires(*final(inspect), (x,)),
            res.0 == (res.1@ is Accepted),
            res.0 ==> *final(total) == *old(total) + 1,
            !res.0 ==> *final(total) == *old(total),
            match res.1@ {
                TransferStep::Empty => *final(sink) == *old(sink),
                TransferStep::Accepted { accepted_before, accepted_after } => {
                    &&& accepted_after.contains(accepted_before)
                    &&& K::sink_accepted(
                        old(sink), final(sink),
                        S::item(final(claims)[*old(total) as int].record().payload),
                        accepted_before, accepted_after,
                    )
                }
                TransferStep::Refused { refused_item, refused_before, refused_after } => {
                    &&& refused_after.contains(refused_before)
                    &&& K::sink_refused(old(sink), final(sink), refused_item, refused_before, refused_after)
                }
            },
            forall |i: int| #[trigger] final(claims).contains_key(i) <==> 0 <= i < *final(total) as int,
            forall |i: int| 0 <= i < *old(total) as int ==> final(claims)[i] == old(claims)[i],
            forall |i: int| 0 <= i < *final(total) as int ==> {
                let c = #[trigger] final(claims)[i];
                &&& c.registry() == core.spsc_registry_id()
                &&& c.record().ticket == orig_published + i
            },
        opens_invariants any;
}

} // verus!

#[verus_verify]
impl<'a> HeadCommit<'a> {
    /// Commits the consumer's final head on normal exit and disarms the unwind-only destructor.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer head and retired every slot strictly before `target`.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "ghost SPSC witnesses erase from native code"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(rmeta): Tracked<&mut Option<GrowingReaderToken<R, E, V>>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(target): Ghost<int>
        requires
            self.cell.loc() == shared.spsc_key().head(),
            old(reader).id() == shared.spsc_key().reader(),
            !old(reader)@.parked && !old(reader)@.taken && !old(reader)@.front_parked,
            shared.is_bounded() ==> !old(reader)@.loaned(),
            old(reader)@.published <= target
                <= old(reader)@.ticket - (if old(reader)@.claimed() { 1int } else { 0int }),
            old(view)@.contains(old(reader)@.seen),
            represents(self.head, 2 * target),
            !shared.is_bounded() ==> (
                *old(rmeta) matches Some(rm) && rm.id() == shared.growing_key().reader_meta
            ),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress {
                published: target, seen: final(view)@, ..old(reader)@
            }),
            !shared.is_bounded() ==> (
                *old(rmeta) matches Some(orm) && *final(rmeta) matches Some(frm)
                && frm.id() == orm.id()
                && frm@.generation == orm@.generation
                && frm@.life_key == orm@.life_key
                && frm@.instance == orm@.instance
                && frm@.entry_bound == orm@.entry_bound
                && frm@.share_id == orm@.share_id
                && frm@.marker_claim == orm@.marker_claim
                && frm@.pending_handoff == orm@.pending_handoff
                && frm@.taken_vacancy == orm@.taken_vacancy
            ),
            shared.is_bounded() ==> *final(rmeta) == *old(rmeta),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::core) unsafe fn finish<R: Objective, E: Objective, V>(self) {
        proof_decl! {
            let tracked _boundary;
            let ghost _published;
        }
        // SAFETY: Caller owns the sole consumer head and retired all slots before `target`.
        unsafe {
            proof_with! {
                Tracked(shared), Tracked(reader), Tracked(rmeta), Tracked(view),
                Ghost(target), Ghost(None) => (Tracked(_boundary), Ghost(_published))
            }
            self.cell.sc_commit_spsc_head::<R, E, V>(self.head);
        }
        forget_head_commit(self);
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// The element count at rest within the counter range, or an estimate during concurrent changes.
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_attached(),
        ensures
            final(view)@.contains(old(view)@),
            size < (1u64 << 63),
        opens_invariants [bounded_slot_namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn size_long(&self) -> u64 {
        proof_decl! {
            let tracked (shared, _) = self.borrow_spsc_invariant();
            let ghost before_tail;
            let ghost _head_obs;
            let ghost _tail_obs;
        }
        // Head first, so a later tail sample includes prior reservations.
        let head = {
            proof_with! { Tracked(shared), Tracked(&mut *view) => Ghost(_head_obs) }
            self.head_word()
                .spsc_acquire_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! { before_tail = view@; }
        let tail = {
            proof_with! { Tracked(shared), Tracked(&mut *view) => Ghost(_tail_obs) }
            self.tail_word()
                .spsc_acquire_tail::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! { ThreadView::contains_trans(view@, before_tail, old(view)@); }
        let distance = tail.wrapping_sub(head);
        if distance >= 0 {
            let out = (distance as u64) >> SHIFT;
            proof! {
                assert(SHIFT == 1) by (compute);
                assert(out < (1u64 << 63)) by (bit_vector)
                    requires out == (distance as u64) >> 1u32;
            }
            return out;
        }

        // A single producer can publish one window before it advances tail. A consumer that
        // already took those slots can observe a small negative distance.
        let config = crate::atomics::padding::padded_get(&self.config);
        let bounded = config.is_bounded();
        let window = config.window();
        proof! {
            assert(window > 0 && window <= i64::MAX);
        }
        if bounded || distance >= -window {
            proof! { assert(0u64 < (1u64 << 63)) by (compute); }
            return 0;
        }
        let out = (distance as u64) >> SHIFT;
        proof! {
            assert(SHIFT == 1) by (compute);
            assert(out < (1u64 << 63)) by (bit_vector)
                requires out == (distance as u64) >> 1u32;
        }
        out
    }

    /// Removes and returns the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sc_*` methods at a time, and the references they return must
    /// not be used after the next `sc_*` call.
    #[inline]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> claim: Tracked<Option<SpscClaimed<S>>>
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            final(active).held.is_none(),
            !final(reader)@.claimed(),
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            result.is_some() == claim@.is_some(),
            match result {
                Some(v) => {
                    &&& final(reader)@.published == old(reader)@.published + 1
                    &&& claim@ matches Some(c)
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == old(reader)@.published
                    &&& S::item(c.record().payload) == v
                }
                None => {
                    &&& old(active).held.is_none()
                    &&& final(reader)@.published == old(reader)@.published
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_poll(&self) -> Option<T> {
        proof_decl! {
            let tracked (shared, registry) = self.borrow_spsc_invariant();
            let ghost orig_view = view@;
            let ghost orig_pub = reader@.published;
            let tracked mut head_cursor;
            let ghost _head_sample;
        }
        let head = {
            proof_with! {
                Tracked(shared), Tracked(&*reader), Tracked(&mut *view), Ghost(1u64)
                => (Tracked(head_cursor), Ghost(_head_sample))
            }
            self.head_word()
                .sc_load_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(false)
            }
            self.sc_slot_spsc(head)
        };
        proof_decl! {
            let tracked mut out_claim: Option<SpscClaimed<S>> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = slot_chunk {
            proof_decl! {
                let ghost after_sel = view@;
                ThreadView::contains_trans(after_sel, _head_sample.after, orig_view);
                let ghost cur_slots = spsc_active_slots(self, active.cursor);
                let tracked held = active.held.tracked_take();
                S::spsc_parked_front_claim_facts(
                    cur_slots, registry.id(), reader@.claim.unwrap(), after_sel, held.front,
                );
                let tracked mut cursor_rest = None;
                let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
                let tracked mut inst_opt: Option<SpscTicketInstance> = None;
                if !self.configuration().bounded_mode() {
                    let tracked ConsumerCursor {
                        head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                    } = active.cursor.tracked_take();
                    ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                    rmeta_opt = Some(rmeta);
                    inst_opt = Some(instance.clone());
                    cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                }
                let tracked share_ref: Option<&Frac<ChunkLease<T, S>>> = if self.configuration().bounded_mode() {
                    None
                } else {
                    Some(&cursor_rest.tracked_borrow().1)
                };
            }
            // SAFETY: `chunk_ptr` and `idx` are the live head slot selected by `sc_slot_spsc`.
            let slot = unsafe {
                proof_with! { Tracked(share_ref), Tracked(&*view) }
                self.borrow_spsc_slot(chunk_ptr, idx)
            };
            // SAFETY: The sole consumer owns the claimed front slot.
            let (item, _claim) = verus_exec_expr! { unsafe {
                slot.take_spsc_poll(
                    Tracked(shared), Tracked(registry), Tracked(&mut *reader),
                    Tracked(&mut rmeta_opt), Tracked(inst_opt), Tracked(held),
                    Tracked(&mut *view), Ghost(cur_slots),
                )
            } };
            let next_head = {
                proof_with! { Tracked(&mut head_cursor) }
                QueueWord::sc_advance::<false>(head)
            };
            proof_decl! {
                let ghost after_take = view@;
                let tracked _boundary;
                let ghost _published;
            }
            // SAFETY: Every slot strictly before `orig_pub + 1` is retired.
            unsafe {
                proof_with! {
                    Tracked(shared), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                    Tracked(&mut *view), Ghost(orig_pub + 1), Ghost(None)
                    => (Tracked(_boundary), Ghost(_published))
                }
                self.head_word()
                    .sc_commit_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>(next_head);
            }
            proof! {
                ThreadView::contains_trans(view@, after_take, after_sel);
                ThreadView::contains_trans(view@, after_sel, orig_view);
                if !self.configuration().bounded_mode() {
                    let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                        cursor_rest.tracked_unwrap();
                    let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                    let tracked next_c = ConsumerCursor {
                        head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                    };
                    let tracked proto = self.borrow_growing_protocol();
                    next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                    active.cursor = Some(next_c);
                } else {
                    ThreadView::contains_trans(view@, after_sel, self.initial_allocation_view().unwrap());
                }
                out_claim = Some(_claim.get());
            }
            Some(item)
        } else {
            proof! { ThreadView::contains_trans(view@, _head_sample.after, orig_view); }
            None
        };
        proof_with! { |= Tracked(out_claim) }
        result
    }

    /// Selects the published front chunk and head word for `peek` without binding `active` or `view`
    /// to `'a`, allowing `Consumer::peek` to finalize handle custody before borrowing `&'a T`.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline(always)]
    #[verus_spec(selected =>
        with Tracked(active): Tracked<&mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@,
                selected.is_some() && S::spsc_needs_word_loan(),
            ),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            old(active).held.is_some() ==> selected.is_some(),
            selected.is_some() == final(active).held.is_some(),
            match selected {
                Some((chunk_ptr, idx)) => {
                    &&& final(active).held matches Some(hf)
                    &&& chunk_ptr == spsc_active_chunk_ptr(self, final(active).cursor)
                    &&& (idx as int) < self.ring_layout().slots()
                    &&& idx == hf.front.index
                    &&& hf.front.claim.registry() == self.spsc_registry_id()
                    &&& hf.front.claim.record().ticket == old(reader)@.published
                }
                None => !final(reader)@.claimed(),
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek_select(
        &self,
    ) -> Option<(*mut crate::queues::chunk::Chunk<T, S>, usize)> {
        proof_decl! {
            let tracked (shared, _) = self.borrow_spsc_invariant();
            let ghost orig_view = view@;
            let tracked mut _head_cursor;
            let ghost _head_sample;
        }
        let head = {
            proof_with! {
                Tracked(shared), Tracked(&*reader), Tracked(&mut *view), Ghost(1u64)
                => (Tracked(_head_cursor), Ghost(_head_sample))
            }
            self.head_word()
                .sc_load_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
            }
            self.sc_slot_spsc(head)
        };
        if let Some((chunk_ptr, idx)) = slot_chunk {
            proof! {
                ThreadView::contains_trans(view@, _head_sample.after, orig_view);
                let tracked (_, registry) = self.borrow_spsc_invariant();
                let ghost cur_slots = spsc_active_slots(self, active.cursor);
                S::spsc_parked_front_claim_facts(
                    cur_slots, registry.id(), reader@.claim.unwrap(), view@,
                    active.held.unwrap().front,
                );
            }
            Some((chunk_ptr, idx))
        } else {
            proof! { ThreadView::contains_trans(view@, _head_sample.after, orig_view); }
            None
        }
    }

    /// Borrows the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked proof arguments share the borrow lifetime"
    )]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&'a mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&'a mut ViewSeen>
            -> claim: Tracked<Option<&'a SpscClaimed<S>>>
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@,
                result.is_some() && S::spsc_needs_word_loan(),
            ),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            old(active).held.is_some() ==> result.is_some(),
            result.is_some() == final(active).held.is_some(),
            result.is_some() == claim@.is_some(),
            match result {
                Some(r) => {
                    &&& final(active).held matches Some(hf)
                    &&& claim@ matches Some(c)
                    &&& *c == hf.front.claim
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == old(reader)@.published
                    &&& *r == S::item(c.record().payload)
                    &&& *r == S::spsc_readable_item(hf.front.readable)
                }
                None => !final(reader)@.claimed(),
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek<'a>(&'a self) -> Option<&'a T> {
        let selected = unsafe {
            proof_with! { Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view) }
            self.sc_peek_select()
        };
        proof_decl! {
            let tracked mut out_claim: Option<&'a SpscClaimed<S>> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = selected {
            proof_decl! {
                let tracked (shared, registry) = self.borrow_spsc_invariant();
                let ghost cur_slots = spsc_active_slots(self, active.cursor);
                let tracked active_ref: &'a SpscActiveFront<T, S> = &*active;
                let tracked share_ref: Option<&'a Frac<ChunkLease<T, S>>> =
                    if self.configuration().bounded_mode() {
                        None
                    } else {
                        let tracked c = active_ref.cursor.tracked_borrow();
                        ThreadView::contains_trans(view@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    };
                let tracked held_ref: &'a crate::queues::chunk::spsc_ops_types::SpscHeldFront<T, S> =
                    active_ref.held.tracked_borrow();
                let tracked view_ref: &'a ViewSeen = &*view;
                out_claim = Some(&held_ref.front.claim);
            }
            // SAFETY: `chunk_ptr` is the live current head chunk matched by `share_ref` / `bounded_chunk`.
            let slot = unsafe {
                proof_with! { Tracked(share_ref), Tracked(view_ref) }
                self.borrow_spsc_slot(chunk_ptr, idx)
            };
            // SAFETY: `held_ref` and `view_ref` stay live for `'a`.
            let item = verus_exec_expr! { unsafe {
                slot.peek_spsc(
                    Tracked(held_ref), Tracked(view_ref),
                    Ghost(*shared), Ghost(registry.id()), Ghost(cur_slots), Ghost(*reader),
                )
            } };
            Some(item)
        } else {
            None
        };
        proof_with! { |= Tracked(out_claim) }
        result
    }

    /// Hands up to `limit` elements to `consume`, stopping at an unavailable slot or before the
    /// first item `stop` accepts.
    ///
    /// The head is published at chunk boundaries and on return or unwind. If the consume callback
    /// panics, the element it was given is consumed and the rest stay queued.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[verus_spec(total =>
        with Tracked(active): Tracked<&mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> claims: Tracked<Map<int, SpscClaimed<S>>>
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
            forall |x: T| #[trigger] call_requires(*old(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*old(stop), (x,)),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            total <= limit,
            final(reader)@.published == old(reader)@.published + total as int,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            forall |x: T| #[trigger] call_requires(*final(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*final(stop), (x,)),
            forall |i: int| #[trigger] claims@.contains_key(i) <==> 0 <= i < total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let c = #[trigger] claims@[i];
                &&& c.registry() == self.spsc_registry_id()
                &&& c.record().ticket == old(reader)@.published + i
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_drain<F: FnMut(T), G: FnMut(&T) -> bool>(
        &self,
        consume: &mut F,
        stop: &mut G,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            let tracked (shared, _) = self.borrow_spsc_invariant();
            let ghost orig_view = view@;
            let ghost orig_pub = reader@.published;
            let tracked mut head_cursor;
            let ghost _head_sample;
            let tracked mut claims = Map::<int, SpscClaimed<S>>::tracked_empty();
        }
        let head = {
            proof_with! {
                Tracked(shared), Tracked(&*reader), Tracked(&mut *view), Ghost(limit)
                => (Tracked(head_cursor), Ghost(_head_sample))
            }
            self.head_word()
                .sc_load_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
        }
        let mut commit = HeadCommit {
            cell: self.head_word(),
            head,
        };
        let mut total = 0u64;
        verus_exec_expr! {
            while total < limit
                invariant
                    total <= limit,
                    view@.contains(orig_view),
                    head_cursor.valid(),
                    head_cursor.at(commit.head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == self.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == total,
                    head_cursor.position().limit == limit,
                    commit.cell.loc() == self.head_counter().loc(),
                    spsc_consumer_active(self, active.cursor, active.held, *reader, view@, false),
                    spsc_front_ticket(*reader) == orig_pub + total as int,
                    reader@.published <= spsc_front_ticket(*reader),
                    forall |x: T| #[trigger] call_requires(*consume, (x,)),
                    forall |x: &T| #[trigger] call_requires(*stop, (x,)),
                    forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int,
                    forall |i: int| 0 <= i < total as int ==> {
                        let c = #[trigger] claims[i];
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub + i
                    },
                decreases limit - total,
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns the active SPSC cursor.
                let more = unsafe {
                    Self::sc_drain_step(
                        self, consume, stop, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Ghost(orig_pub),
                    )
                };
                proof { ThreadView::contains_trans(view@, iter_view, orig_view); }
                if !more {
                    break;
                }
            }
        }
        proof_decl! {
            let ghost before_finish = view@;
            let tracked mut cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            if !self.configuration().bounded_mode() {
                let tracked ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                } = active.cursor.tracked_take();
                rmeta_opt = Some(rmeta);
                cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
            }
        }
        // SAFETY: Every slot strictly before `orig_pub + total` is retired.
        unsafe {
            proof_with! {
                Tracked(shared), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                Tracked(&mut *view), Ghost(orig_pub + total as int)
            }
            commit.finish::<S::Record, S::Vacancy, S::MarkerWord>();
        }
        proof! {
            ThreadView::contains_trans(view@, before_finish, orig_view);
            if !self.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    cursor_rest.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                let tracked next_c = ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                };
                let tracked proto = self.borrow_growing_protocol();
                next_c.valid_later(proto.consumer_park.constant(), before_finish, view@);
                active.cursor = Some(next_c);
            } else {
                ThreadView::contains_trans(view@, before_finish, self.initial_allocation_view().unwrap());
            }
            if active.held.is_some() {
                let tracked hf_val = active.held.tracked_take();
                let ghost slots = spsc_active_slots(self, active.cursor);
                let tracked (_, reg) = self.borrow_spsc_invariant();
                S::spsc_parked_front_valid_later(
                    slots, reg.id(), reader@.claim.unwrap(), before_finish, view@, hf_val.front,
                );
                active.held = Some(hf_val);
            }
        }
        proof_with! { |= Tracked(claims) }
        total
    }

    /// Moves up to `limit` elements into `sink`, stopping at an unavailable slot or a refusal.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[verus_spec(total =>
        with Tracked(active): Tracked<&mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Map<int, SpscClaimed<S>>>, Ghost<TransferTrace<T, K>>)
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
            old(sink).sink_ready(old(view)@),
            forall |x: &T| #[trigger] call_requires(*old(inspect), (x,)),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            total <= limit,
            final(reader)@.published == old(reader)@.published + total as int,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            final(sink).sink_ready(final(view)@),
            forall |x: &T| #[trigger] call_requires(*final(inspect), (x,)),
            forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let c = #[trigger] out.0@[i];
                &&& c.registry() == self.spsc_registry_id()
                &&& c.record().ticket == old(reader)@.published + i
            },
            sink_transferred(
                *old(sink),
                *final(sink),
                Seq::new(total as nat, |i: int| S::item(out.0@[i].record().payload)),
                out.1@,
            ),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_transfer<K: Sink<T>, I: FnMut(&T)>(
        &self,
        sink: &mut K,
        inspect: &mut I,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            let tracked (shared, _) = self.borrow_spsc_invariant();
            let ghost orig_view = view@;
            let ghost orig_pub = reader@.published;
            let ghost orig_sink = *sink;
            let ghost mut trace_states = seq![*sink];
            let ghost mut trace_views = Seq::<(ThreadView, ThreadView)>::empty();
            let ghost mut trace_refused: Option<(T, ThreadView, ThreadView)> = None;
            let tracked mut head_cursor;
            let ghost _head_sample;
            let tracked mut claims = Map::<int, SpscClaimed<S>>::tracked_empty();
        }
        let head = {
            proof_with! {
                Tracked(shared), Tracked(&*reader), Tracked(&mut *view), Ghost(limit)
                => (Tracked(head_cursor), Ghost(_head_sample))
            }
            self.head_word()
                .sc_load_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        proof! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
            sink.sink_ready_later(orig_view, view@);
        }
        let mut commit = HeadCommit {
            cell: self.head_word(),
            head,
        };
        let mut total = 0u64;
        verus_exec_expr! {
            while total < limit
                invariant_except_break
                    trace_refused.is_none(),
                    sink_transferred(
                        orig_sink,
                        *sink,
                        Seq::new(total as nat, |i: int| S::item(claims[i].record().payload)),
                        TransferTrace { states: trace_states, step_views: trace_views, refused: None },
                    ),
                invariant
                    total <= limit,
                    view@.contains(orig_view),
                    head_cursor.valid(),
                    head_cursor.at(commit.head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == self.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == total,
                    head_cursor.position().limit == limit,
                    commit.cell.loc() == self.head_counter().loc(),
                    spsc_consumer_active(self, active.cursor, active.held, *reader, view@, false),
                    spsc_front_ticket(*reader) == orig_pub + total as int,
                    reader@.published <= spsc_front_ticket(*reader),
                    sink.sink_ready(view@),
                    forall |x: &T| #[trigger] call_requires(*inspect, (x,)),
                    forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int,
                    forall |i: int| 0 <= i < total as int ==> {
                        let c = #[trigger] claims[i];
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub + i
                    },
                ensures
                    sink_transferred(
                        orig_sink,
                        *sink,
                        Seq::new(total as nat, |i: int| S::item(claims[i].record().payload)),
                        TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused },
                    ),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                let ghost iter_total = total;
                // SAFETY: The sole consumer owns the active SPSC cursor.
                let (more, _step) = unsafe {
                    Self::sc_transfer_step(
                        self, sink, inspect, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Ghost(orig_pub),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    match _step@ {
                        TransferStep::Empty => {}
                        TransferStep::Accepted { accepted_before, accepted_after } => {
                            trace_states = trace_states.push(*sink);
                            trace_views = trace_views.push((accepted_before, accepted_after));
                            assert(trace_views[iter_total as int] == (accepted_before, accepted_after));
                        }
                        TransferStep::Refused { refused_item, refused_before, refused_after } => {
                            trace_refused = Some((refused_item, refused_before, refused_after));
                        }
                    }
                }
                if !more {
                    break;
                }
            }
        }
        proof_decl! {
            let ghost before_finish = view@;
            let tracked mut cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            if !self.configuration().bounded_mode() {
                let tracked ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                } = active.cursor.tracked_take();
                rmeta_opt = Some(rmeta);
                cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
            }
        }
        // SAFETY: Every slot strictly before `orig_pub + total` is retired.
        unsafe {
            proof_with! {
                Tracked(shared), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                Tracked(&mut *view), Ghost(orig_pub + total as int)
            }
            commit.finish::<S::Record, S::Vacancy, S::MarkerWord>();
        }
        proof! {
            ThreadView::contains_trans(view@, before_finish, orig_view);
            sink.sink_ready_later(before_finish, view@);
            if !self.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    cursor_rest.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                let tracked next_c = ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                };
                let tracked proto = self.borrow_growing_protocol();
                next_c.valid_later(proto.consumer_park.constant(), before_finish, view@);
                active.cursor = Some(next_c);
            } else {
                ThreadView::contains_trans(view@, before_finish, self.initial_allocation_view().unwrap());
            }
            if active.held.is_some() {
                let tracked hf_val = active.held.tracked_take();
                let ghost slots = spsc_active_slots(self, active.cursor);
                let tracked (_, reg) = self.borrow_spsc_invariant();
                S::spsc_parked_front_valid_later(
                    slots, reg.id(), reader@.claim.unwrap(), before_finish, view@, hf_val.front,
                );
                active.held = Some(hf_val);
            }
        }
        proof_with! { |= (Tracked(claims), Ghost(TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused })) }
        total
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScDrainStep<T, S> for Core<T, S> {
    #[inline(always)]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool>(
        core: &Core<T, S>,
        consume: &mut F,
        stop: &mut G,
        head: &mut i64,
        total: &mut u64,
        _limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut ErasedSpscActiveFront<T, S>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _orig_published: Ghost<int>,
    ) -> bool {
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let ghost orig_pub = _orig_published@;
            let ghost start_view = view@;
            let ghost cur_total = *total;
            let tracked (shared, registry) = core.borrow_spsc_invariant();
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
            }
            core.sc_slot_spsc(*head)
        }) else {
            return false;
        };
        let should_stop = {
            proof_decl! {
                let ghost cur_slots = spsc_active_slots(core, active.cursor);
                let tracked active_ref = &*active;
                let tracked share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if core.configuration().bounded_mode() {
                        None
                    } else {
                        let tracked c = active_ref.cursor.tracked_borrow();
                        ThreadView::contains_trans(view@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    };
                let tracked held_ref = active_ref.held.tracked_borrow();
                let tracked view_ref = &*view;
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(share_ref), Tracked(view_ref) }
                core.borrow_spsc_slot(chunk_ptr, idx)
            };
            // SAFETY: `held_ref` and `view_ref` stay live through `stop`.
            let item_ref = verus_exec_expr! { unsafe {
                slot.peek_spsc(
                    Tracked(held_ref), Tracked(view_ref),
                    Ghost(*shared), Ghost(registry.id()), Ghost(cur_slots), Ghost(*reader),
                )
            } };
            stop(item_ref)
        };
        proof! {
            let tracked restore_credit = create_open_invariant_credit();
            core.restore_active_word_loan(&mut *active, &mut *reader, view@, restore_credit);
        }
        if should_stop {
            return false;
        }
        proof_decl! {
            let ghost after_sel = view@;
            let ghost cur_slots = spsc_active_slots(core, active.cursor);
            let tracked held = active.held.tracked_take();
            S::spsc_parked_front_claim_facts(
                cur_slots, registry.id(), reader@.claim.unwrap(), after_sel, held.front,
            );
            let tracked mut cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            if !core.configuration().bounded_mode() {
                let tracked ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                } = active.cursor.tracked_take();
                ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                rmeta_opt = Some(rmeta);
                inst_opt = Some(instance.clone());
                cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
            }
            let tracked share_ref: Option<&Frac<ChunkLease<T, S>>> = if core.configuration().bounded_mode() {
                None
            } else {
                Some(&cursor_rest.tracked_borrow().1)
            };
        }
        // SAFETY: `chunk_ptr` is the live current head chunk.
        let slot = unsafe {
            proof_with! { Tracked(share_ref), Tracked(&*view) }
            core.borrow_spsc_slot(chunk_ptr, idx)
        };
        // SAFETY: The sole consumer owns the claimed front slot.
        let (item, _claim) = verus_exec_expr! { unsafe {
            slot.take_spsc_poll(
                Tracked(shared), Tracked(registry), Tracked(&mut *reader),
                Tracked(&mut rmeta_opt), Tracked(inst_opt), Tracked(held),
                Tracked(&mut *view), Ghost(cur_slots),
            )
        } };
        proof! {
            ThreadView::contains_trans(view@, after_sel, start_view);
            if !core.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    cursor_rest.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                let tracked next_c = ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                };
                let tracked proto = core.borrow_growing_protocol();
                next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                active.cursor = Some(next_c);
            } else {
                ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
            }
        }
        *head = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_advance::<true>(*head)
        };
        *total = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_accept(*total)
        };
        consume(item);
        proof! {
            assert(_claim@.registry() == core.spsc_registry_id());
            assert(_claim@.record().ticket == orig_pub + cur_total as int);
            claims.tracked_insert(cur_total as int, _claim.get());
        }
        true
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScTransferStep<T, S> for Core<T, S> {
    #[inline(always)]
    #[allow(
        clippy::unnecessary_unwrap,
        reason = "avoid guarded enum-move resolution assume in VIR"
    )]
    unsafe fn sc_transfer_step<K: Sink<T>, I: FnMut(&T)>(
        core: &Core<T, S>,
        sink: &mut K,
        inspect: &mut I,
        head: &mut i64,
        total: &mut u64,
        _limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut ErasedSpscActiveFront<T, S>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _orig_published: Ghost<int>,
    ) -> (bool, Ghost<TransferStep<T>>) {
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let ghost orig_pub = _orig_published@;
            let ghost start_view = view@;
            let ghost cur_total = *total;
            let tracked (shared, registry) = core.borrow_spsc_invariant();
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
            }
            core.sc_slot_spsc(*head)
        }) else {
            proof! { sink.sink_ready_later(start_view, view@); }
            return (false, verus_exec_expr! { Ghost(TransferStep::Empty) });
        };
        {
            proof_decl! {
                let ghost cur_slots = spsc_active_slots(core, active.cursor);
                let tracked active_ref = &*active;
                let tracked share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if core.configuration().bounded_mode() {
                        None
                    } else {
                        let tracked c = active_ref.cursor.tracked_borrow();
                        ThreadView::contains_trans(view@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    };
                let tracked held_ref = active_ref.held.tracked_borrow();
                let tracked view_ref = &*view;
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(share_ref), Tracked(view_ref) }
                core.borrow_spsc_slot(chunk_ptr, idx)
            };
            // SAFETY: `held_ref` and `view_ref` stay live through `inspect`.
            let item_ref = verus_exec_expr! { unsafe {
                slot.peek_spsc(
                    Tracked(held_ref), Tracked(view_ref),
                    Ghost(*shared), Ghost(registry.id()), Ghost(cur_slots), Ghost(*reader),
                )
            } };
            inspect(item_ref);
        }
        proof! {
            let tracked restore_credit = create_open_invariant_credit();
            core.restore_active_word_loan(&mut *active, &mut *reader, view@, restore_credit);
        }
        proof_decl! {
            let ghost after_sel = view@;
            let ghost cur_slots = spsc_active_slots(core, active.cursor);
            let tracked held = active.held.tracked_take();
            S::spsc_parked_front_claim_facts(
                cur_slots, registry.id(), reader@.claim.unwrap(), after_sel, held.front,
            );
            let tracked mut cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_take: Option<SpscTicketInstance> = None;
            let tracked mut inst_finish: Option<SpscTicketInstance> = None;
            if !core.configuration().bounded_mode() {
                let tracked ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                } = active.cursor.tracked_take();
                ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                rmeta_opt = Some(rmeta);
                inst_take = Some(instance.clone());
                inst_finish = Some(instance.clone());
                cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
            }
            let tracked share_ref: Option<&Frac<ChunkLease<T, S>>> = if core.configuration().bounded_mode() {
                None
            } else {
                Some(&cursor_rest.tracked_borrow().1)
            };
        }
        // SAFETY: `chunk_ptr` is the live current head chunk.
        let slot = unsafe {
            proof_with! { Tracked(share_ref), Tracked(&*view) }
            core.borrow_spsc_slot(chunk_ptr, idx)
        };
        // SAFETY: The sole consumer owns the claimed front slot.
        let (item, _taken) = verus_exec_expr! { unsafe {
            slot.take_spsc_transfer(
                Tracked(shared), Tracked(registry), Tracked(&mut *reader),
                Tracked(&mut rmeta_opt), Tracked(inst_take), Tracked(held),
                Tracked(&mut *view), Ghost(cur_slots),
            )
        } };
        proof! {
            let ghost after_take = view@;
            ThreadView::contains_trans(after_take, after_sel, start_view);
            sink.sink_ready_later(start_view, after_take);
        }
        // Advance before pushing, so a sink that panics has consumed the element and nothing else.
        *head = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_advance::<true>(*head)
        };
        proof_decl! { let ghost before_push = view@; }
        let pushed = {
            proof_with! { Tracked(&mut *view) }
            sink.push(item)
        };
        if pushed.is_ok() {
            proof_decl! { let ghost after_push = view@; }
            proof! {
                ThreadView::contains_trans(view@, before_push, _taken@.seen);
                ThreadView::contains_trans(view@, before_push, reader@.seen);
                ThreadView::contains_trans(view@, before_push, after_sel);
                ThreadView::contains_trans(view@, after_sel, start_view);
                let tracked retire_credit = create_open_invariant_credit();
                let tracked claim = S::retire_spsc_transfer(
                    shared, registry, &mut *reader, &mut rmeta_opt, inst_finish,
                    _taken.get(), retire_credit, cur_slots, view@,
                );
                if !core.configuration().bounded_mode() {
                    let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                        cursor_rest.tracked_unwrap();
                    let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                    let tracked next_c = ConsumerCursor {
                        head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                    };
                    let tracked proto = core.borrow_growing_protocol();
                    next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                    active.cursor = Some(next_c);
                } else {
                    ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
                }
                claims.tracked_insert(cur_total as int, claim);
            }
            *total = {
                proof_with! { Tracked(&mut *head_cursor) }
                QueueWord::sc_accept(*total)
            };
            (
                true,
                verus_exec_expr! { Ghost(TransferStep::Accepted { accepted_before: before_push, accepted_after: after_push }) },
            )
        } else {
            let item = pushed.unwrap_err();
            proof_decl! {
                let ghost after_push = view@;
                let ghost refused_item = item;
                ThreadView::contains_trans(after_push, before_push, _taken@.seen);
                ThreadView::contains_trans(after_push, before_push, reader@.seen);
                ThreadView::contains_trans(after_push, before_push, after_sel);
            }
            // Nothing else touches this slot while the head stays put: return the element to it.
            // SAFETY: The sole consumer owns the taken front slot.
            verus_exec_expr! { unsafe {
                slot.republish_spsc_transfer(
                    item, Tracked(shared), Tracked(registry), Tracked(&mut *reader),
                    Tracked(&mut rmeta_opt), Tracked(inst_finish), _taken,
                    Tracked(&mut *view), Ghost(cur_slots),
                );
            } }
            proof! {
                ThreadView::contains_trans(view@, after_push, before_push);
                ThreadView::contains_trans(view@, before_push, after_sel);
                ThreadView::contains_trans(view@, after_sel, start_view);
                sink.sink_ready_later(after_push, view@);
                if !core.configuration().bounded_mode() {
                    let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                        cursor_rest.tracked_unwrap();
                    let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                    let tracked next_c = ConsumerCursor {
                        head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                    };
                    let tracked proto = core.borrow_growing_protocol();
                    next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                    active.cursor = Some(next_c);
                } else {
                    ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
                }
            }
            *head = {
                proof_with! { Tracked(&mut *head_cursor) }
                QueueWord::sc_restore(*head)
            };
            (
                false,
                verus_exec_expr! { Ghost(TransferStep::Refused { refused_item, refused_before: before_push, refused_after: after_push }) },
            )
        }
    }
}
