// verus: proven
//! Verified single-consumer poll, peek, drain, transfer, and size operations on [`Core`].

use super::super::trusted_drop::{HeadCommit, forget_head_commit};
use super::{Core, SlotStorage};
use crate::queues::SpscEmptyObs;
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
use crate::queues::queue::role_types::{SpscDrainTrace, SpscInspectTrace};
#[cfg(verus_keep_ghost)]
use crate::queues::queue::sink::{TransferTrace, sink_transferred};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{GrowingReaderMeta, GrowingReaderToken};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::EmptyObservation;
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

/// Ghost outcome of a single SPSC drain step (tuple variants avoid shared VIR field names).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
#[allow(dead_code, reason = "proof-only step tag erased from native builds")]
ghost enum DrainStep<T, F, G> {
    Empty,
    Stopped {
        stop_s0: G,
        stop_item: T,
        stop_s1: G,
    },
    Consumed {
        cons_s0: G,
        cons_item: T,
        cons_s1: G,
        cons_c0: F,
        cons_c1: F,
    },
}

type DrainStepResult<T, F, G> = (bool, Ghost<DrainStep<T, F, G>>, Tracked<Option<SpscEmptyObs>>);
type TransferStepResult<T, I> = (
    bool,
    Ghost<TransferStep<T>>,
    Ghost<Option<(I, T, I)>>,
    Tracked<Option<SpscEmptyObs>>,
);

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
    ) -> (res: DrainStepResult<T, F, G>)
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
            res.0 == (res.1@ is Consumed),
            res.0 ==> *final(total) == *old(total) + 1 && final(active).held.is_none() && !final(reader)@.republished,
            !res.0 ==> *final(total) == *old(total),
            (old(active).held.is_some() || old(reader)@.republished) ==> !(res.1@ is Empty),
            res.1@ is Empty ==> {
                &&& *final(consume) == *old(consume)
                &&& *final(stop) == *old(stop)
                &&& final(active).held.is_none()
                &&& !final(reader)@.republished
                &&& res.2@ matches Some(e)
                    && e.registry() == core.spsc_registry_id()
                    && e.ticket() == orig_published + *old(total) as int
                    && e.observed_from().contains(old(view)@)
                    && final(view)@.contains(e.observed_from())
            },
            res.1@ matches DrainStep::Stopped { stop_s0, stop_item, stop_s1 } ==> {
                &&& res.2@.is_none()
                &&& *final(consume) == *old(consume)
                &&& stop_s0 == *old(stop) && stop_s1 == *final(stop) && stop_s1 == stop_s0
                &&& final(active).held matches Some(hf)
                    && S::item(hf.front.claim.record().payload) == stop_item
            },
            res.1@ matches DrainStep::Stopped { stop_item, .. } ==>
                exists |v: &T| *v == stop_item && #[trigger] call_ensures(*old(stop), (v,), true),
            res.1@ matches DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 } ==> {
                &&& res.2@.is_none()
                &&& cons_s0 == *old(stop) && cons_s1 == *final(stop) && cons_s1 == cons_s0
                &&& cons_c0 == *old(consume) && cons_c1 == *final(consume) && cons_c1 == cons_c0
                &&& cons_item == S::item(final(claims)[*old(total) as int].record().payload)
                &&& call_ensures(cons_c0, (cons_item,), ())
            },
            res.1@ matches DrainStep::Consumed { cons_item, .. } ==>
                exists |v: &T| *v == cons_item && #[trigger] call_ensures(*old(stop), (v,), false),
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
    ) -> (res: TransferStepResult<T, I>)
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
            res.0 ==> *final(total) == *old(total) + 1 && !final(reader)@.republished,
            !res.0 ==> *final(total) == *old(total),
            (old(active).held.is_some() || old(reader)@.republished) ==> !(res.1@ is Empty),
            match res.1@ {
                TransferStep::Empty => {
                    &&& *final(sink) == *old(sink)
                    &&& *final(inspect) == *old(inspect)
                    &&& !final(reader)@.republished
                    &&& res.2@.is_none()
                    &&& res.3@ matches Some(e)
                        && e.registry() == core.spsc_registry_id()
                        && e.ticket() == orig_published + *old(total) as int
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                }
                TransferStep::Accepted { accepted_before, accepted_after } => {
                    &&& res.3@.is_none()
                    &&& accepted_after.contains(accepted_before)
                    &&& final(view)@.contains(accepted_after)
                    &&& K::sink_accepted(
                        old(sink), final(sink),
                        S::item(final(claims)[*old(total) as int].record().payload),
                        accepted_before, accepted_after,
                    )
                    &&& res.2@ matches Some(ins)
                        && ins.0 == *old(inspect)
                        && ins.2 == *final(inspect)
                        && ins.2 == ins.0
                        && ins.1 == S::item(final(claims)[*old(total) as int].record().payload)
                        && (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                }
                TransferStep::Refused { refused_item, refused_before, refused_after } => {
                    &&& res.3@.is_none()
                    &&& final(reader)@.republished
                    &&& refused_after.contains(refused_before)
                    &&& final(view)@.contains(refused_after)
                    &&& K::sink_refused(old(sink), final(sink), refused_item, refused_before, refused_after)
                    &&& res.2@ matches Some(ins)
                        && ins.0 == *old(inspect)
                        && ins.2 == *final(inspect)
                        && ins.2 == ins.0
                        && ins.1 == refused_item
                        && (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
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
            -> out: (Tracked<Option<SpscClaimed<S>>>, Tracked<Option<EmptyObservation>>)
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
            !final(reader)@.republished,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            (old(active).held.is_some() || old(reader)@.republished) ==> result.is_some(),
            result.is_some() == out.0@.is_some(),
            result.is_none() == out.1@.is_some(),
            match result {
                Some(v) => {
                    &&& final(reader)@.published == old(reader)@.published + 1
                    &&& out.0@ matches Some(c)
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == old(reader)@.published
                    &&& S::item(c.record().payload) == v
                }
                None => {
                    &&& old(active).held.is_none()
                    &&& !old(reader)@.republished
                    &&& final(reader)@.published == old(reader)@.published
                    &&& out.1@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == old(reader)@.published
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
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
        proof_decl! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
            let tracked sel_empty;
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(false)
                => Tracked(sel_empty)
            }
            self.sc_slot_spsc(head)
        };
        proof_decl! {
            let tracked mut out_claim: Option<SpscClaimed<S>> = None;
            let tracked mut out_empty: Option<EmptyObservation> = None;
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
            proof! {
                let tracked e = sel_empty.tracked_unwrap();
                ThreadView::contains_trans(e.observed_from(), _head_sample.after, orig_view);
                ThreadView::contains_trans(view@, _head_sample.after, orig_view);
                out_empty = Some(e);
            }
            None
        };
        proof_with! { |= (Tracked(out_claim), Tracked(out_empty)) }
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
            -> empty: Tracked<Option<EmptyObservation>>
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
            (old(active).held.is_some() || old(reader)@.republished) ==> selected.is_some(),
            selected.is_some() == final(active).held.is_some(),
            selected.is_none() == empty@.is_some(),
            !final(reader)@.republished,
            match selected {
                Some((chunk_ptr, idx)) => {
                    &&& final(active).held matches Some(hf)
                    &&& chunk_ptr == spsc_active_chunk_ptr(self, final(active).cursor)
                    &&& (idx as int) < self.ring_layout().slots()
                    &&& idx == hf.front.index
                    &&& hf.front.claim.registry() == self.spsc_registry_id()
                    &&& hf.front.claim.record().ticket == old(reader)@.published
                }
                None => {
                    &&& !final(reader)@.claimed()
                    &&& empty@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == old(reader)@.published
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                }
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
        proof_decl! {
            spsc_consumer_active_later(self, active.cursor, active.held, *reader, orig_view, view@, false);
            let tracked sel_empty;
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            self.sc_slot_spsc(head)
        };
        proof_decl! {
            let tracked mut out_empty: Option<EmptyObservation> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = slot_chunk {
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
            proof! {
                let tracked e = sel_empty.tracked_unwrap();
                ThreadView::contains_trans(e.observed_from(), _head_sample.after, orig_view);
                ThreadView::contains_trans(view@, _head_sample.after, orig_view);
                out_empty = Some(e);
            }
            None
        };
        proof_with! { |= Tracked(out_empty) }
        result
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
            -> out: (Tracked<Option<&'a SpscClaimed<S>>>, Tracked<Option<EmptyObservation>>)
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
            (old(active).held.is_some() || old(reader)@.republished) ==> result.is_some(),
            result.is_some() == final(active).held.is_some(),
            result.is_some() == out.0@.is_some(),
            result.is_none() == out.1@.is_some(),
            !final(reader)@.republished,
            match result {
                Some(r) => {
                    &&& final(active).held matches Some(hf)
                    &&& out.0@ matches Some(c)
                    &&& *c == hf.front.claim
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == old(reader)@.published
                    &&& *r == S::item(c.record().payload)
                    &&& *r == S::spsc_readable_item(hf.front.readable)
                }
                None => {
                    &&& !final(reader)@.claimed()
                    &&& out.1@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == old(reader)@.published
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek<'a>(&'a self) -> Option<&'a T> {
        proof_decl! { let tracked sel_empty; }
        let selected = unsafe {
            proof_with! { Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view) => Tracked(sel_empty) }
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
        proof_with! { |= (Tracked(out_claim), Tracked(sel_empty)) }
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
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<SpscDrainTrace<T, F, G>>,
                Tracked<Option<EmptyObservation>>,
            )
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*old(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(stop), (x,))),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            total <= limit,
            final(reader)@.published == old(reader)@.published + total as int,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*final(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*final(stop), (x,))),
            forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let c = #[trigger] out.0@[i];
                &&& c.registry() == self.spsc_registry_id()
                &&& c.record().ticket == old(reader)@.published + i
            },
            out.1@.deliveries.len() == total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let d = #[trigger] out.1@.deliveries[i];
                &&& d.0 == if i == 0 { *old(consume) } else { out.1@.deliveries[i - 1].2 }
                &&& d.0 == *old(consume)
                &&& d.2 == *old(consume)
                &&& d.1 == S::item(out.0@[i].record().payload)
                &&& call_ensures(d.0, (d.1,), ())
            },
            total as int <= out.1@.checked.len() <= total as int + 1,
            limit == 0 ==> out.1@.checked.len() == 0,
            total == limit ==> out.1@.checked.len() == total as int,
            forall |i: int| 0 <= i < out.1@.checked.len() ==> {
                let c = #[trigger] out.1@.checked[i];
                &&& c.0 == if i == 0 { *old(stop) } else { out.1@.checked[i - 1].3 }
                &&& c.0 == *old(stop)
                &&& c.3 == *old(stop)
                &&& c.2 == (i == total as int)
                &&& (exists |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2))
                &&& (i < total as int ==> c.1 == S::item(out.0@[i].record().payload))
            },
            out.1@.checked.len() == total as int + 1 ==> {
                &&& total < limit
                &&& out.1@.checked[total as int].2
                &&& final(active).held matches Some(hf)
                    && S::item(hf.front.claim.record().payload) == out.1@.checked[total as int].1
            },
            out.2@.is_some() <==> (total < limit && out.1@.checked.len() == total as int),
            out.2@ matches Some(e) ==> {
                &&& e.registry() == self.spsc_registry_id()
                &&& e.ticket() == old(reader)@.published + total as int
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
                &&& final(active).held.is_none()
                &&& !final(reader)@.republished
            },
            (limit > 0 && (old(active).held.is_some() || old(reader)@.republished))
                ==> (total > 0 || out.1@.checked.len() == 1),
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
            let ghost orig_consume = *consume;
            let ghost orig_stop = *stop;
            let ghost orig_front_ready = active.held.is_some() || reader@.republished;
            let ghost mut deliveries = Seq::<(F, T, F)>::empty();
            let ghost mut checked = Seq::<(G, T, bool, G)>::empty();
            let tracked mut empty_obs: Option<EmptyObservation> = None;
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
                invariant_except_break
                    empty_obs.is_none(),
                    checked.len() == total as int,
                    total == 0 ==> (active.held.is_some() || reader@.republished) == orig_front_ready,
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
                    limit == 0 || (forall |x: T| #[trigger] call_requires(*consume, (x,))),
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*stop, (x,))),
                    forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int,
                    forall |i: int| 0 <= i < total as int ==> {
                        let c = #[trigger] claims[i];
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub + i
                    },
                    deliveries.len() == total as int,
                    *consume == orig_consume,
                    *consume == if total == 0 { orig_consume } else { deliveries[total as int - 1].2 },
                    forall |i: int| 0 <= i < total as int ==> {
                        let d = #[trigger] deliveries[i];
                        &&& d.0 == if i == 0 { orig_consume } else { deliveries[i - 1].2 }
                        &&& d.0 == orig_consume
                        &&& d.2 == orig_consume
                        &&& d.1 == S::item(claims[i].record().payload)
                        &&& call_ensures(d.0, (d.1,), ())
                    },
                    total as int <= checked.len() <= total as int + 1,
                    limit == 0 ==> checked.len() == 0,
                    total == limit ==> checked.len() == total as int,
                    *stop == orig_stop,
                    *stop == if checked.len() == 0 { orig_stop } else { checked[checked.len() - 1].3 },
                    forall |i: int| 0 <= i < checked.len() ==> {
                        let c = #[trigger] checked[i];
                        &&& c.0 == if i == 0 { orig_stop } else { checked[i - 1].3 }
                        &&& c.0 == orig_stop
                        &&& c.3 == orig_stop
                        &&& c.2 == (i == total as int)
                        &&& (exists |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2))
                        &&& (i < total as int ==> c.1 == S::item(claims[i].record().payload))
                    },
                    checked.len() == total as int + 1 ==> {
                        &&& total < limit
                        &&& checked[total as int].2
                        &&& active.held matches Some(hf)
                            && S::item(hf.front.claim.record().payload) == checked[total as int].1
                    },
                    empty_obs matches Some(e) ==> {
                        &&& total < limit
                        &&& checked.len() == total as int
                        &&& e.registry() == self.spsc_registry_id()
                        &&& e.ticket() == orig_pub + total as int
                        &&& e.observed_from().contains(orig_view)
                        &&& view@.contains(e.observed_from())
                        &&& active.held.is_none()
                        &&& !reader@.republished
                    },
                ensures
                    empty_obs.is_some() <==> (total < limit && checked.len() == total as int),
                    (limit > 0 && orig_front_ready) ==> (total > 0 || checked.len() == 1),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                let ghost iter_total = total;
                // SAFETY: The sole consumer owns the active SPSC cursor.
                let (more, _step, _step_empty) = unsafe {
                    Self::sc_drain_step(
                        self, consume, stop, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Ghost(orig_pub),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    match _step@ {
                        DrainStep::Empty => {
                            let tracked e = _step_empty.get().tracked_unwrap();
                            ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                            empty_obs = Some(e);
                        }
                        DrainStep::Stopped { stop_s0, stop_item, stop_s1 } => {
                            checked = checked.push((stop_s0, stop_item, true, stop_s1));
                            assert(checked[iter_total as int] == (stop_s0, stop_item, true, stop_s1));
                            let ghost v = choose |v: &T| *v == stop_item && #[trigger] call_ensures(stop_s0, (v,), true);
                            assert(*v == checked[iter_total as int].1
                                && call_ensures(checked[iter_total as int].0, (v,), checked[iter_total as int].2));
                        }
                        DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 } => {
                            checked = checked.push((cons_s0, cons_item, false, cons_s1));
                            deliveries = deliveries.push((cons_c0, cons_item, cons_c1));
                            assert(checked[iter_total as int] == (cons_s0, cons_item, false, cons_s1));
                            assert(deliveries[iter_total as int] == (cons_c0, cons_item, cons_c1));
                            let ghost v = choose |v: &T| *v == cons_item && #[trigger] call_ensures(cons_s0, (v,), false);
                            assert(*v == checked[iter_total as int].1
                                && call_ensures(checked[iter_total as int].0, (v,), checked[iter_total as int].2));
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
            if let Some(e) = &empty_obs {
                ThreadView::contains_trans(view@, before_finish, e.observed_from());
            }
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
        proof_with! { |= (Tracked(claims), Ghost(SpscDrainTrace { deliveries, checked }), Tracked(empty_obs)) }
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
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<TransferTrace<T, K>>,
                Ghost<SpscInspectTrace<T, I>>,
                Tracked<Option<EmptyObservation>>,
            )
        requires
            spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), old(view)@, false,
            ),
            old(reader)@.published == spsc_front_ticket(*old(reader)),
            old(sink).sink_ready(old(view)@),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(inspect), (x,))),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
            ),
            total <= limit,
            final(reader)@.published == old(reader)@.published + total as int,
            final(reader)@.published == spsc_front_ticket(*final(reader)),
            final(sink).sink_ready(final(view)@),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*final(inspect), (x,))),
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
            forall |i: int| 0 <= i < total as int ==>
                final(view)@.contains((#[trigger] out.1@.step_views[i]).1),
            out.1@.refused matches Some((_, _, rv1)) ==> final(view)@.contains(rv1),
            out.1@.refused.is_some() ==> total < limit && final(reader)@.republished,
            out.3@.is_some() <==> (total < limit && out.1@.refused.is_none()),
            out.3@ matches Some(e) ==> {
                &&& e.registry() == self.spsc_registry_id()
                &&& e.ticket() == old(reader)@.published + total as int
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
                &&& final(active).held.is_none()
                &&& !final(reader)@.republished
            },
            (limit > 0 && (old(active).held.is_some() || old(reader)@.republished))
                ==> (total > 0 || out.1@.refused.is_some()),
            out.2@.inspected.len() == total as int + (if out.1@.refused.is_some() { 1int } else { 0int }),
            forall |i: int| 0 <= i < out.2@.inspected.len() ==> {
                let ins = #[trigger] out.2@.inspected[i];
                &&& ins.0 == if i == 0 { *old(inspect) } else { out.2@.inspected[i - 1].2 }
                &&& ins.0 == *old(inspect)
                &&& ins.2 == *old(inspect)
                &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                &&& (i < total as int ==> ins.1 == S::item(out.0@[i].record().payload))
                &&& (i == total as int ==> (out.1@.refused matches Some((ri, _, _)) && ins.1 == ri))
            },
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
            let ghost orig_inspect = *inspect;
            let ghost orig_front_ready = active.held.is_some() || reader@.republished;
            let ghost mut trace_states = seq![*sink];
            let ghost mut trace_views = Seq::<(ThreadView, ThreadView)>::empty();
            let ghost mut trace_refused: Option<(T, ThreadView, ThreadView)> = None;
            let ghost mut inspected = Seq::<(I, T, I)>::empty();
            let tracked mut empty_obs: Option<EmptyObservation> = None;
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
                    empty_obs.is_none(),
                    inspected.len() == total as int,
                    total == 0 ==> (active.held.is_some() || reader@.republished) == orig_front_ready,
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
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*inspect, (x,))),
                    forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int,
                    forall |i: int| 0 <= i < total as int ==> {
                        let c = #[trigger] claims[i];
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub + i
                    },
                    trace_views.len() == total as int,
                    forall |i: int| 0 <= i < total as int ==>
                        view@.contains((#[trigger] trace_views[i]).1),
                    trace_refused matches Some((_, _, rv1)) ==> view@.contains(rv1),
                    trace_refused.is_some() ==> total < limit && reader@.republished,
                    inspected.len() == total as int + (if trace_refused.is_some() { 1int } else { 0int }),
                    *inspect == orig_inspect,
                    *inspect == if inspected.len() == 0 { orig_inspect } else { inspected[inspected.len() - 1].2 },
                    forall |i: int| 0 <= i < inspected.len() ==> {
                        let ins = #[trigger] inspected[i];
                        &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
                        &&& ins.0 == orig_inspect
                        &&& ins.2 == orig_inspect
                        &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                        &&& (i < total as int ==> ins.1 == S::item(claims[i].record().payload))
                        &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
                    },
                    empty_obs matches Some(e) ==> {
                        &&& total < limit
                        &&& trace_refused.is_none()
                        &&& e.registry() == self.spsc_registry_id()
                        &&& e.ticket() == orig_pub + total as int
                        &&& e.observed_from().contains(orig_view)
                        &&& view@.contains(e.observed_from())
                        &&& active.held.is_none()
                        &&& !reader@.republished
                    },
                ensures
                    sink_transferred(
                        orig_sink,
                        *sink,
                        Seq::new(total as nat, |i: int| S::item(claims[i].record().payload)),
                        TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused },
                    ),
                    empty_obs.is_some() <==> (total < limit && trace_refused.is_none()),
                    (limit > 0 && orig_front_ready) ==> (total > 0 || trace_refused.is_some()),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                let ghost iter_total = total;
                let ghost prior_inspected = inspected;
                let ghost prior_claims = claims;
                // SAFETY: The sole consumer owns the active SPSC cursor.
                let (more, _step, _step_ins, _step_empty) = unsafe {
                    Self::sc_transfer_step(
                        self, sink, inspect, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Ghost(orig_pub),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    assert forall |i: int| 0 <= i < iter_total as int implies
                        view@.contains((#[trigger] trace_views[i]).1) by {
                        ThreadView::contains_trans(view@, iter_view, trace_views[i].1);
                    };
                    match _step@ {
                        TransferStep::Empty => {
                            let tracked e = _step_empty.get().tracked_unwrap();
                            ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                            empty_obs = Some(e);
                        }
                        TransferStep::Accepted { accepted_before, accepted_after } => {
                            trace_states = trace_states.push(*sink);
                            trace_views = trace_views.push((accepted_before, accepted_after));
                            inspected = inspected.push(_step_ins@.unwrap());
                            assert(trace_views[iter_total as int] == (accepted_before, accepted_after));
                            assert(inspected[iter_total as int] == _step_ins@.unwrap());
                            assert forall |i: int| 0 <= i < inspected.len() implies ({
                                let ins = #[trigger] inspected[i];
                                &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
                                &&& ins.0 == orig_inspect
                                &&& ins.2 == orig_inspect
                                &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                                &&& (i < total as int ==> ins.1 == S::item(claims[i].record().payload))
                                &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
                            }) by {
                                if i < iter_total as int {
                                    assert(inspected[i] == prior_inspected[i]);
                                    if i > 0 {
                                        assert(inspected[i - 1] == prior_inspected[i - 1]);
                                    }
                                    assert(claims[i] == prior_claims[i]);
                                } else {
                                    assert(i == iter_total as int);
                                    assert(inspected[i] == _step_ins@.unwrap());
                                    if i > 0 {
                                        assert(inspected[i - 1] == prior_inspected[i - 1]);
                                    }
                                }
                            };
                        }
                        TransferStep::Refused { refused_item, refused_before, refused_after } => {
                            trace_refused = Some((refused_item, refused_before, refused_after));
                            inspected = inspected.push(_step_ins@.unwrap());
                            assert(inspected[iter_total as int] == _step_ins@.unwrap());
                            assert forall |i: int| 0 <= i < inspected.len() implies ({
                                let ins = #[trigger] inspected[i];
                                &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
                                &&& ins.0 == orig_inspect
                                &&& ins.2 == orig_inspect
                                &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                                &&& (i < total as int ==> ins.1 == S::item(claims[i].record().payload))
                                &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
                            }) by {
                                if i < iter_total as int {
                                    assert(inspected[i] == prior_inspected[i]);
                                    if i > 0 {
                                        assert(inspected[i - 1] == prior_inspected[i - 1]);
                                    }
                                    assert(claims[i] == prior_claims[i]);
                                } else {
                                    assert(i == iter_total as int);
                                    assert(inspected[i] == _step_ins@.unwrap());
                                    if i > 0 {
                                        assert(inspected[i - 1] == prior_inspected[i - 1]);
                                    }
                                }
                            };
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
            assert forall |i: int| 0 <= i < total as int implies
                view@.contains((#[trigger] trace_views[i]).1) by {
                ThreadView::contains_trans(view@, before_finish, trace_views[i].1);
            };
            if let Some((_, _, rv1)) = trace_refused {
                ThreadView::contains_trans(view@, before_finish, rv1);
            }
            if let Some(e) = &empty_obs {
                ThreadView::contains_trans(view@, before_finish, e.observed_from());
            }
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
        proof_with! { |= (
            Tracked(claims),
            Ghost(TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused }),
            Ghost(SpscInspectTrace { inspected }),
            Tracked(empty_obs),
        ) }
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
    ) -> DrainStepResult<T, F, G> {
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
            let tracked sel_empty;
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            core.sc_slot_spsc(*head)
        }) else {
            return (
                false,
                verus_exec_expr! { Ghost(DrainStep::Empty) },
                verus_exec_expr! { Tracked(sel_empty) },
            );
        };
        proof_decl! {
            let ghost stop_before = *stop;
            let ghost peeked_item: T;
            let ghost stop_witness: &T;
        }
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
            proof! { peeked_item = *item_ref; }
            let stopped = stop(item_ref);
            proof! {
                stop_witness = item_ref;
                assert(*stop_witness == peeked_item);
                assert(call_ensures(stop_before, (stop_witness,), stopped));
            }
            stopped
        };
        proof_decl! {
            let ghost stop_after = *stop;
            let tracked restore_credit = create_open_invariant_credit();
            core.restore_active_word_loan(&mut *active, &mut *reader, view@, restore_credit);
        }
        if should_stop {
            proof! {
                let ghost cur_slots = spsc_active_slots(core, active.cursor);
                S::spsc_parked_front_claim_facts(
                    cur_slots, registry.id(), reader@.claim.unwrap(), view@,
                    active.held.unwrap().front,
                );
                assert(*stop_witness == peeked_item && call_ensures(stop_before, (stop_witness,), true));
            }
            return (
                false,
                verus_exec_expr! { Ghost(DrainStep::Stopped { stop_s0: stop_before, stop_item: peeked_item, stop_s1: stop_after }) },
                verus_exec_expr! { Tracked(None) },
            );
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
        proof_decl! {
            let ghost cons_before = *consume;
            let ghost item_val = item;
        }
        consume(item);
        proof! {
            assert(item_val == peeked_item);
            assert(*stop_witness == item_val && call_ensures(stop_before, (stop_witness,), false));
            assert(call_ensures(cons_before, (item_val,), ()));
            assert(_claim@.registry() == core.spsc_registry_id());
            assert(_claim@.record().ticket == orig_pub + cur_total as int);
            claims.tracked_insert(cur_total as int, _claim.get());
        }
        (
            true,
            verus_exec_expr! { Ghost(DrainStep::Consumed { cons_s0: stop_before, cons_item: item_val, cons_s1: stop_after, cons_c0: cons_before, cons_c1: *consume }) },
            verus_exec_expr! { Tracked(None) },
        )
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
    ) -> TransferStepResult<T, I> {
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
            let tracked sel_empty;
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            core.sc_slot_spsc(*head)
        }) else {
            proof! { sink.sink_ready_later(start_view, view@); }
            return (
                false,
                verus_exec_expr! { Ghost(TransferStep::Empty) },
                verus_exec_expr! { Ghost(None) },
                verus_exec_expr! { Tracked(sel_empty) },
            );
        };
        proof_decl! {
            let ghost ins_before = *inspect;
            let ghost peeked_item: T;
        }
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
            proof! { peeked_item = *item_ref; }
            inspect(item_ref);
            proof! {
                assert(call_ensures(ins_before, (item_ref,), ()));
                assert(exists |v: &T| *v == peeked_item && #[trigger] call_ensures(ins_before, (v,), ())) by {
                    assert(*item_ref == peeked_item);
                    assert(call_ensures(ins_before, (item_ref,), ()));
                };
            }
        }
        proof_decl! {
            let ghost ins_entry = (ins_before, peeked_item, *inspect);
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
            assert(item == peeked_item);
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
                verus_exec_expr! { Ghost(Some(ins_entry)) },
                verus_exec_expr! { Tracked(None) },
            )
        } else {
            let item = pushed.unwrap_err();
            proof_decl! {
                let ghost after_push = view@;
                let ghost refused_item = item;
                assert(refused_item == peeked_item);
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
                verus_exec_expr! { Ghost(Some(ins_entry)) },
                verus_exec_expr! { Tracked(None) },
            )
        }
    }
}
