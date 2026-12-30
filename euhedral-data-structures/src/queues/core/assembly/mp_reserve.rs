// verus: proven
//! Verified live multi-producer reservation, offer, and prefix fill under `LiveShared<T, S>`.

use super::growth::Growing;
use super::{Chunk, Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::queue_utils::{INCREMENT, mp_fill_wanted, mp_used};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::CyclePermits;
use crate::queues::vec_prefix::VecPrefixDrain;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::{Published, authenticated, publication_id, stored};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{MAX_SIZE, RESIZING};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::consumer::fill_lower;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, PER_RESERVATION, budget_count, budget_id, budget_join, budget_split, obs_floor,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    CycleFloorTok, CycleObserver, FullSample, LiveBatch, LiveSample, LiveShared, LiveWitness,
    prepare_reservation, witness_id,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, StartBound, TailRead};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::RingInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {

broadcast use group_thread_view_axioms;

/// What a producer got from [`Core::mp_reserve`].
pub(in crate::queues) enum Reservation<T, S: SlotStorage<T>> {
    /// `count` counter units starting at `tail`, all in `chunk`.
    Reserved {
        chunk: *mut Chunk<T, S>,
        tail: i64,
        count: i64,
    },
    /// The producer observed no room in a bounded queue.
    Full,
}

enum RenewOutcome<T, S: SlotStorage<T>> {
    Renewed(i64),
    Resized(*mut Chunk<T, S>, i64),
    Full,
    Retry,
}

/// Logical slot position published by a verified MP publication receipt.
pub(in crate::queues) open spec fn published_pos<T, S: SlotStorage<T>>(
    sent: Published<S, Chunk<T, S>>,
) -> int {
    let (winner, _gen, offset) = publication_id(sent);
    winner.interval().2 / 2 + offset
}

/// Exact value published by a verified MP publication receipt.
pub(in crate::queues) open spec fn published_item<T, S: SlotStorage<T>>(
    sent: Published<S, Chunk<T, S>>,
    item: T,
) -> bool {
    stored(sent, published_pos(sent)).1 == item
}

/// Queue tail identity bound to a verified MP publication receipt.
pub(in crate::queues) open spec fn published_on_tail<T, S: SlotStorage<T>>(
    sent: Published<S, Chunk<T, S>>,
    tail_word: CellId,
) -> bool {
    publication_id(sent).0.interval().0 == tail_word
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Protocol readiness connecting a `Core` to its live MP shared invariant and optional recycler ring.
    pub(in crate::queues) open spec fn live_mp_ready(
        &self,
        shared: &LiveShared<T, S>,
        ring: Option<&RingInvariant<Chunk<T, S>>>,
    ) -> bool {
        let key = shared.constant();
        &&& self.live_publication_ready(shared)
        &&& self.configuration().valid_credit_window()
        &&& self.configuration().bounded_mode() == key.words.bounded()
        &&& self.configuration().credit_window() == key.words.window()
        &&& 2 <= key.slots <= MAX_SIZE
        &&& 0 < key.words.window() <= 2 * (key.slots as int - 1)
        &&& key.words.window() % 2 == 0
        &&& key.words.bounded() == ring.is_none()
        &&& if key.words.bounded() {
            &&& self.has_bounded_chunk()
            &&& self.retains_first_chunk(key.first_pointer, key.first_slots)
            &&& key.bounded_chunk == Some(self.bounded_tail_word())
            &&& key.bounded_lease == Some(self.bounded_lease())
            &&& key.ring.is_none()
            &&& key.take_id.is_none()
        } else {
            &&& ring matches Some(r) && {
                &&& key.ring == Some(*r)
                &&& key.take_id == Some(r.constant().head_owner)
                &&& self.growing_recycler().ring_matches(*r)
                &&& r.constant().accepts
                    == live_accepts::<T, S>(true, self.ring_layout().slots(), key.words.head())
                &&& r.constant().required_view == live_required_view::<T, S>()
                &&& shared.namespace() != key.exchange_ns
            }
        }
    }
}

} // verus!

impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    #[cold]
    #[inline(never)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Tracked(head_read): Tracked<TailRead>,
            Ghost(call_start_view): Ghost<ThreadView>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<LiveBatch<T, S>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
            )
        requires
            self.target().live_mp_ready(shared, Some(ring)),
            !shared.constant().words.bounded(),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            shared.constant().head_read_ok(head_read, *obs),
            old(view)@.contains(head_read.1@.0.observation().seen),
            old(view)@.contains(call_start_view),
            call_start_view.contains(shared.constant().base),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= INCREMENT as nat,
            tail == sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket,
            chunk == sample.chunk.1@.1,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            out.0@.is_some() == result.is_some(),
            out.1@.is_some() == result.is_some(),
            out.2@.is_some() == result.is_some(),
            match result {
                Some(next) => {
                    let b = out.0@.unwrap();
                    let sb = out.1@.unwrap();
                    let er = out.2@.unwrap();
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - INCREMENT as nat
                    &&& shared.constant().batch_ok(
                        b, next, sample.tail.1@.1, INCREMENT as int, final(view)@,
                    )
                    &&& represents(tail, b.0.interval().2)
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == call_start_view
                    &&& sb.1@.2 == sample.tail.1@.1
                    &&& observations::issued(er, shared.constant().tail_reads)
                    &&& er.1@.0.observation().seen == final(view)@
                    &&& er.1@.1 == sample.tail.1@.1 + RESIZING
                    &&& observations::reopened(er)
                },
                None => budget_count(*final(budget)) == budget_count(*old(budget)),
            },
        opens_invariants any
    )]
    unsafe fn mp_try_freeze_and_resize(
        self,
        chunk: *mut Chunk<T, S>,
        tail: i64,
    ) -> Option<*mut Chunk<T, S>> {
        proof_decl! {
            let ghost start_view = view@;
            let ghost config = self.target().configuration();
            let ghost start_pos = sample.tail.1@.1;
            assert(INCREMENT == 2 && RESIZING == 1) by (compute);
            let tracked custody_opt;
        }
        let freeze = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *budget), Tracked(&mut *witness),
            Tracked(sample), Tracked(head_read), Tracked(&mut *view), Ghost(call_start_view), Ghost(config)
            => (Tracked(custody_opt), _) }
            self.core().tail_word().mp_freeze_shared::<T, S>(tail)
        };
        if freeze.is_ok() {
            proof_decl! {
                let ghost after_freeze = view@;
                let tracked custody = custody_opt.tracked_unwrap();
                self.target().index_in_ring(tail, start_pos / 2);
                custody.old_meta.key.index_is_mod(start_pos / 2);
                assert(self.target().slot_index(tail) == custody.old_meta.key.index(start_pos / 2) as int);
                let tracked batch;
                let tracked start_bound;
                let tracked end_read;
            }
            let next = unsafe {
                proof_with! { Tracked(shared), Tracked(ring), Tracked(&mut *budget),
                Tracked(custody), Tracked(&mut *witness), Tracked(&mut *view)
                => (Tracked(batch), Tracked(start_bound), Tracked(end_read), _) }
                self.mp_resize(chunk, tail)
            };
            proof_decl! {
                ThreadView::contains_trans(view@, after_freeze, start_view);
                ThreadView::contains_trans(view@, after_freeze, shared.constant().base);
                if obs.anchor.is_some() {
                    ThreadView::contains_trans(view@, after_freeze, obs.anchor.unwrap().1@.0.observation().seen);
                }
            }
            proof_with! { |= (Tracked(Some(batch)), Tracked(Some(start_bound)), Tracked(Some(end_read))) }
            Some(next)
        } else {
            proof_with! { |= (Tracked(None), Tracked(None), Tracked(None)) }
            None
        }
    }
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    #[cold]
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(outcome =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<Option<&RingInvariant<Chunk<T, S>>>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Ghost(call_start_view): Ghost<ThreadView>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<LiveSample<T, S>>>,
                Tracked<Option<LiveBatch<T, S>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
                Tracked<Option<FullSample>>,
            )
        requires
            self.live_mp_ready(shared, ring),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            old(view)@.contains(call_start_view),
            sample.tail.1@.0.observation().seen.contains(call_start_view),
            sample.has_epoch_load(),
            call_start_view.contains(shared.constant().base),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            !shared.constant().words.bounded() ==> budget_count(*old(budget)) >= INCREMENT as nat,
            tail == sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket,
            epoch == tail,
            chunk == sample.chunk.1@.1,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            match outcome {
                RenewOutcome::Renewed(next_limit) => {
                    let s = out.0@.unwrap();
                    &&& out.0@.is_some() && out.1@.is_none() && out.2@.is_none() && out.3@.is_none()
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                    &&& shared.constant().sample_ready(s, *obs, final(view)@)
                    &&& s.has_tail_load()
                    &&& s.tail == sample.tail
                    &&& s.chunk == sample.chunk
                    &&& s.epoch.1@.0.observation().ticket == next_limit
                    &&& next_limit != tail
                },
                RenewOutcome::Resized(next_chunk, reserved_tail) => {
                    let b = out.1@.unwrap();
                    let sb = out.2@.unwrap();
                    let er = out.3@.unwrap();
                    &&& out.0@.is_none() && out.1@.is_some() && out.2@.is_some() && out.3@.is_some()
                    &&& !shared.constant().words.bounded()
                    &&& reserved_tail == tail
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - INCREMENT as nat
                    &&& shared.constant().batch_ok(
                        b, next_chunk, sample.tail.1@.1, INCREMENT as int, final(view)@,
                    )
                    &&& represents(reserved_tail, b.0.interval().2)
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == call_start_view
                    &&& sb.1@.2 == sample.tail.1@.1
                    &&& observations::issued(er, shared.constant().tail_reads)
                    &&& er.1@.0.observation().seen == final(view)@
                    &&& er.1@.1 == sample.tail.1@.1 + RESIZING
                    &&& observations::reopened(er)
                },
                RenewOutcome::Full => {
                    &&& out.4@ matches Some(full)
                    &&& full.issued(shared.constant(), *obs, call_start_view, final(view)@)
                    &&& full.tail == sample.tail
                    &&& out.0@.is_none() && out.1@.is_none() && out.2@.is_none() && out.3@.is_none()
                    &&& shared.constant().words.bounded()
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                },
                RenewOutcome::Retry => {
                    &&& out.0@.is_none() && out.1@.is_none() && out.2@.is_none() && out.3@.is_none()
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                },
            },
        opens_invariants any
    )]
    unsafe fn mp_try_renew_or_refuse(
        &self,
        tail: i64,
        epoch: i64,
        chunk: *mut Chunk<T, S>,
    ) -> RenewOutcome<T, S> {
        proof_decl! {
            let ghost start_view = view@;
            let tracked head_read;
            let tracked head_load;
            let tracked mut sample = sample;
        }
        let head = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&*witness), Tracked(&mut *view),
            Tracked(Some(&sample.epoch)) => (Tracked(head_read), Tracked(head_load)) }
            self.head_word().mp_read_head::<T, S>()
        };
        proof_decl! {
            let ghost after_head = view@;
            ThreadView::contains_trans(after_head, start_view, sample.chunk.1@.2);
            ThreadView::contains_trans(after_head, start_view, call_start_view);
            ThreadView::contains_trans(after_head, start_view, sample.epoch.1@.0.observation().seen);
            ThreadView::contains_trans(after_head, sample.epoch.1@.0.observation().seen, sample.tail.1@.0.observation().seen);
        }
        let used = mp_used(tail, head);
        let window = padded_get(&self.config).window();
        if used >= window as u64 {
            let growing = self.growing();
            if growing.is_none() {
                proof_decl! {
                    let ghost key = shared.constant();
                    let tracked tail_load = sample.tail_load.tracked_take();
                    let tracked epoch_load = sample.epoch_load.tracked_take();
                    assert(key.words.bounded() && window == key.words.window());
                    assert(key.sample_ready(sample, *obs, after_head));
                    assert(key.head_read_ok(head_read, *obs));
                    assert(tail_load.matches_read(sample.tail, sample.tail.1@.0.observation()));
                    assert(epoch_load.matches_read(sample.epoch, sample.epoch.1@.0.observation()) && epoch_load.follows(sample.tail));
                    assert(head_load.matches_read(head_read, head_read.1@.0.observation()) && head_load.follows(sample.epoch));
                    assert(sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket);
                    assert(sample.tail.1@.1 <= sample.epoch.1@.1 <= head_read.1@.1 + window);
                    if !head_load.per_reservation() {
                        assert(head_read.1@.1 - sample.tail.1@.1 < TICKET_PERIOD - window);
                    }
                    let tracked limit = crate::queues::sp_access::RefusalLimit::from_reads(
                        shared, &sample, &head_read, *obs, after_head, tail_load, epoch_load, head_load,
                    );
                }
                let full = {
                    proof_with! {
                        Ghost(tail), Ghost(head), Ghost(sample.tail.1@.1), Ghost(head_read.1@.1), Tracked(limit)
                    }
                    self.tail_word().mp_bounded_full_shared(used, window)
                };
                if !full {
                    // Another producer advanced tail before the consumer passed this sample.
                    return {
                        proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Tracked(None), Tracked(None)) }
                        RenewOutcome::Retry
                    };
                }
                proof_decl! {
                    let tracked refusal = FullSample { tail: sample.tail, head: head_read };
                }
                return {
                    proof_with! {
                        |= (Tracked(None), Tracked(None), Tracked(None), Tracked(None), Tracked(Some(refusal)))
                    }
                    RenewOutcome::Full
                };
            }
            let growing = growing.unwrap();
            proof_decl! {
                let tracked r = ring.tracked_unwrap();
                let tracked batch_opt;
                let tracked sb_opt;
                let tracked end_read_opt;
            }
            if let Some(next_chunk) = unsafe {
                proof_with! { Tracked(shared), Tracked(r), Tracked(obs), Tracked(&mut *budget),
                Tracked(&mut *witness), Tracked(sample), Tracked(head_read), Ghost(call_start_view), Tracked(&mut *view)
                => (Tracked(batch_opt), Tracked(sb_opt), Tracked(end_read_opt)) }
                growing.mp_try_freeze_and_resize(chunk, tail)
            } {
                proof_decl! { ThreadView::contains_trans(view@, after_head, start_view); }
                return {
                    proof_with! { |= (Tracked(None), Tracked(batch_opt), Tracked(sb_opt), Tracked(end_read_opt), Tracked(None)) }
                    RenewOutcome::Resized(next_chunk, tail)
                };
            }
            proof_decl! { ThreadView::contains_trans(view@, after_head, start_view); }
            return {
                proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Tracked(None), Tracked(None)) }
                RenewOutcome::Retry
            };
        }
        proof_decl! {
            let tracked renewed_epoch;
            let tracked epoch_load = sample.epoch_load.tracked_take();
        }
        let (next_epoch, refresh) = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *witness),
            Tracked(&sample), Tracked(&head_read), Tracked(epoch_load), Tracked(head_load),
            Tracked(&mut *view) => (Tracked(renewed_epoch), _) }
            self.epoch_word()
                .mp_renew_shared::<T, S>(epoch, head, window)
        };
        proof_decl! { ThreadView::contains_trans(view@, after_head, start_view); }
        if refresh.is_err() {
            return {
                proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Tracked(None), Tracked(None)) }
                RenewOutcome::Retry
            };
        }
        proof_decl! {
            let tracked er = renewed_epoch.tracked_unwrap();
            let tracked LiveSample {
                tail: tail_read, epoch: _, chunk: chunk_read, tail_load, epoch_load: _,
            } = sample;
            ThreadView::contains_trans(view@, after_head, chunk_read.1@.2);
            ThreadView::contains_trans(view@, chunk_read.1@.2, tail_read.1@.0.observation().seen);
            ThreadView::contains_refl(view@);
            let tracked refreshed = LiveSample {
                tail: tail_read, epoch: er, chunk: chunk_read, tail_load, epoch_load: None,
            };
        }
        proof_with! { |= (Tracked(Some(refreshed)), Tracked(None), Tracked(None), Tracked(None), Tracked(None)) }
        RenewOutcome::Renewed(next_epoch)
    }

    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Ghost(call_start_view): Ghost<ThreadView>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<LiveBatch<T, S>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
            )
        requires
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            old(view)@.contains(call_start_view),
            call_start_view.contains(shared.constant().base),
            self.tail_counter().loc() == shared.constant().words.tail(),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= wanted as nat
                || !SINGLE && sample.epoch.1@.1 - sample.tail.1@.1 <= budget_count(*old(budget)) as int,
            chunk == sample.chunk.1@.1,
            tail == sample.tail.1@.0.observation().ticket,
            limit == sample.epoch.1@.0.observation().ticket,
            limit != tail,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            out.0@.is_some() == result.is_some(),
            out.1@.is_some() == result.is_some(),
            out.2@.is_some() == result.is_some(),
            match result {
                Some((pointer, start, count)) => {
                    let b = out.0@.unwrap();
                    let sb = out.1@.unwrap();
                    let er = out.2@.unwrap();
                    &&& pointer == chunk && start == tail
                    &&& 0 < count <= wanted && count % 2 == 0
                    &&& count <= shared.constant().words.window()
                    &&& !SINGLE ==> count <= sample.epoch.1@.1 - sample.tail.1@.1
                    &&& (SINGLE ==> count == INCREMENT)
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - count as nat
                    &&& shared.constant().batch_ok(
                        b, chunk, sample.tail.1@.1, count as int, final(view)@,
                    )
                    &&& represents(start, b.0.interval().2)
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == call_start_view
                    &&& sb.1@.2 == sample.tail.1@.1
                    &&& observations::issued(er, shared.constant().tail_reads)
                    &&& er.1@.0.observation().seen == final(view)@
                    &&& er.1@.1 == sample.tail.1@.1 + count
                },
                None => budget_count(*final(budget)) == budget_count(*old(budget)),
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    fn mp_try_claim_branch<const SINGLE: bool>(
        &self,
        tail: i64,
        limit: i64,
        chunk: *mut Chunk<T, S>,
        wanted: i64,
    ) -> Option<(*mut Chunk<T, S>, i64, i64)> {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            let tracked batch;
            let tracked start_bound;
            let tracked end_read;
        }
        let claimed = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *budget), Tracked(&mut *witness),
            Tracked(sample), Tracked(&mut *view), Ghost(call_start_view)
            => (Tracked(batch), Tracked(start_bound), Tracked(end_read), _) }
            self.mp_try_claim::<SINGLE>(tail, limit, chunk, wanted)
        };
        proof_with! { |= (Tracked(batch), Tracked(start_bound), Tracked(end_read)) }
        claimed
    }

    /// Claims between one slot and `wanted` counter units of room at the tail, never more than the
    /// current epoch allows. An unbounded producer that sees no room can start a new chunk
    /// and claim its first slot.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(reservation =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<Option<&RingInvariant<Chunk<T, S>>>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(after_tail): Tracked<Option<&TailRead>>,
            Tracked(window): Tracked<Option<&crate::queues::MpFillWindow>>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<LiveBatch<T, S>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
                Tracked<Option<FullSample>>,
            )
        requires
            self.live_mp_ready(shared, ring),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            after_tail matches Some(pr) ==> {
                &&& observations::issued(*pr, shared.constant().tail_reads)
                &&& old(view)@.contains(pr.1@.0.observation().seen)
            },
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            match window {
                Some(held) => !SINGLE && self.fill_window(*held, *shared)
                    && held.limit - fill_lower(after_tail, obs_floor(obs.token)) <= budget_count(*old(budget)),
                None => budget_count(*old(budget)) >= wanted as nat,
            },
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            match reservation {
                Reservation::Reserved { chunk, tail, count } => {
                    let b = out.0@.unwrap();
                    let sb = out.1@.unwrap();
                    let er = out.2@.unwrap();
                    &&& out.0@.is_some() && out.1@.is_some() && out.2@.is_some()
                    &&& out.3@.is_none()
                    &&& 0 < count <= wanted && count % 2 == 0
                    &&& count <= shared.constant().words.window()
                    &&& (SINGLE ==> count == INCREMENT)
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - count as nat
                    &&& shared.constant().batch_ok(
                        b, chunk, b.0.interval().2, count as int, final(view)@,
                    )
                    &&& represents(tail, b.0.interval().2)
                    &&& (after_tail matches Some(pr) ==> pr.1@.1 <= b.0.interval().2)
                    &&& obs_floor(obs.token) <= b.0.interval().2
                    &&& (window matches Some(held) ==> {
                        &&& fill_lower(after_tail, obs_floor(obs.token)) <= b.0.interval().2
                        &&& b.0.interval().3 <= held.limit
                    })
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == old(view)@
                    &&& sb.1@.2 == b.0.interval().2
                    &&& observations::issued(er, shared.constant().tail_reads)
                    &&& er.1@.0.observation().seen == final(view)@
                    &&& observations::reached(er, b.0.interval().3)
                },
                Reservation::Full => {
                    &&& out.3@ matches Some(full)
                    &&& full.issued(shared.constant(), *obs, old(view)@, final(view)@)
                    &&& (after_tail matches Some(pr) ==> pr.1@.1 <= full.tail.1@.1)
                    &&& out.0@.is_none() && out.1@.is_none() && out.2@.is_none()
                    &&& shared.constant().words.bounded()
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                },
            },
        opens_invariants any
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::queues) unsafe fn mp_reserve<const SINGLE: bool>(
        &self,
        wanted: i64,
    ) -> Reservation<T, S> {
        proof_decl! {
            let ghost start_view = view@;
            let ghost start_budget = budget_count(*budget);
            let ghost start_witness = witness_id(*witness);
            let ghost start_has_witness = witness.is_some();
            assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.live_mp_ready(shared, ring),
                start_view == old(view)@,
                start_view.contains(shared.constant().base),
                start_budget == budget_count(*old(budget)),
                start_witness == witness_id(*old(witness)),
                start_has_witness == old(witness).is_some(),
                shared.constant().observer == witness_id(*witness),
                witness_id(*witness) == start_witness,
                witness.is_some() == start_has_witness,
                view@.contains(start_view),
                shared.constant().observer_ready(*obs, view@),
                after_tail matches Some(pr) ==> {
                    &&& observations::issued(*pr, shared.constant().tail_reads)
                    &&& view@.contains(pr.1@.0.observation().seen)
                },
                budget_id(*budget) == shared.constant().cycle.id(),
                budget_count(*budget) == start_budget,
                match window {
                    Some(held) => !SINGLE && self.fill_window(*held, *shared)
                        && held.limit - fill_lower(after_tail, obs_floor(obs.token)) <= start_budget,
                    None => start_budget >= wanted as nat,
                },
                0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
                INCREMENT == 2, RESIZING == 1,
        ))]
        loop {
            proof_decl! {
                let ghost iter_view = view@;
                let tracked sample_opt;
            }
            let sampled = {
                proof_with! { Tracked(shared), Tracked(obs), Tracked(after_tail),
                Tracked(&*witness), Tracked(&mut *view) => Tracked(sample_opt) }
                self.mp_sample()
            };
            proof_decl! {
                let ghost after_sample = view@;
                ThreadView::contains_trans(after_sample, iter_view, start_view);
                if after_tail.is_some() {
                    ThreadView::contains_trans(after_sample, iter_view, after_tail.unwrap().1@.0.observation().seen);
                }
            }
            let Some((tail, epoch, chunk)) = sampled else {
                // Another producer is installing a chunk and will clear the flag in a moment.
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                std::hint::spin_loop();
                continue;
            };
            proof_decl! {
                let tracked mut sample = sample_opt.tracked_unwrap();
                ThreadView::contains_trans(sample.tail.1@.0.observation().seen, iter_view, start_view);
            }
            // The CAS below checks that the sampled ticket still owns the chunk.
            let mut limit = epoch;
            // Each published tail carries the epoch that authorized it.
            if epoch == tail {
                proof_decl! {
                    let tracked renewed_sample;
                    let tracked resized_batch;
                    let tracked resized_sb;
                    let tracked resized_end;
                    let tracked refusal;
                }
                let outcome = unsafe {
                    proof_with! { Tracked(shared), Tracked(ring), Tracked(obs), Tracked(&mut *budget),
                    Tracked(&mut *witness), Tracked(sample), Ghost(start_view), Tracked(&mut *view)
                    => (Tracked(renewed_sample), Tracked(resized_batch), Tracked(resized_sb), Tracked(resized_end), Tracked(refusal)) }
                    self.mp_try_renew_or_refuse(tail, epoch, chunk)
                };
                proof_decl! {
                    ThreadView::contains_trans(view@, after_sample, start_view);
                    if after_tail.is_some() {
                        ThreadView::contains_trans(view@, after_sample, after_tail.unwrap().1@.0.observation().seen);
                    }
                }
                match outcome {
                    RenewOutcome::Renewed(next_epoch) => {
                        limit = next_epoch;
                        proof! { sample = renewed_sample.tracked_unwrap(); }
                    }
                    RenewOutcome::Resized(next_chunk, reserved_tail) => {
                        return {
                            proof_with! { |= (Tracked(resized_batch), Tracked(resized_sb), Tracked(resized_end), Tracked(None)) }
                            Reservation::Reserved {
                                chunk: next_chunk,
                                tail: reserved_tail,
                                count: INCREMENT,
                            }
                        };
                    }
                    RenewOutcome::Full => {
                        return {
                            proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Tracked(refusal)) }
                            Reservation::Full
                        };
                    }
                    RenewOutcome::Retry => {
                        continue;
                    }
                }
            }

            proof_decl! {
                if let Some(held) = window {
                    self.bound_fill_epoch(
                        held, shared, &sample.epoch,
                        vstd::invariant::create_open_invariant_credit(),
                        vstd::invariant::create_open_invariant_credit(),
                        vstd::invariant::create_open_invariant_credit(),
                    );
                    assert(fill_lower(after_tail, obs_floor(obs.token)) <= sample.tail.1@.1);
                }
                let ghost before_claim = view@;
                let tracked claim_batch;
                let tracked claim_sb;
                let tracked claim_end;
            }
            let claimed = {
                proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *budget),
                Tracked(&mut *witness), Tracked(sample), Ghost(start_view), Tracked(&mut *view)
                => (Tracked(claim_batch), Tracked(claim_sb), Tracked(claim_end)) }
                self.mp_try_claim_branch::<SINGLE>(tail, limit, chunk, wanted)
            };
            proof_decl! {
                ThreadView::contains_trans(view@, before_claim, start_view);
                if after_tail.is_some() {
                    ThreadView::contains_trans(view@, before_claim, after_tail.unwrap().1@.0.observation().seen);
                }
            }
            if let Some((chunk, tail, count)) = claimed {
                return {
                    proof_with! { |= (Tracked(claim_batch), Tracked(claim_sb), Tracked(claim_end), Tracked(None)) }
                    Reservation::Reserved { chunk, tail, count }
                };
            }
        }
    }

    /// Appends `item`, or returns it when a bounded queue has no visible space.
    ///
    /// # Safety
    ///
    /// The `mp_*` methods may run on any number of threads at once, but never on a queue that is also
    /// used through the `sp_*` methods.
    #[inline]
    #[verus_verify]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<Option<&RingInvariant<Chunk<T, S>>>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>, Tracked(permits): Tracked<&mut CyclePermits>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<Published<S, Chunk<T, S>>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
                Tracked<Option<FullSample>>,
            )
        requires
            self.live_mp_ready(shared, ring),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            old(permits).instance_id() == shared.constant().cycle.id(),
            old(permits).count() == budget_count(*old(budget)),
            budget_count(*old(budget)) >= INCREMENT as nat,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            final(permits).instance_id() == shared.constant().cycle.id(),
            final(permits).count() == budget_count(*final(budget)),
            !shared.constant().words.bounded() ==> result == Ok::<(), T>(()),
            out.0@.is_some() == result.is_ok(),
            out.1@.is_some() == result.is_ok(),
            out.2@.is_some() == result.is_ok(),
            out.3@.is_some() == result.is_err(),
            out.3@ matches Some(full) ==> full.issued(shared.constant(), *obs, old(view)@, final(view)@),
            match result {
                Ok(()) => {
                    let sent = out.0@.unwrap();
                    let sb = out.1@.unwrap();
                    let er = out.2@.unwrap();
                    let p = published_pos(sent);
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - INCREMENT as nat
                    &&& published_on_tail(sent, shared.constant().words.tail())
                    &&& published_item(sent, item)
                    &&& 0 <= p
                    &&& obs_floor(obs.token) <= 2 * p
                    &&& observations::pub_issued(sent.auth.0, shared.constant().pub_log)
                    &&& sent.auth.0.1@.0 == p
                    &&& sent.auth.0.1@.3 == item
                    &&& sent.auth.0.1@.4 == final(view)@
                    &&& sent.auth.1.instance_id() == shared.constant().pub_slots.id()
                    &&& sent.auth.1.element() == p
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == old(view)@
                    &&& sb.1@.2 == 2 * p
                    &&& observations::issued(er, shared.constant().tail_reads)
                    &&& final(view)@.contains(er.1@.0.observation().seen)
                    &&& observations::reached(er, 2 * p + 2)
                },
                Err(back) => {
                    &&& shared.constant().words.bounded()
                    &&& back == item
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                },
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn mp_offer(&self, item: T) -> Result<(), T> {
        proof_decl! {
            let ghost start_view = view@;
            assert(INCREMENT == 2 && RESIZING == 1) by (compute);
            let tracked batch_opt;
            let tracked sb_opt;
            let tracked end_read_opt;
            let tracked refusal;
        }
        let reserved = unsafe {
            proof_with! { Tracked(shared), Tracked(ring), Tracked(obs), Tracked(None), Tracked(None),
            Tracked(&mut *budget), Tracked(&mut *witness), Tracked(&mut *view)
            => (Tracked(batch_opt), Tracked(sb_opt), Tracked(end_read_opt), Tracked(refusal)) }
            self.mp_reserve::<true>(INCREMENT)
        };
        match reserved {
            Reservation::Reserved { chunk, tail, .. } => {
                proof_decl! {
                    let ghost after_reserve = view@;
                    let tracked batch = batch_opt.tracked_unwrap();
                    let tracked sent;
                }
                let result = unsafe {
                    proof_with! { Tracked(shared), Tracked(batch), Tracked(permits.split(2)), Tracked(&mut *view) => Tracked(sent) }
                    self.mp_publish_offer(chunk, tail, item)
                };
                proof_decl! {
                    ThreadView::contains_trans(view@, after_reserve, start_view);
                    ThreadView::contains_trans(view@, after_reserve, shared.constant().base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, after_reserve, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                }
                proof_with! { |= (Tracked(Some(sent)), Tracked(sb_opt), Tracked(end_read_opt), Tracked(None)) }
                result
            }
            Reservation::Full => {
                proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Tracked(refusal)) }
                Err(item)
            }
        }
    }

    /// Moves the available prefix and leaves any unaccepted suffix in order.
    ///
    /// # Safety
    ///
    /// As for [`mp_offer`](Self::mp_offer).
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(moved =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<Option<&RingInvariant<Chunk<T, S>>>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(window): Tracked<Option<&crate::queues::MpFillWindow>>,
            Tracked(local): Tracked<Option<&CycleFloorTok>>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>, Tracked(permits): Tracked<&mut CyclePermits>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Map<int, Published<S, Chunk<T, S>>>>,
                Tracked<Option<StartBound>>,
                Tracked<Option<TailRead>>,
                Tracked<Option<FullSample>>,
            )
        requires
            self.live_mp_ready(shared, ring),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            old(permits).instance_id() == shared.constant().cycle.id(),
            old(permits).count() == budget_count(*old(budget)),
            local matches Some(floor) ==> {
                &&& floor.id() == shared.constant().cycle_floor_id
                &&& floor@ == PER_RESERVATION
                &&& window.is_none()
            },
            match window {
                Some(held) => self.fill_window(*held, *shared) && old(view)@.contains(held.ready)
                    && held.limit - fill_lower(held.last, obs_floor(obs.token)) <= budget_count(*old(budget)),
                None => local.is_some() || budget_count(*old(budget)) >= (2 * old(items)@.len()) as nat,
            },
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            final(permits).instance_id() == shared.constant().cycle.id(),
            final(permits).count() == budget_count(*final(budget)),
            0 <= moved <= old(items)@.len(),
            window matches Some(held) ==> moved > 0 ==> 2 * published_pos(out.0@[moved - 1]) + 2 <= held.limit,
            window matches Some(held) ==> 2 * moved <= (held.limit - fill_lower(held.last, obs_floor(obs.token))) as nat,
            out.3@.is_some() == (moved < old(items)@.len()),
            out.3@ matches Some(full) ==> {
                &&& full.issued(shared.constant(), *obs, old(view)@, final(view)@)
                &&& (out.2@ matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
            },
            !shared.constant().words.bounded() ==> moved == old(items)@.len(),
            final(items)@ == old(items)@.skip(moved as int),
            allocated_capacity(*final(items)) == allocated_capacity(*old(items)),
            budget_count(*final(budget)) == if local.is_some() {
                budget_count(*old(budget)) as int
            } else {
                budget_count(*old(budget)) - (2 * moved) as nat
            },
            forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < moved,
            forall |i: int| #[trigger] out.0@.contains_key(i) ==> {
                let sent = out.0@[i];
                let p = published_pos(sent);
                &&& published_on_tail(sent, shared.constant().words.tail())
                &&& published_item(sent, old(items)@[i])
                &&& 0 <= p
                &&& obs_floor(obs.token) <= 2 * p
                &&& observations::pub_issued(sent.auth.0, shared.constant().pub_log)
                &&& sent.auth.0.1@.0 == p
                &&& sent.auth.0.1@.3 == old(items)@[i]
                &&& final(view)@.contains(sent.auth.0.1@.4)
                &&& sent.auth.0.1@.4.contains(old(view)@)
                &&& sent.auth.1.instance_id() == shared.constant().pub_slots.id()
                &&& sent.auth.1.element() == p
            },
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] published_pos(out.0@[i]) < #[trigger] published_pos(out.0@[j]),
            out.1@.is_some() == (moved > 0),
            out.2@.is_some() == (moved > 0),
            moved > 0 ==> {
                let sb = out.1@.unwrap();
                let er = out.2@.unwrap();
                &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                &&& sb.1@.0 == old(view)@
                &&& sb.1@.2 == 2 * published_pos(out.0@[0])
                &&& observations::issued(er, shared.constant().tail_reads)
                &&& final(view)@.contains(er.1@.0.observation().seen)
                &&& observations::reached(er, 2 * published_pos(out.0@[moved - 1]) + 2)
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            proof! { assert(old(items)@.skip(0) =~= old(items)@); }
            return {
                proof_with! { |= (Tracked(Map::tracked_empty()), Tracked(None), Tracked(None), Tracked(None)) }
                0
            };
        }
        proof_decl! {
            let ghost start_view = view@;
            let ghost start_budget = budget_count(*budget);
            let ghost start_witness = witness_id(*witness);
            let ghost start_has_witness = witness.is_some();
            let ghost incoming = items@;
            let ghost initial_cap = allocated_capacity(*items);
            assert(INCREMENT == 2 && RESIZING == 1) by (compute);
            let tracked mut all_receipts: Map<int, Published<S, Chunk<T, S>>> = Map::tracked_empty();
            let tracked mut first_start_bound: Option<StartBound> = None;
            let tracked mut last_tail: Option<TailRead> = None;
            let tracked mut stopped: Option<FullSample> = None;
            let ghost mut last_end_pos: int = 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        proof_decl! { let ghost restored_items = drain.restored(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.live_mp_ready(shared, ring),
                start_view == old(view)@,
                start_budget == budget_count(*old(budget)),
                start_witness == witness_id(*old(witness)),
                start_has_witness == old(witness).is_some(),
                incoming == old(items)@,
                initial_cap == allocated_capacity(*old(items)),
                shared.constant().observer == witness_id(*witness),
                witness_id(*witness) == start_witness,
                witness.is_some() == start_has_witness,
                view@.contains(start_view),
                shared.constant().observer_ready(*obs, view@),
                budget_id(*budget) == shared.constant().cycle.id(),
                permits.instance_id() == shared.constant().cycle.id(),
                permits.count() == budget_count(*budget),
                drain.valid(),
                drain.incoming() == incoming,
                drain.capacity() == initial_cap,
                drain.restored() == restored_items,
                drain.pending() == incoming.skip(drain.cursor() as int),
                drain.cursor() <= incoming.len(),
                match window {
                    Some(held) => {
                        let lower = fill_lower(held.last, obs_floor(obs.token));
                        &&& self.fill_window(*held, *shared)
                        &&& start_view.contains(held.ready)
                        &&& held.limit - lower <= start_budget
                        &&& drain.cursor() > 0 ==> {
                            &&& lower + 2 * drain.cursor() <= last_end_pos
                            &&& last_end_pos <= held.limit
                        }
                    },
                    None => local.is_some() || start_budget >= (2 * incoming.len()) as nat,
                },
                local matches Some(floor) ==> {
                    &&& floor.id() == shared.constant().cycle_floor_id
                    &&& floor@ == PER_RESERVATION
                    &&& window.is_none()
                },
                budget_count(*budget) == if local.is_some() {
                    start_budget as int
                } else {
                    start_budget - (2 * drain.cursor()) as nat
                },
                last_end_pos % 2 == 0,
                first_start_bound.is_some() == (drain.cursor() > 0),
                first_start_bound matches Some(sb) ==> {
                    &&& observations::start_bound_issued(sb, shared.constant().start_bounds)
                    &&& sb.1@.0 == start_view
                    &&& all_receipts.contains_key(0)
                    &&& sb.1@.2 == 2 * published_pos(all_receipts[0])
                },
                last_tail.is_some() == (drain.cursor() > 0),
                drain.cursor() > 0 ==> 2 * published_pos(all_receipts[drain.cursor() as int - 1]) + 2 == last_end_pos,
                last_tail matches Some(lt) ==> {
                    &&& observations::issued(lt, shared.constant().tail_reads)
                    &&& view@.contains(lt.1@.0.observation().seen)
                    &&& observations::reached(lt, last_end_pos)
                },
                forall |i: int| #[trigger] all_receipts.contains_key(i) <==> 0 <= i < drain.cursor(),
                forall |i: int| #[trigger] all_receipts.contains_key(i) ==> {
                    let sent = all_receipts[i];
                    let p = published_pos(sent);
                    &&& published_on_tail(sent, shared.constant().words.tail())
                    &&& published_item(sent, incoming[i])
                    &&& 0 <= p
                    &&& obs_floor(obs.token) <= 2 * p
                    &&& observations::pub_issued(sent.auth.0, shared.constant().pub_log)
                    &&& sent.auth.0.1@.0 == p
                    &&& sent.auth.0.1@.3 == incoming[i]
                    &&& view@.contains(sent.auth.0.1@.4)
                    &&& sent.auth.0.1@.4.contains(start_view)
                    &&& sent.auth.1.instance_id() == shared.constant().pub_slots.id()
                    &&& sent.auth.1.element() == p
                    &&& 2 * p + 2 <= last_end_pos
                },
                forall |i: int, j: int| 0 <= i < j < drain.cursor() ==>
                    #[trigger] published_pos(all_receipts[i]) < #[trigger] published_pos(all_receipts[j]),
                INCREMENT == 2, RESIZING == 1,
            invariant_except_break
                drain.cursor() == 0 ==> view@ == start_view,
                stopped.is_none(),
            ensures
                !shared.constant().words.bounded() ==> drain.pending().len() == 0,
                stopped.is_some() == (drain.pending().len() > 0),
                stopped matches Some(full) ==> {
                    &&& full.issued(shared.constant(), *obs, start_view, view@)
                    &&& (last_tail matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
                },
            decreases incoming.len() - drain.cursor(),
        ))]
        while drain.remaining() > 0 {
            let rem = drain.remaining();
            let wanted = mp_fill_wanted(rem);
            proof_decl! {
                let ghost iter_view = view@;
                let ghost prev_cursor = drain.cursor();
                let ghost available = budget_count(*budget);
                let tracked (mut units, mut rights) = match local {
                    Some(floor) => prepare_reservation(
                        shared, vstd::invariant::create_open_invariant_credit(), floor, wanted as nat,
                    ),
                    None => (budget_split(&mut *budget, available), permits.split(available)),
                };
                let tracked batch_opt;
                let tracked sb_opt;
                let tracked end_read_opt;
                let tracked refusal;
                let tracked after_ref = match &last_tail {
                    Some(lt) => Some(lt),
                    None => match window {
                        Some(held) => {
                            ThreadView::contains_trans(view@, start_view, held.ready);
                            if let Some(er) = held.last {
                                ThreadView::contains_trans(view@, held.ready, er.1@.0.observation().seen);
                            }
                            held.last
                        },
                        None => None,
                    },
                };
            }
            let reserved = unsafe {
                proof_with! { Tracked(shared), Tracked(ring), Tracked(obs), Tracked(after_ref), Tracked(window),
                Tracked(&mut units), Tracked(&mut *witness), Tracked(&mut *view)
                => (Tracked(batch_opt), Tracked(sb_opt), Tracked(end_read_opt), Tracked(refusal)) }
                self.mp_reserve::<false>(wanted)
            };
            proof_decl! {
                let tracked payment = rights.split((rights.count() - budget_count(units)) as nat);
                if local.is_none() {
                    permits.join(rights);
                    budget_join(&mut *budget, units);
                }
                let ghost after_reserve = view@;
                ThreadView::contains_trans(after_reserve, iter_view, start_view);
                if let Some(full) = &refusal {
                    ThreadView::contains_trans(full.tail.1@.0.observation().seen, iter_view, start_view);
                }
                stopped = refusal;
            }
            match reserved {
                Reservation::Full => break,
                Reservation::Reserved { chunk, tail, count } => {
                    let count = {
                        proof_with! { Ghost(rem) }
                        crate::queues::queue_utils::mp_fill_count(count)
                    };
                    proof_decl! {
                        let tracked batch = batch_opt.tracked_unwrap();
                        let tracked batch_sb = sb_opt.tracked_unwrap();
                        let tracked end_read = end_read_opt.tracked_unwrap();
                        let ghost batch_start = batch.0.interval().2;
                        let ghost batch_end = batch.0.interval().3;
                        let ghost old_end_pos = last_end_pos;
                        if prev_cursor > 0 {
                            assert(old_end_pos - 1 <= batch_start);
                            assert(old_end_pos <= batch_start);
                        }
                        let tracked batch_receipts;
                    }
                    // Write through the chunk the reservation came from, not whatever the tail chunk
                    // is by now: another producer may already have moved on to a newer one.
                    // SAFETY: The reservation is no larger than the remaining input.
                    unsafe {
                        proof_with! { Tracked(shared), Tracked(batch), Tracked(payment), Tracked(&mut *view)
                        => Tracked(batch_receipts) }
                        self.mp_publish_batch(chunk, tail, &mut drain, count);
                    }
                    proof_decl! {
                        ThreadView::contains_trans(view@, after_reserve, start_view);
                        ThreadView::contains_trans(view@, after_reserve, shared.constant().base);
                        if obs.anchor.is_some() {
                            ThreadView::contains_trans(view@, after_reserve, obs.anchor.unwrap().1@.0.observation().seen);
                        }
                        let ghost pre_merge = all_receipts;
                        all_receipts.tracked_union_prefer_right(batch_receipts);
                        if prev_cursor == 0 {
                            first_start_bound = Some(batch_sb);
                        }
                        last_tail = Some(end_read);
                        last_end_pos = batch_end;
                        assert forall |i: int| #[trigger] all_receipts.contains_key(i)
                            <==> 0 <= i < drain.cursor() by {
                            if 0 <= i < prev_cursor {
                                assert(pre_merge.contains_key(i));
                            } else if prev_cursor <= i < drain.cursor() {
                                assert(batch_receipts.contains_key(i));
                            }
                        };
                        assert forall |i: int| #[trigger] all_receipts.contains_key(i) implies {
                            let sent = all_receipts[i];
                            let p = published_pos(sent);
                            &&& published_on_tail(sent, shared.constant().words.tail())
                            &&& published_item(sent, incoming[i])
                            &&& 0 <= p
                            &&& obs_floor(obs.token) <= 2 * p
                            &&& observations::pub_issued(sent.auth.0, shared.constant().pub_log)
                            &&& sent.auth.0.1@.0 == p
                            &&& sent.auth.0.1@.3 == incoming[i]
                            &&& view@.contains(sent.auth.0.1@.4)
                            &&& sent.auth.0.1@.4.contains(start_view)
                            &&& sent.auth.1.instance_id() == shared.constant().pub_slots.id()
                            &&& sent.auth.1.element() == p
                            &&& 2 * p + 2 <= last_end_pos
                        } by {
                            if i < prev_cursor {
                                assert(!batch_receipts.contains_key(i));
                                assert(all_receipts[i] == pre_merge[i]);
                                ThreadView::contains_trans(view@, after_reserve, iter_view);
                                ThreadView::contains_trans(view@, iter_view, pre_merge[i].auth.0.1@.4);
                            } else {
                                assert(batch_receipts.contains_key(i));
                                assert(all_receipts[i] == batch_receipts[i]);
                                ThreadView::contains_trans(batch_receipts[i].auth.0.1@.4, after_reserve, start_view);
                                let offset = i - prev_cursor as int;
                                let p = batch_start / 2 + offset;
                                assert(published_pos(batch_receipts[i]) == p);
                                assert(authenticated::<T, S, Chunk<T, S>>(
                                    Some(shared.constant()), batch_receipts[i], batch.1@, p,
                                    batch.4[p].0.right().mark.id(), incoming[i], batch_receipts[i].auth.0.1@.4,
                                ));
                            }
                        };
                        assert forall |i: int, j: int| 0 <= i < j < drain.cursor() implies
                            #[trigger] published_pos(all_receipts[i]) < #[trigger] published_pos(all_receipts[j]) by {
                            if j < prev_cursor {
                                assert(!batch_receipts.contains_key(i) && !batch_receipts.contains_key(j));
                                assert(all_receipts[i] == pre_merge[i] && all_receipts[j] == pre_merge[j]);
                            } else if i < prev_cursor {
                                assert(!batch_receipts.contains_key(i) && batch_receipts.contains_key(j));
                                assert(pre_merge.contains_key(i));
                                assert(all_receipts[i] == pre_merge[i] && all_receipts[j] == batch_receipts[j]);
                                assert(2 * published_pos(pre_merge[i]) + 2 <= old_end_pos);
                                assert(old_end_pos <= batch_start);
                                assert(batch_start <= 2 * published_pos(batch_receipts[j]));
                            } else {
                                assert(batch_receipts.contains_key(i) && batch_receipts.contains_key(j));
                                assert(all_receipts[i] == batch_receipts[i] && all_receipts[j] == batch_receipts[j]);
                            }
                        };
                    }
                }
            }
        }
        proof! {
            drain.locate_prefix();
            if drain.cursor() > 0 {
                let last_idx = drain.cursor() as int - 1;
                assert(all_receipts.contains_key(last_idx));
                assert(2 * published_pos(all_receipts[last_idx]) + 2 <= last_end_pos);
                assert(observations::reached(last_tail.unwrap(), 2 * published_pos(all_receipts[last_idx]) + 2));
            }
        }
        let taken = drain.taken();
        drain.close();
        proof_with! { |= (Tracked(all_receipts), Tracked(first_start_bound), Tracked(last_tail), Tracked(stopped)) }
        taken
    }
}
