// verus: proven
//! Each load opens the live protocol separately. A contender can win between any two loads.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::coherence::{
    coherent_epoch_bounds, coherent_tail_even, read_in_range,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::cycle_budget::obs_floor;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::head_cover::{
    head_covered_live_at, view_covers_tail, view_covers_tail_seen,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live::{
    CycleObserver, EpochRead, HeadRead, LiveShared, LiveState, LiveWitness, authenticate_observer,
    live_mp_inv_iff, open_live_words, register_epoch_read, register_head_read, register_tail_read,
    witness_id,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, TailRead};
#[cfg(verus_keep_ghost)]
use super::super::verus::{HeadRight, TicketEvidence, TicketObservation, ticket_observation};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::RESIZING;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::TICKET_PERIOD;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_observation, live_mp_inv_iff};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared tail keeps the physical slot rights"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(after_tail): Tracked<Option<&TailRead>>,
            Tracked(witness): Tracked<&LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<TailRead>
        requires
            self.loc() == shared.constant().words.tail(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            after_tail matches Some(pr) ==> {
                &&& observations::issued(*pr, shared.constant().tail_reads)
                &&& old(view)@.contains(pr.1@.0.observation().seen)
            },
        ensures
            shared.constant().tail_read_ok(receipt@, *obs),
            receipt@.1@.1 - obs_floor(obs.token) < TICKET_PERIOD,
            receipt@.1@.0.observation().ticket == value,
            receipt@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            after_tail matches Some(pr) ==> pr.1@.1 <= receipt@.1@.1,
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt@.1@.0.observation();
                &&& receipt@.1@.0.recorded(snap.tail, final(view)@)
                &&& receipt@.1@.1 == snap.tails.positions()[observation.stamp]
                &&& load_acquire(snap.tail, old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_tail<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                }
                let (loaded, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.tail));
                value = loaded;
                proof {
                    let evidence = TicketEvidence { observation: TicketObservation {
                        word: self.loc(), ticket: value, stamp: read.timestamp, message: read.message_view, seen: view@,
                    } };
                    state.tails@.positions_cover(state.tail);
                    assert(state.tail.hist().contains_timestamp(read.timestamp));
                    assert(state.tails@.positions().contains_key(read.timestamp));
                    assert(read.timestamp <= state.tails@.tip());
                    if read.timestamp < state.tails@.tip() {
                        assert(state.tails@.positions()[read.timestamp] < state.tails@.positions()[state.tails@.tip()]);
                    }
                    if value & RESIZING == 0 {
                        coherent_tail_even(
                            state.tails@, state.tail, state.epochs@, state.epoch,
                            key.words.window() as int, read.timestamp,
                        );
                    }
                    let ts = choose |ts: nat| #[trigger] state.tails@.positions().contains_key(ts)
                        && obs_floor(obs.token) <= state.tails@.positions()[ts]
                        && (state.tail.get_timestamp(before) matches Some(f) && ts <= f);
                    assert(ts <= read.timestamp);
                    if ts < read.timestamp {
                        assert(state.tails@.positions()[ts] < state.tails@.positions()[read.timestamp]);
                    }
                    assert(obs_floor(obs.token) <= state.tails@.positions()[read.timestamp]);
                    if after_tail.is_some() {
                        let tracked pr = after_tail.tracked_unwrap();
                        observations::authenticate_word(
                            &state.tail_reads, &state.tail_reads_inst, pr,
                            state.tail, state.tails@.positions(), before,
                        );
                        let pr_stamp = pr.1@.0.observation().stamp;
                        assert(pr_stamp <= read.timestamp);
                        if pr_stamp < read.timestamp {
                            assert(state.tails@.positions()[pr_stamp] < state.tails@.positions()[read.timestamp]);
                        }
                        assert(pr.1@.1 <= state.tails@.positions()[read.timestamp]);
                    }
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    receipt = register_tail_read(key, &mut state, evidence);
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        value
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared epoch keeps the physical slot rights"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(tail_read): Tracked<&TailRead>,
            Tracked(witness): Tracked<&LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<EpochRead>
        requires
            self.loc() == shared.constant().words.epoch(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().tail_read_ok(*tail_read, *obs),
            tail_read.1@.0.observation().ticket & RESIZING == 0,
            old(view)@.contains(tail_read.1@.0.observation().seen),
        ensures
            shared.constant().epoch_read_ok(receipt@, *obs),
            receipt@.1@.0.observation().ticket == value,
            receipt@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            tail_read.1@.1 <= receipt@.1@.1,
            receipt@.1@.1 - tail_read.1@.1 < TICKET_PERIOD,
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt@.1@.0.observation();
                &&& receipt@.1@.0.recorded(snap.epoch, final(view)@)
                &&& receipt@.1@.1 == snap.epochs.positions()[observation.stamp]
                &&& load_acquire(snap.epoch, old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_epoch<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    observations::authenticate_word(
                        &state.tail_reads, &state.tail_reads_inst, tail_read,
                        state.tail, state.tails@.positions(), before,
                    );
                }
                let (loaded, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.epoch));
                value = loaded;
                proof {
                    let evidence = TicketEvidence { observation: TicketObservation {
                        word: self.loc(), ticket: value, stamp: read.timestamp, message: read.message_view, seen: view@,
                    } };
                    state.epochs@.positions_cover(state.epoch);
                    assert(state.epoch.hist().contains_timestamp(read.timestamp));
                    assert(state.epochs@.positions().contains_key(read.timestamp));
                    let tail_stamp = tail_read.1@.0.observation().stamp;
                    ThreadView::contains_trans(before, tail_read.1@.0.observation().seen, tail_read.1@.0.observation().message);
                    read_in_range(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        tail_stamp, read.timestamp, before, view@,
                    );
                    coherent_epoch_bounds(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        read.timestamp,
                    );
                    assert(tail_read.1@.1 <= state.epochs@.positions()[read.timestamp]);
                    assert(obs_floor(obs.token) <= state.epochs@.positions()[read.timestamp]);
                    assert(state.epochs@.positions()[read.timestamp] - tail_read.1@.1 < TICKET_PERIOD);
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    receipt = register_epoch_read(key, &mut state, evidence);
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        value
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared head keeps the physical slot rights"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(witness): Tracked<&LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<HeadRead>
        requires
            self.loc() == shared.constant().words.head(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
        ensures
            shared.constant().head_read_ok(receipt@, *obs),
            receipt@.1@.0.observation().ticket == value,
            receipt@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            receipt@.1@.1 - obs_floor(obs.token) < TICKET_PERIOD - shared.constant().words.window(),
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt@.1@.0.observation();
                &&& receipt@.1@.0.recorded(snap.head.word(), final(view)@)
                &&& receipt@.1@.1 == snap.head.positions()[observation.stamp]
                &&& load_acquire(snap.head.word(), old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_head<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                }
                let ghost head_right = HeadRight::from_parts(state.head);
                proof { HeadRight::original_word(state.head); }
                let (loaded, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.head.0));
                value = loaded;
                proof {
                    let evidence = TicketEvidence { observation: TicketObservation {
                        word: self.loc(), ticket: value, stamp: read.timestamp, message: read.message_view, seen: view@,
                    } };
                    assert(head_right.word().hist().contains_timestamp(read.timestamp));
                    assert(head_right.positions().contains_key(read.timestamp));
                    let hs = choose |hs: nat| #[trigger] head_right.positions().contains_key(hs)
                        && obs_floor(obs.token) <= head_right.positions()[hs]
                        && (head_right.word().get_timestamp(before) matches Some(f) && hs <= f);
                    assert(hs <= read.timestamp);
                    if hs < read.timestamp {
                        assert(head_right.positions()[hs] <= head_right.positions()[read.timestamp]);
                    }
                    assert(obs_floor(obs.token) <= head_right.positions()[read.timestamp]);
                    head_covered_live_at(
                        state.tails@, state.tail, state.epochs@, state.epoch,
                        key.words.window() as int, head_right, read.timestamp,
                    );
                    let covering = choose |t: nat| #![trigger state.tails@.positions()[t]]
                        head_right.positions()[read.timestamp] <= state.tails@.positions()[t]
                        && view_covers_tail(
                            state.tails@, state.tail, state.epochs@, state.epoch,
                            key.words.window() as int, head_right.word().hist().thread_view(read.timestamp), t,
                        );
                    view_covers_tail_seen(
                        state.tails@, state.tail, state.epochs@, state.epoch,
                        key.words.window() as int, head_right.word().hist().thread_view(read.timestamp), covering,
                    );
                    state.tails@.positions_cover(state.tail);
                    assert(state.tail.hist().contains_timestamp(covering));
                    assert(covering <= state.tails@.tip());
                    if covering < state.tails@.tip() {
                        assert(state.tails@.positions()[covering] < state.tails@.positions()[state.tails@.tip()]);
                    }
                    assert(head_right.positions()[read.timestamp] - obs_floor(obs.token)
                        < TICKET_PERIOD - key.words.window());
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    receipt = register_head_read(key, &mut state, evidence);
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        value
    }
}
