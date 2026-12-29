// verus: proven
//! Each load opens the live protocol separately. A contender can win between any two loads.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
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
    CycleObserver, EpochRead, HeadRead, LiveKey, LiveSample, LiveShared, LiveState, LiveWitness,
    authenticate_observer, bounded_epoch_head_credit, live_inv, live_mp_inv_iff, open_live_words,
    register_epoch_read, register_head_read, register_tail_read, witness_id,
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
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_observation, live_mp_inv_iff};

/// A receipt and the observation captured by its acquire load. Only this
/// module can construct one. The predecessor includes its original log index.
#[allow(dead_code, reason = "only proof calls carry the acquisition evidence")]
pub(in crate::queues) tracked struct ReadPermit<R, O> {
    ghost source: R,
    ghost observed: O,
    ghost predecessor: Option<R>,
    ghost local_limit: bool,
}

impl<R, O> ReadPermit<R, O> {
    pub(in crate::queues) closed spec fn matches_read(self, entry: R, event: O) -> bool {
        self.source == entry && self.observed == event
    }

    pub(in crate::queues) closed spec fn per_reservation(self) -> bool {
        self.local_limit
    }

    pub(in crate::queues) closed spec fn follows(self, entry: R) -> bool {
        self.predecessor == Some(entry)
    }
}

/// The read used by one strong comparison. The live state fixes the
/// history of that word before the update. The returned stamp selects
/// the logical position that actually matched.
#[allow(dead_code, reason = "only proof calls use the counter observations")]
pub(in crate::queues) tracked struct ReservationLimit {
    ghost point: AtomicPointsTo<i64>,
    ghost view: ThreadView,
    ghost expected: i64,
    ghost positions: Map<nat, int>,
    ghost base: int,
    ghost local: bool,
}

impl ReservationLimit {
    pub(in crate::queues) closed spec fn bound_to(
        self, point: AtomicPointsTo<i64>, view: ThreadView, expected: i64,
    ) -> bool {
        self.point == point && self.view == view && self.expected == expected
    }

    pub(in crate::queues) closed spec fn within_cycle(self, stamp: nat) -> bool {
        self.local ==> self.positions[stamp] - self.base < TICKET_PERIOD
    }

    pub(in crate::queues) proof fn tail<T, S: SlotStorage<T>>(
        key: LiveKey<T, S>, tracked state: &LiveState<T, S>,
        tracked sample: &LiveSample<T, S>, obs: CycleObserver, view: ThreadView,
        tracked load: ReadPermit<TailRead, TicketObservation>,
    ) -> (tracked out: Self)
        requires
            live_inv(key, *state),
            key.sample_ready(*sample, obs, view),
            load.matches_read(sample.tail, sample.tail.1@.0.observation()),
        ensures
            out.bound_to(state.tail, view, sample.tail.1@.0.observation().ticket),
            forall |stamp: nat| #[trigger] out.within_cycle(stamp) == (state.cycle_floor.value() < 0
                ==> state.tails@.positions()[stamp] - sample.tail.1@.1 < TICKET_PERIOD),
    {
        Self {
            point: state.tail, view, expected: sample.tail.1@.0.observation().ticket,
            positions: state.tails@.positions(), base: sample.tail.1@.1,
            local: state.cycle_floor.value() < 0,
        }
    }

    pub(in crate::queues) proof fn renewal<T, S: SlotStorage<T>>(
        key: LiveKey<T, S>, tracked state: &LiveState<T, S>,
        tracked sample: &LiveSample<T, S>, tracked head: &HeadRead,
        obs: CycleObserver, view: ThreadView,
        tracked epoch_load: ReadPermit<TailRead, TicketObservation>,
        tracked head_load: ReadPermit<TailRead, TicketObservation>,
    ) -> (tracked out: Self)
        requires
            live_inv(key, *state),
            key.sample_ready(*sample, obs, view),
            key.head_read_ok(*head, obs),
            epoch_load.matches_read(sample.epoch, sample.epoch.1@.0.observation()),
            epoch_load.follows(sample.tail),
            head_load.matches_read(*head, head.1@.0.observation()),
            head_load.follows(sample.epoch),
            view.contains(head.1@.0.observation().seen),
            sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket,
            unsigned_ticket_distance(sample.epoch.1@.0.observation().ticket, head.1@.0.observation().ticket)
                < key.words.window() as u64,
        ensures
            out.bound_to(state.epoch, view, sample.epoch.1@.0.observation().ticket),
            forall |stamp: nat| #[trigger] out.within_cycle(stamp) == (state.cycle_floor.value() < 0
                ==> state.epochs@.positions()[stamp] - head.1@.1 < TICKET_PERIOD),
    {
        Self {
            point: state.epoch, view, expected: sample.epoch.1@.0.observation().ticket,
            positions: state.epochs@.positions(), base: head.1@.1,
            local: state.cycle_floor.value() < 0,
        }
    }
}

/// A refusal compares two actual reads without attempting a CAS.
#[allow(dead_code, reason = "only proof calls use the counter observations")]
pub(in crate::queues) tracked struct RefusalLimit {
    ghost used: u64,
    ghost window: i64,
    ghost distance: int,
    ghost local: bool,
}

impl RefusalLimit {
    pub(in crate::queues) closed spec fn bound_to(self, used: u64, window: i64) -> bool {
        self.used == used && self.window == window
    }

    pub(in crate::queues) closed spec fn within_cycle(self) -> bool {
        self.local ==> self.distance < TICKET_PERIOD - self.window
    }

    pub(in crate::queues) proof fn from_reads<T, S: SlotStorage<T>>(
        tracked shared: &LiveShared<T, S>, tracked sample: &LiveSample<T, S>,
        tracked head: &HeadRead, obs: CycleObserver, view: ThreadView,
        tracked tail_load: ReadPermit<TailRead, TicketObservation>,
        tracked epoch_load: ReadPermit<TailRead, TicketObservation>,
        tracked head_load: ReadPermit<TailRead, TicketObservation>,
    ) -> (tracked out: Self)
        requires
            shared.constant().words.bounded(),
            shared.constant().sample_ready(*sample, obs, view),
            shared.constant().head_read_ok(*head, obs),
            view.contains(head.1@.0.observation().seen),
            tail_load.matches_read(sample.tail, sample.tail.1@.0.observation()),
            epoch_load.matches_read(sample.epoch, sample.epoch.1@.0.observation()),
            epoch_load.follows(sample.tail),
            head_load.matches_read(*head, head.1@.0.observation()),
            head_load.follows(sample.epoch),
            sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket,
        ensures
            out.bound_to(unsigned_ticket_distance(sample.tail.1@.0.observation().ticket,
                head.1@.0.observation().ticket), shared.constant().words.window()),
            out.within_cycle() == (head_load.per_reservation() ==>
                head.1@.1 - sample.tail.1@.1 < TICKET_PERIOD - shared.constant().words.window()),
    {
        Self {
            used: unsigned_ticket_distance(sample.tail.1@.0.observation().ticket, head.1@.0.observation().ticket),
            window: shared.constant().words.window(), distance: head.1@.1 - sample.tail.1@.1,
            local: head_load.per_reservation(),
        }
    }
}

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
            -> receipt: (Tracked<TailRead>, Tracked<ReadPermit<TailRead, TicketObservation>>)
        requires
            self.loc() == shared.constant().words.tail(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            after_tail matches Some(pr) ==> {
                &&& observations::issued(*pr, shared.constant().tail_reads)
                &&& old(view)@.contains(pr.1@.0.observation().seen)
            },
        ensures
            receipt.1@.matches_read(receipt.0@, receipt.0@.1@.0.observation()),
            shared.constant().tail_read_ok(receipt.0@, *obs),
            receipt.0@.1@.0.observation().ticket == value,
            receipt.0@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            after_tail matches Some(pr) ==> pr.1@.1 <= receipt.0@.1@.1,
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt.0@.1@.0.observation();
                &&& receipt.0@.1@.0.recorded(snap.tail, final(view)@)
                &&& receipt.0@.1@.1 == snap.tails.positions()[observation.stamp]
                &&& load_acquire(snap.tail, old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_tail<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; let tracked permit; }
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
                    let local_limit = state.cycle_floor.value() < 0;
                    let event = TicketObservation {
                        word: self.loc(), ticket: loaded, stamp: read.timestamp, message: read.message_view, seen: view@,
                    };
                    assert(event.word == state.tail.loc());
                    assert(load_acquire(state.tail, before, event.seen, event.ticket, event.stamp, event.message));
                    receipt = register_tail_read(key, &mut state, evidence);
                    permit = ReadPermit {
                        source: receipt,
                        observed: event,
                        predecessor: None,
                        local_limit,
                    };
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(receipt), Tracked(permit)) }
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
            -> receipt: (Tracked<EpochRead>, Tracked<ReadPermit<TailRead, TicketObservation>>)
        requires
            self.loc() == shared.constant().words.epoch(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().tail_read_ok(*tail_read, *obs),
            tail_read.1@.0.observation().ticket & RESIZING == 0,
            old(view)@.contains(tail_read.1@.0.observation().seen),
        ensures
            receipt.1@.matches_read(receipt.0@, receipt.0@.1@.0.observation()),
            receipt.1@.follows(*tail_read),
            shared.constant().epoch_read_ok(receipt.0@, *obs),
            receipt.0@.1@.0.observation().ticket == value,
            receipt.0@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            tail_read.1@.1 <= receipt.0@.1@.1,
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt.0@.1@.0.observation();
                &&& receipt.0@.1@.0.recorded(snap.epoch, final(view)@)
                &&& receipt.0@.1@.1 == snap.epochs.positions()[observation.stamp]
                &&& load_acquire(snap.epoch, old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_epoch<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; let tracked permit; }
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
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    let local_limit = state.cycle_floor.value() < 0;
                    let event = TicketObservation {
                        word: self.loc(), ticket: loaded, stamp: read.timestamp, message: read.message_view, seen: view@,
                    };
                    assert(event.word == state.epoch.loc());
                    assert(load_acquire(state.epoch, before, event.seen, event.ticket, event.stamp, event.message));
                    receipt = register_epoch_read(key, &mut state, evidence);
                    permit = ReadPermit {
                        source: receipt,
                        observed: event,
                        predecessor: Some(*tail_read),
                        local_limit,
                    };
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(receipt), Tracked(permit)) }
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
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(credit): Tracked<Option<&EpochRead>>
            -> receipt: (Tracked<HeadRead>, Tracked<ReadPermit<TailRead, TicketObservation>>)
        requires
            self.loc() == shared.constant().words.head(),
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            credit matches Some(er) ==> {
                &&& shared.constant().epoch_read_ok(*er, *obs)
                &&& old(view)@.contains(er.1@.0.observation().seen)
            },
        ensures
            receipt.1@.matches_read(receipt.0@, receipt.0@.1@.0.observation()),
            credit matches Some(er) ==> receipt.1@.follows(*er),
            shared.constant().head_read_ok(receipt.0@, *obs),
            !receipt.1@.per_reservation() ==>
                receipt.0@.1@.1 - obs_floor(obs.token) < TICKET_PERIOD - shared.constant().words.window(),
            receipt.0@.1@.0.observation().ticket == value,
            receipt.0@.1@.0.observation().seen == final(view)@,
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            credit matches Some(er) ==> shared.constant().words.bounded() ==>
                er.1@.1 <= receipt.0@.1@.1 + shared.constant().words.window(),
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                let observation = receipt.0@.1@.0.observation();
                &&& receipt.0@.1@.0.recorded(snap.head.word(), final(view)@)
                &&& receipt.0@.1@.1 == snap.head.positions()[observation.stamp]
                &&& load_acquire(snap.head.word(), old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_head<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; let tracked permit; }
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
                    if 0 <= state.cycle_floor.value() {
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
                    }
                    if let Some(er) = credit {
                        if key.words.bounded() {
                            bounded_epoch_head_credit(key, &state, er, before, read.timestamp);
                        }
                    }
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    let local_limit = state.cycle_floor.value() < 0;
                    let event = TicketObservation {
                        word: self.loc(), ticket: loaded, stamp: read.timestamp, message: read.message_view, seen: view@,
                    };
                    assert(event.word == state.head.0.loc());
                    assert(load_acquire(state.head.0, before, event.seen, event.ticket, event.stamp, event.message));
                    receipt = register_head_read(key, &mut state, evidence);
                    permit = ReadPermit {
                        source: receipt,
                        observed: event,
                        predecessor: match credit { Some(er) => Some(*er), None => None },
                        local_limit,
                    };
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(receipt), Tracked(permit)) }
        value
    }
}
