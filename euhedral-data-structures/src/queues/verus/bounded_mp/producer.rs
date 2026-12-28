// verus: proven
//! Multi-producer sampling, refusal, epoch renewal, claim, and slot publication transitions.

use super::logs::{
    CounterEntry, CounterSnap, counter_log_authenticate, counter_log_preserve, counter_log_record,
    window_log_advance, window_log_relates, window_log_snapshot, window_publish_facts,
    window_reserve_facts,
};
use super::state::{
    BoundedMpAccess, BoundedMpKey, BoundedMpPred, BoundedMpState, ClaimProof, ClaimReceipt,
    EpochSample, HeadObs, MpLife, TailSample, counter_words_inv, expose_pred, full_window,
    ledger_inv, life_inv,
};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::bounded_mp_slot::{BoundedMpSlotSpec, LinkWord};
use crate::queues::chunk::empty_slots::sealed::Sealed;
use crate::queues::queue_utils::{INCREMENT, RESIZING};
use crate::queues::sp_access::counter_limits::{
    LiveEpochObs, LiveHeadObs, LiveTailObs, epoch_grounded, tail_step_bounded,
};
use crate::queues::sp_access::verus::multi_producer::{
    claim_keeps, coherent, coherent_epoch_bounds, covering_in_view,
    distinct_tickets_differ_in_position, epoch_append_keeps, epoch_value_fixes_position_from,
    head_covered, head_covered_after_tail_write, read_credit, renewal_fits_from_head,
    same_ticket_same_position, seen_by, tail_write_credit,
};
use crate::queues::sp_access::verus::{
    HeadRight, MpEpochHistory, MpTailHistory, TicketEvidence, TicketObservation,
};
use crate::queues::verus::bounded_reuse_view::SlotRetirement;
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_physical::life::seen_at;
use crate::queues::verus::growing_physical::life::{Life, PosState};
use crate::queues::verus::ownership::{
    LedgerEvent, Occurrence, OwnsOccurrence, QueueEvent, QueueWrite, Refusal, Reservation, Slot,
    Window, prove_permission_absent,
};
use crate::queues::verus::sp_credit::{
    TICKET_PERIOD, exact_wrapping_credit, represents, sees_latest,
};
use crate::queues::verus::ticket_period::{
    bounded_full_distance, exact_observed_head_distance, unsigned_ticket_distance,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, load_acquire,
    store_release, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::wrapping::i64_specs::wrapping_add;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type EpochCasRest<T, S> = (
    super::state::LedgerState<T>,
    (
        (
            (AtomicPointsTo<i64>, Ghost<MpTailHistory>),
            (MpEpochHistory, crate::queues::sp_access::verus::HeadParts),
        ),
        (super::state::CounterLogs, super::state::CounterMeta),
        (
            super::state::MpLifeParts<T, S>,
            (
                super::state::MpLifeReader<T, S>,
                vstd::resource::ghost_var::GhostVarAuth<crate::queues::consumer_reader::ReaderProgress>,
            ),
        ),
    ),
);

pub(in crate::queues) type TailCasRest<T, S> = (
    super::state::LedgerState<T>,
    (
        (
            MpTailHistory,
            (
                (AtomicPointsTo<i64>, Ghost<MpEpochHistory>),
                crate::queues::sp_access::verus::HeadParts,
            ),
        ),
        (super::state::CounterLogs, super::state::CounterMeta),
        (
            super::state::MpLifeParts<T, S>,
            (
                super::state::MpLifeReader<T, S>,
                vstd::resource::ghost_var::GhostVarAuth<crate::queues::consumer_reader::ReaderProgress>,
            ),
        ),
    ),
);

#[allow(private_bounds, reason = "bounded multi-producer slot spec stays inside crate::queues")]
impl<T, S: SlotStorage<T>> BoundedMpAccess<T, S> {
    pub(in crate::queues) proof fn borrow_tail_pt<'a>(
        tracked &self,
        tracked state: &'a BoundedMpState<T, S>,
    ) -> (tracked pt: &'a AtomicPointsTo<i64>)
        requires BoundedMpPred::inv(self.key(), *state),
        ensures
            pt.loc() == self.key().tail_loc,
            *pt == state.1.0.0.0.0,
    {
        self.expose_fields();
        expose_pred(self.key(), *state);
        reveal(counter_words_inv);
        &state.1.0.0.0.0
    }

    pub(in crate::queues) proof fn finish_sample_tail(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        val: i64,
        load: LoadData,
        tracked live: LiveTailObs,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, TailSample))
        requires
            BoundedMpPred::inv(self.key(), state),
            load.order == Ordering::Acquire,
            load_acquire(state.1.0.0.0.0, old_view, new_view, val, load.timestamp, load.message_view),
            live.observation() == (TicketObservation {
                word: self.key().tail_loc,
                ticket: val,
                stamp: load.timestamp,
                message: load.message_view,
                seen: new_view,
            }),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1.valid(self, val, new_view),
            new_view.contains(self.base_view()),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(counter_words_inv);
        let tracked (ledger_state, ((words, (logs, meta)), life_state)) = state;
        let tracked (mut tail_log, (epoch_log, head_log)) = logs;
        let ghost tail_pt = words.0.0;
        let ghost tails = words.0.1@;
        tails.positions_cover(tail_pt);
        let ghost pos = tails.positions()[load.timestamp];
        let ghost obs = TicketObservation {
            word: key.tail_loc,
            ticket: val,
            stamp: load.timestamp,
            message: load.message_view,
            seen: new_view,
        };
        let ghost evidence = TicketEvidence::from_observation(obs);
        let ghost entry = CounterEntry {
            stamp: load.timestamp,
            ticket: val,
            message: load.message_view,
            pos,
            source: None,
        };
        let tracked snap = counter_log_record(
            &mut tail_log, &self.tail_log, tail_pt, tails.positions(), None, entry,
        );
        ThreadView::contains_trans(new_view, load.message_view, key.base_view);
        let tracked sample = TailSample { snap, live, evidence, at_load: tail_pt };
        let tracked new_state = (
            ledger_state,
            ((words, ((tail_log, (epoch_log, head_log)), meta)), life_state),
        );
        expose_pred(key, new_state);
        (new_state, sample)
    }

    pub(in crate::queues) proof fn borrow_epoch_pt<'a>(
        tracked &self,
        tracked state: &'a BoundedMpState<T, S>,
    ) -> (tracked pt: &'a AtomicPointsTo<i64>)
        requires BoundedMpPred::inv(self.key(), *state),
        ensures
            pt.loc() == self.key().epoch_loc,
            *pt == state.1.0.0.1.0.0,
    {
        self.expose_fields();
        expose_pred(self.key(), *state);
        reveal(counter_words_inv);
        &state.1.0.0.1.0.0
    }

    pub(in crate::queues) proof fn finish_sample_epoch(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked tail_sample: &TailSample,
        tail_val: i64,
        val: i64,
        load: LoadData,
        tracked live: LiveEpochObs,
        mid: ThreadView,
        new_view: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, EpochSample))
        requires
            BoundedMpPred::inv(self.key(), state),
            tail_sample.valid(self, tail_val, mid),
            load.order == Ordering::Acquire,
            load_acquire(state.1.0.0.1.0.0, mid, new_view, val, load.timestamp, load.message_view),
            live.observation() == (TicketObservation {
                word: self.key().epoch_loc,
                ticket: val,
                stamp: load.timestamp,
                message: load.message_view,
                seen: new_view,
            }),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1.valid(self, val, new_view),
            new_view.contains(self.base_view()),
            tail_sample.snap.1@.pos <= out.1.snap.1@.pos,
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(counter_words_inv);
        let tracked (ledger_state, ((words, (logs, meta)), life_state)) = state;
        let tracked (mut tail_log, (mut epoch_log, head_log)) = logs;
        let ghost epoch_source = meta.0@;
        let ghost tail_pt = words.0.0;
        let ghost tails = words.0.1@;
        let ghost epoch_pt = words.1.0.0;
        let ghost epochs = words.1.0.1@;
        counter_log_authenticate(&mut tail_log, &self.tail_log, &tail_sample.snap, tail_pt, tails.positions(), None);
        tail_sample.at_load.get_timestamp_loc(tail_pt, tail_sample.evidence.observation().seen);
        tail_pt.get_timestamp_monotonic(mid, tail_sample.evidence.observation().seen);
        assert(tail_sample.evidence.recorded(tail_pt, mid));

        epochs.positions_cover(epoch_pt);
        let ghost pos = epochs.positions()[load.timestamp];
        assert(epochs.positions().contains_key(load.timestamp));
        assert(epoch_source.contains_key(load.timestamp));
        coherent_epoch_bounds(tails, tail_pt, epochs, epoch_pt, key.window_width(), load.timestamp);
        let ghost obs = TicketObservation {
            word: key.epoch_loc,
            ticket: val,
            stamp: load.timestamp,
            message: load.message_view,
            seen: new_view,
        };
        let ghost evidence = TicketEvidence::from_observation(obs);
        read_credit(
            tails, tail_pt, epochs, epoch_pt, key.window_width(),
            tail_sample.evidence, evidence, mid, new_view, load,
        );
        let ghost entry = CounterEntry {
            stamp: load.timestamp,
            ticket: val,
            message: load.message_view,
            pos,
            source: epoch_source[load.timestamp],
        };
        let tracked snap = counter_log_record(
            &mut epoch_log, &self.epoch_log, epoch_pt, epochs.positions(), Some(epoch_source), entry,
        );
        ThreadView::contains_trans(new_view, load.message_view, key.base_view);
        let tracked sample = EpochSample { snap, live, evidence, at_load: epoch_pt };
        let tracked new_state = (
            ledger_state,
            ((words, ((tail_log, (epoch_log, head_log)), meta)), life_state),
        );
        expose_pred(key, new_state);
        (new_state, sample)
    }

    pub(in crate::queues) proof fn borrow_head_pt<'a>(
        tracked &self,
        tracked state: &'a BoundedMpState<T, S>,
    ) -> (tracked pt: &'a AtomicPointsTo<i64>)
        requires BoundedMpPred::inv(self.key(), *state),
        ensures
            pt.loc() == self.key().head_loc,
            *pt == state.1.0.0.1.1.0,
    {
        self.expose_fields();
        expose_pred(self.key(), *state);
        reveal(counter_words_inv);
        HeadRight::original_word(state.1.0.0.1.1);
        &state.1.0.0.1.1.0
    }

    pub(in crate::queues) proof fn finish_observe_head(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        val: i64,
        load: LoadData,
        tracked live: LiveHeadObs,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, HeadObs))
        requires
            BoundedMpPred::inv(self.key(), state),
            load.order == Ordering::Acquire,
            load_acquire(state.1.0.0.1.1.0, old_view, new_view, val, load.timestamp, load.message_view),
            live.observation() == (TicketObservation {
                word: self.key().head_loc,
                ticket: val,
                stamp: load.timestamp,
                message: load.message_view,
                seen: new_view,
            }),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1.valid(self, val, new_view),
            new_view.contains(self.base_view()),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(counter_words_inv);
        HeadRight::original_word(state.1.0.0.1.1);
        let tracked (ledger_state, ((words, (logs, meta)), life_state)) = state;
        let tracked (tail_log, (epoch_log, mut head_log)) = logs;
        let ghost head = HeadRight::from_parts(words.1.1);
        assert(head.word().hist().contains_timestamp(load.timestamp));
        assert(head.positions().contains_key(load.timestamp));
        let ghost pos = head.positions()[load.timestamp];
        let ghost obs = TicketObservation {
            word: key.head_loc,
            ticket: val,
            stamp: load.timestamp,
            message: load.message_view,
            seen: new_view,
        };
        let ghost evidence = TicketEvidence::from_observation(obs);
        let ghost entry = CounterEntry {
            stamp: load.timestamp,
            ticket: val,
            message: load.message_view,
            pos,
            source: None,
        };
        let tracked snap = counter_log_record(
            &mut head_log, &self.head_log, head.word(), head.positions(), None, entry,
        );
        ThreadView::contains_trans(new_view, load.message_view, key.base_view);
        let tracked sample = HeadObs { snap, live, evidence, at_load: head.word() };
        let tracked new_state = (
            ledger_state,
            ((words, ((tail_log, (epoch_log, head_log)), meta)), life_state),
        );
        expose_pred(key, new_state);
        (new_state, sample)
    }

    pub(in crate::queues) proof fn prepare_bounded_full(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked tail_snap: &CounterSnap,
        tracked epoch_snap: &CounterSnap,
        tracked head_snap: &CounterSnap,
        tail_ev: TicketEvidence,
        epoch_ev: TicketEvidence,
        head_ev: TicketEvidence,
        tail_at_load: AtomicPointsTo<i64>,
        epoch_at_load: AtomicPointsTo<i64>,
        head_at_load: AtomicPointsTo<i64>,
        tail_val: i64,
        head_val: i64,
        seen: ThreadView,
    ) -> (tracked out: (
        BoundedMpState<T, S>,
        Ghost<(MpTailHistory, AtomicPointsTo<i64>, MpEpochHistory, AtomicPointsTo<i64>, HeadRight)>,
    ))
        requires
            BoundedMpPred::inv(self.key(), state),
            TailSample::valid_parts(*tail_snap, tail_ev, tail_at_load, self, tail_val, seen),
            EpochSample::valid_parts(*epoch_snap, epoch_ev, epoch_at_load, self, tail_val, seen),
            HeadObs::valid_parts(*head_snap, head_ev, head_at_load, self, head_val, seen),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            ({
                let (tails, tail_pt, epochs, epoch_pt, head) = out.1@;
                &&& tails.valid(tail_pt)
                &&& epochs.valid(epoch_pt)
                &&& head.valid()
                &&& coherent(tails, tail_pt, epochs, epoch_pt, self.key().window_width())
                &&& head_covered(tails, tail_pt, head)
                &&& 0 < self.key().window_width() < TICKET_PERIOD
                &&& tail_step_bounded(tails)
                &&& epoch_grounded(epochs, head, self.key().window_width())
                &&& tail_ev.recorded(tail_pt, seen)
                &&& epoch_ev.recorded(epoch_pt, seen)
                &&& head_ev.recorded(head.word(), seen)
                &&& tails.positions().contains_key(tail_ev.observation().stamp)
                &&& tails.positions()[tail_ev.observation().stamp] == tail_snap.1@.pos
                &&& epochs.positions().contains_key(epoch_ev.observation().stamp)
                &&& epochs.positions()[epoch_ev.observation().stamp] == epoch_snap.1@.pos
                &&& head.positions().contains_key(head_ev.observation().stamp)
                &&& head.positions()[head_ev.observation().stamp] == head_snap.1@.pos
            }),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(counter_words_inv);
        let tracked (ledger_state, ((words, (logs, meta)), life_state)) = state;
        let tracked (mut tail_log, (mut epoch_log, mut head_log)) = logs;
        let ghost tail_pt = words.0.0;
        let ghost tails = words.0.1@;
        let ghost epoch_pt = words.1.0.0;
        let ghost epochs = words.1.0.1@;
        let ghost epoch_source = meta.0@;
        let ghost head = HeadRight::from_parts(words.1.1);

        counter_log_authenticate(&mut tail_log, &self.tail_log, tail_snap, tail_pt, tails.positions(), None);
        counter_log_authenticate(&mut epoch_log, &self.epoch_log, epoch_snap, epoch_pt, epochs.positions(), Some(epoch_source));
        counter_log_authenticate(&mut head_log, &self.head_log, head_snap, head.word(), head.positions(), None);

        tail_at_load.get_timestamp_loc(tail_pt, tail_ev.observation().seen);
        tail_pt.get_timestamp_monotonic(seen, tail_ev.observation().seen);
        epoch_at_load.get_timestamp_loc(epoch_pt, epoch_ev.observation().seen);
        epoch_pt.get_timestamp_monotonic(seen, epoch_ev.observation().seen);
        head_at_load.get_timestamp_loc(head.word(), head_ev.observation().seen);
        head.word().get_timestamp_monotonic(seen, head_ev.observation().seen);

        assert(epoch_grounded(epochs, head, key.window_width())) by {
            assert forall|e: nat| #[trigger] epochs.positions().contains_key(e) implies (
                epochs.positions()[e] == key.window_width()
                || exists|h: nat| #[trigger] head.positions().contains_key(h)
                    && epochs.positions()[e] == head.positions()[h] + key.window_width()
            ) by {
                match epoch_source[e] {
                    None => {}
                    Some(h) => {
                        assert(head.positions().contains_key(h));
                        assert(epochs.positions()[e] == head.positions()[h] + key.window_width());
                    }
                }
            };
        };

        let tracked new_state = (
            ledger_state,
            ((words, ((tail_log, (epoch_log, head_log)), meta)), life_state),
        );
        expose_pred(key, new_state);
        (new_state, Ghost((tails, tail_pt, epochs, epoch_pt, head)))
    }

    proof fn equal_modulo_epoch(tail_val: i64, tail_pos: int, epoch_pos: int)
        requires represents(tail_val, tail_pos), represents(tail_val, epoch_pos),
        ensures (epoch_pos - tail_pos) % TICKET_PERIOD == 0,
    {
        assert(((epoch_pos - tail_pos) % TICKET_PERIOD) == 0) by {
            lemma_fundamental_div_mod(tail_pos - tail_val as int, TICKET_PERIOD);
            lemma_fundamental_div_mod(epoch_pos - tail_val as int, TICKET_PERIOD);
            let q1 = (tail_pos - tail_val as int) / TICKET_PERIOD;
            let q2 = (epoch_pos - tail_val as int) / TICKET_PERIOD;
            assert(epoch_pos - tail_pos == TICKET_PERIOD * (q2 - q1) + 0) by (nonlinear_arith)
                requires
                    tail_pos - tail_val as int == TICKET_PERIOD * q1,
                    epoch_pos - tail_val as int == TICKET_PERIOD * q2;
            lemma_fundamental_div_mod_converse_mod(epoch_pos - tail_pos, TICKET_PERIOD, q2 - q1, 0);
        };
    }

    proof fn full_slot_counts(head: int, tail: int, epoch: int, capacity: int)
        requires
            0 <= head <= tail <= epoch,
            head % 2 == 0, tail % 2 == 0, epoch % 2 == 0,
            (epoch - tail) % TICKET_PERIOD == 0,
            capacity * 2 <= tail - head,
        ensures
            head == 2 * ((head / 2) as nat),
            tail == 2 * ((tail / 2) as nat),
            epoch == 2 * ((epoch / 2) as nat),
            ((head / 2) as nat) + capacity <= (tail / 2) as nat,
            ((2 * ((epoch / 2) as nat) - 2 * ((tail / 2) as nat)) % TICKET_PERIOD) == 0,
    {
        lemma_fundamental_div_mod(head, 2);
        lemma_fundamental_div_mod(tail, 2);
        lemma_fundamental_div_mod(epoch, 2);
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn finish_bounded_full(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked writer: &QueueWrite,
        tracked tail_snap: &CounterSnap,
        tracked epoch_snap: &CounterSnap,
        tracked head_snap: &CounterSnap,
        tail_ev: TicketEvidence,
        epoch_ev: TicketEvidence,
        head_ev: TicketEvidence,
        tail_at_load: AtomicPointsTo<i64>,
        epoch_at_load: AtomicPointsTo<i64>,
        head_at_load: AtomicPointsTo<i64>,
        tail_val: i64,
        head_val: i64,
        seen: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, Ghost<Refusal<T>>))
        requires
            BoundedMpPred::inv(self.key(), state),
            writer.id() == self.credential_id(),
            TailSample::valid_parts(*tail_snap, tail_ev, tail_at_load, self, tail_val, seen),
            EpochSample::valid_parts(*epoch_snap, epoch_ev, epoch_at_load, self, tail_val, seen),
            HeadObs::valid_parts(*head_snap, head_ev, head_at_load, self, head_val, seen),
            tail_snap.1@.pos <= epoch_snap.1@.pos,
            unsigned_ticket_distance(tail_val, head_val) as int == self.key().window_width(),
            head_snap.1@.pos - tail_snap.1@.pos < TICKET_PERIOD - self.key().window_width(),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1@.observes(self.ledger_id(), self.queue_id(), self.capacity()),
            writer.progress() matches Some(frontier) ==> frontier.tail == out.1@.at_check.tail(),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(counter_words_inv);
        reveal(ledger_inv);
        let tracked (ledger_state, ((words, (logs, meta)), life_state)) = state;
        let tracked (mut tail_log, (mut epoch_log, mut head_log)) = logs;
        let ghost tail_pt = words.0.0;
        let ghost tails = words.0.1@;
        let ghost epoch_pt = words.1.0.0;
        let ghost epochs = words.1.0.1@;
        let ghost epoch_source = meta.0@;
        let ghost head = HeadRight::from_parts(words.1.1);
        let ghost life = Life::from_parts(life_state.0);
        let ghost rp = life_state.1.1@;
        assert(0 <= rp.published <= life.consumed <= life.end) by { reveal(life_inv); };
        let ghost items = ledger_state.1.1.1@;
        writer.observe(&ledger_state.1.0.0.1);
        assert(full_window(key, life, items).tail() == life.end);
        assert(writer.progress() matches Some(frontier) ==> frontier.tail == life.end);

        counter_log_authenticate(&mut tail_log, &self.tail_log, tail_snap, tail_pt, tails.positions(), None);
        counter_log_authenticate(&mut epoch_log, &self.epoch_log, epoch_snap, epoch_pt, epochs.positions(), Some(epoch_source));
        counter_log_authenticate(&mut head_log, &self.head_log, head_snap, head.word(), head.positions(), None);

        let ghost tail_pos = tail_snap.1@.pos;
        let ghost epoch_pos = epoch_snap.1@.pos;
        let ghost head_pos = head_snap.1@.pos;

        Self::equal_modulo_epoch(tail_val, tail_pos, epoch_pos);
        assert(0 < key.window_width() <= i64::MAX);
        bounded_full_distance(tail_val, head_val, key.window_width() as i64, tail_pos, head_pos);
        assert(key.window_width() <= tail_pos - head_pos);

        tails.positions_cover(tail_pt);
        assert(tail_ev.observation().stamp <= tails.tip());
        if tail_ev.observation().stamp < tails.tip() {
            assert(tail_pos < tails.positions()[tails.tip()]);
        }
        assert(tail_pos <= 2 * life.end);

        assert(head.word().hist().contains_timestamp(head_ev.observation().stamp));
        assert(head_ev.observation().stamp <= head.tip());
        if head_ev.observation().stamp < head.tip() {
            assert(head_pos <= head.positions()[head.tip()]);
        }
        assert(head_pos <= 2 * rp.published);
        assert(head_pos <= 2 * life.consumed);

        let ghost cur = full_window(key, life, items);
        let tracked ev = self.ledger.observe(&ledger_state.0.0);
        let tracked cert = QueueEvent::from_token(ev);

        Self::full_slot_counts(head_pos, tail_pos, epoch_pos, key.capacity as int);
        let ghost refusal_val = Refusal {
            at_check: cur,
            head_read: (head_pos / 2) as nat,
            tail_read: (tail_pos / 2) as nat,
            epoch_read: (epoch_pos / 2) as nat,
            observed: cert,
        };
        assert(refusal_val.observes(self.ledger_id(), self.queue_id(), self.capacity()));

        let tracked new_state = (
            ledger_state,
            ((words, ((tail_log, (epoch_log, head_log)), meta)), life_state),
        );
        expose_pred(key, new_state);
        (new_state, Ghost(refusal_val))
    }

    #[verifier::spinoff_prover]
    proof fn renew_epoch_step_proof(
        key: BoundedMpKey<T, S>,
        current: i64,
        head_val: i64,
        next_epoch: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        event: euhedral_weak_memory::atomic_weak::UpdateData,
        tail_pt: AtomicPointsTo<i64>,
        tails: MpTailHistory,
        old_epoch_pt: AtomicPointsTo<i64>,
        epoch_pt: AtomicPointsTo<i64>,
        old_epochs: MpEpochHistory,
        tracked epochs: &mut MpEpochHistory,
        head: HeadRight,
        tail_ev: TicketEvidence,
        epoch_ev: TicketEvidence,
        head_ev: TicketEvidence,
        tail_pos: int,
        epoch_pos: int,
        head_pos: int,
    )
        requires
            key.key_valid(),
            tail_pt.loc() == key.tail_loc,
            old_epoch_pt.loc() == key.epoch_loc,
            head.word().loc() == key.head_loc,
            tails.valid(tail_pt),
            old_epochs.valid(old_epoch_pt),
            head.valid(),
            *old(epochs) == old_epochs,
            coherent(tails, tail_pt, old_epochs, old_epoch_pt, key.window_width()),
            head_covered(tails, tail_pt, head),
            tail_ev.recorded(tail_pt, old_view),
            epoch_ev.recorded(old_epoch_pt, old_view),
            head_ev.recorded(head.word(), old_view),
            tail_ev.observation().ticket == current,
            epoch_ev.observation().ticket == current,
            head_ev.observation().ticket == head_val,
            tails.positions().contains_key(tail_ev.observation().stamp),
            tails.positions()[tail_ev.observation().stamp] == tail_pos,
            old_epochs.positions().contains_key(epoch_ev.observation().stamp),
            old_epochs.positions()[epoch_ev.observation().stamp] == epoch_pos,
            head.positions().contains_key(head_ev.observation().stamp),
            head.positions()[head_ev.observation().stamp] == head_pos,
            represents(current, tail_pos),
            represents(current, epoch_pos),
            represents(head_val, head_pos),
            tail_pos <= epoch_pos,
            head_pos % 2 == 0,
            (unsigned_ticket_distance(current, head_val) as int) < key.window_width(),
            next_epoch == wrapping_add(head_val, key.window_width() as i64),
            euhedral_weak_memory::atomic_weak::update_success(
                old_epoch_pt, epoch_pt, old_view, new_view, current, next_epoch, Ordering::AcqRel, event,
            ),
            old_epochs.before_recurrence(epoch_ev.observation().stamp),
            old_epochs.positions().contains_key(event.load_timestamp),
            old_epochs.positions()[event.load_timestamp] - head_pos < TICKET_PERIOD,
        ensures ({
            let write_stamp = event.load_timestamp + 1;
            let new_pos = head_pos + key.window_width();
            &&& final(epochs).valid(epoch_pt)
            &&& final(epochs).positions() == old_epochs.positions().insert(write_stamp, new_pos)
            &&& coherent(tails, tail_pt, *final(epochs), epoch_pt, key.window_width())
            &&& represents(next_epoch, new_pos)
            &&& new_pos % 2 == 0
            &&& tail_pos < new_pos
            &&& next_epoch != current
        }),
    {
        let ghost es = epoch_ev.observation().stamp;
        let ghost read_stamp = event.load_timestamp;
        let ghost write_stamp = read_stamp + 1;
        let ghost new_pos = head_pos + key.window_width();

        old_epochs.positions_cover(old_epoch_pt);
        assert(old_epoch_pt.hist().get_value(read_stamp) == Some(current));
        assert(es <= read_stamp);
        epoch_value_fixes_position_from(old_epochs, old_epoch_pt, current, es, read_stamp);
        assert(old_epochs.positions()[read_stamp] == epoch_pos);

        assert(
            head_pos <= epoch_pos
            && 0 <= epoch_pos - head_pos < key.window_width()
            && epoch_pos < new_pos
            && new_pos <= tails.positions()[tails.tip()] + key.window_width()
            && new_pos % 2 == 0
        ) by {
            let ghost covering = covering_in_view(tails, tail_pt, head, old_view, head_ev);
            tails.positions_cover(tail_pt);
            assert(tail_pt.hist().contains_timestamp(covering));
            let ghost credit = tail_write_credit(tails, tail_pt, old_epochs, old_epoch_pt, key.window_width(), covering);
            old_epoch_pt.get_timestamp_monotonic(old_view, tail_pt.hist().thread_view(covering));
            assert(seen_by(old_epoch_pt, old_view, credit));
            assert(credit <= read_stamp);
            if credit < read_stamp {
                assert(old_epochs.positions()[credit] <= old_epochs.positions()[read_stamp]);
            }
            assert(head_pos <= tails.positions()[covering]);
            assert(head_pos <= epoch_pos);
            assert(epoch_pos - head_pos < TICKET_PERIOD);
            exact_observed_head_distance(current, head_val, epoch_pos, head_pos);
            assert(0 <= epoch_pos - head_pos < key.window_width());
            assert(epoch_pos < new_pos);
            assert(covering <= tails.tip());
            if covering < tails.tip() {
                assert(tails.positions()[covering] < tails.positions()[tails.tip()]);
            }
            assert(new_pos <= tails.positions()[tails.tip()] + key.window_width());
            assert(new_pos % 2 == 0);
        };

        renewal_fits_from_head(
            tails, tail_pt, old_epochs, old_epoch_pt, head, key.window_width(),
            old_view, head_ev, current,
        );
        exact_wrapping_credit(head_val, head_val, key.window_width() as i64, head_pos, head_pos);
        assert(represents(next_epoch, new_pos));
        if next_epoch == current {
            same_ticket_same_position(current, epoch_pos, new_pos);
            assert(false);
        }

        epochs.record_renewal(
            old_epoch_pt, epoch_pt, old_view, epoch_ev,
            next_epoch, event, new_pos,
        );
        epoch_append_keeps(
            tails, tail_pt, old_epochs, old_epoch_pt, key.window_width(),
            *epochs, epoch_pt, next_epoch, write_stamp, event.store_message_view, new_pos,
        );
    }

    #[verifier::spinoff_prover]
    proof fn finish_renew_epoch_proof(
        tracked &self,
        key: BoundedMpKey<T, S>,
        current: i64,
        head_val: i64,
        next_epoch: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        event: euhedral_weak_memory::atomic_weak::UpdateData,
        tail_pt: AtomicPointsTo<i64>,
        tails: MpTailHistory,
        old_epoch_pt: AtomicPointsTo<i64>,
        epoch_pt: AtomicPointsTo<i64>,
        old_epochs: MpEpochHistory,
        tracked epochs: &mut MpEpochHistory,
        head_parts: crate::queues::sp_access::verus::HeadParts,
        tracked tail_log: &mut super::logs::CounterLog,
        tracked epoch_log: &mut super::logs::CounterLog,
        tracked head_log: &mut super::logs::CounterLog,
        old_epoch_source: Map<nat, Option<nat>>,
        tail_meta: (Ghost<Map<int, nat>>, Ghost<nat>),
        life: MpLife<T, S>,
        rp: crate::queues::consumer_reader::ReaderProgress,
        tracked tail_sample: &TailSample,
        tracked epoch_snap: &CounterSnap,
        epoch_ev: TicketEvidence,
        epoch_at_load: AtomicPointsTo<i64>,
        tracked head_snap: &CounterSnap,
        head_ev: TicketEvidence,
        head_at_load: AtomicPointsTo<i64>,
        tracked new_live: LiveEpochObs,
    ) -> (tracked out: (EpochSample, Ghost<Map<nat, Option<nat>>>))
        requires
            key == self.key(),
            key.key_valid(),
            self.tail_log == key.tail_log,
            self.epoch_log == key.epoch_log,
            self.head_log == key.head_log,
            tail_sample.valid(self, current, old_view),
            EpochSample::valid_parts(*epoch_snap, epoch_ev, epoch_at_load, self, current, old_view),
            HeadObs::valid_parts(*head_snap, head_ev, head_at_load, self, head_val, old_view),
            tail_sample.snap.1@.pos <= epoch_snap.1@.pos,
            (unsigned_ticket_distance(current, head_val) as int) < key.window_width(),
            next_epoch == wrapping_add(head_val, key.window_width() as i64),
            *old(epochs) == old_epochs,
            counter_words_inv(
                key,
                ((tail_pt, Ghost(tails)), ((old_epoch_pt, Ghost(old_epochs)), head_parts)),
                (Ghost(old_epoch_source), tail_meta),
                life,
                rp,
            ),
            super::state::counter_logs_inv(
                key,
                ((tail_pt, Ghost(tails)), ((old_epoch_pt, Ghost(old_epochs)), head_parts)),
                (*old(tail_log), (*old(epoch_log), *old(head_log))),
                (Ghost(old_epoch_source), tail_meta),
            ),
            euhedral_weak_memory::atomic_weak::update_success(
                old_epoch_pt, epoch_pt, old_view, new_view, current, next_epoch, Ordering::AcqRel, event,
            ),
            old_epochs.before_recurrence(epoch_ev.observation().stamp),
            old_epochs.positions().contains_key(event.load_timestamp),
            old_epochs.positions()[event.load_timestamp] - head_snap.1@.pos < TICKET_PERIOD,
            new_live.observation() == (TicketObservation {
                word: key.epoch_loc,
                ticket: next_epoch,
                stamp: event.load_timestamp + 1,
                message: event.store_message_view,
                seen: new_view,
            }),
        ensures
            out.0.valid(self, next_epoch, new_view),
            tail_sample.snap.1@.pos < out.0.snap.1@.pos,
            next_epoch != current,
            counter_words_inv(
                key,
                ((tail_pt, Ghost(tails)), ((epoch_pt, Ghost(*final(epochs))), head_parts)),
                (out.1, tail_meta),
                life,
                rp,
            ),
            super::state::counter_logs_inv(
                key,
                ((tail_pt, Ghost(tails)), ((epoch_pt, Ghost(*final(epochs))), head_parts)),
                (*final(tail_log), (*final(epoch_log), *final(head_log))),
                (out.1, tail_meta),
            ),
    {
        reveal(counter_words_inv);
        let ghost head = HeadRight::from_parts(head_parts);
        counter_log_authenticate(tail_log, &self.tail_log, &tail_sample.snap, tail_pt, tails.positions(), None);
        counter_log_authenticate(epoch_log, &self.epoch_log, epoch_snap, old_epoch_pt, old_epochs.positions(), Some(old_epoch_source));
        counter_log_authenticate(head_log, &self.head_log, head_snap, head.word(), head.positions(), None);

        tail_sample.at_load.get_timestamp_loc(tail_pt, tail_sample.evidence.observation().seen);
        tail_pt.get_timestamp_monotonic(old_view, tail_sample.evidence.observation().seen);
        epoch_at_load.get_timestamp_loc(old_epoch_pt, epoch_ev.observation().seen);
        old_epoch_pt.get_timestamp_monotonic(old_view, epoch_ev.observation().seen);
        head_at_load.get_timestamp_loc(head.word(), head_ev.observation().seen);
        head.word().get_timestamp_monotonic(old_view, head_ev.observation().seen);

        let ghost hs = head_ev.observation().stamp;
        let ghost write_stamp = event.load_timestamp + 1;
        let ghost new_pos = head_snap.1@.pos + key.window_width();

        Self::renew_epoch_step_proof(
            key, current, head_val, next_epoch, old_view, new_view, event,
            tail_pt, tails, old_epoch_pt, epoch_pt, old_epochs, epochs, head,
            tail_sample.evidence, epoch_ev, head_ev,
            tail_sample.snap.1@.pos, epoch_snap.1@.pos, head_snap.1@.pos,
        );

        ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
        ThreadView::contains_trans(event.store_message_view, new_view, event.intermediate_thread_view);
        ThreadView::contains_trans(event.store_message_view, event.intermediate_thread_view, old_view);
        ThreadView::contains_trans(event.store_message_view, old_view, key.base_view);
        ThreadView::contains_trans(event.store_message_view, old_view, head_ev.observation().seen);
        ThreadView::contains_trans(
            event.store_message_view,
            head_ev.observation().seen,
            head.word().hist().thread_view(hs),
        );
        ThreadView::contains_trans(new_view, old_view, key.base_view);

        let ghost epoch_source = old_epoch_source.insert(write_stamp, Some(hs));
        counter_log_preserve(
            *epoch_log, self.epoch_log,
            old_epoch_pt, old_epochs.positions(), Some(old_epoch_source),
            epoch_pt, epochs.positions(), Some(epoch_source),
            write_stamp, next_epoch, event.store_message_view, new_pos, Some(hs),
        );
        let ghost new_obs = TicketObservation {
            word: key.epoch_loc,
            ticket: next_epoch,
            stamp: write_stamp,
            message: event.store_message_view,
            seen: new_view,
        };
        let ghost new_ev = TicketEvidence::from_observation(new_obs);
        let ghost new_entry = CounterEntry {
            stamp: write_stamp,
            ticket: next_epoch,
            message: event.store_message_view,
            pos: new_pos,
            source: Some(hs),
        };
        let tracked new_snap = counter_log_record(
            epoch_log, &self.epoch_log, epoch_pt, epochs.positions(), Some(epoch_source), new_entry,
        );
        let tracked sample = EpochSample {
            snap: new_snap,
            live: new_live,
            evidence: new_ev,
            at_load: epoch_pt,
        };
        old_epochs.positions_cover(old_epoch_pt);
        assert forall|e: nat| #[trigger] epochs.positions().contains_key(e) implies {
            &&& epoch_pt.hist().thread_view(e).contains(key.base_view)
            &&& epoch_source.contains_key(e)
            &&& match epoch_source[e] {
                None => epochs.positions()[e] == key.window_width(),
                Some(h) => {
                    &&& head.positions().contains_key(h)
                    &&& epochs.positions()[e] == head.positions()[h] + key.window_width()
                    &&& epoch_pt.hist().thread_view(e).contains(head.word().hist().thread_view(h))
                }
            }
        } by {
            if e == write_stamp {
                assert(epoch_source[e] == Some(hs));
                assert(epoch_pt.hist().thread_view(e) == event.store_message_view);
            } else {
                assert(old_epochs.positions().contains_key(e));
                assert(old_epoch_pt.hist().contains_timestamp(e));
                assert(epoch_pt.hist().thread_view(e) == old_epoch_pt.hist().thread_view(e));
            }
        };
        (sample, Ghost(epoch_source))
    }

    pub(in crate::queues) proof fn extract_epoch_pt(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
    ) -> (tracked out: (AtomicPointsTo<i64>, EpochCasRest<T, S>))
        requires BoundedMpPred::inv(self.key(), state),
        ensures
            out.0.loc() == self.key().epoch_loc,
            BoundedMpPred::inv(
                self.key(),
                (
                    out.1.0,
                    (
                        ((out.1.1.0.0, ((out.0, Ghost(out.1.1.0.1.0)), out.1.1.0.1.1)), out.1.1.1),
                        out.1.1.2,
                    ),
                ),
            ),
    {
        self.expose_fields();
        expose_pred(self.key(), state);
        reveal(counter_words_inv);
        let tracked (ledger_state, ((words, logs_meta), life_state)) = state;
        let tracked (tail_pair, ((epoch_pt, old_epochs), head_parts)) = words;
        let tracked epochs = MpEpochHistory::with_epoch(old_epochs, &epoch_pt);
        (epoch_pt, (ledger_state, ((tail_pair, (epochs, head_parts)), logs_meta, life_state)))
    }

    pub(in crate::queues) proof fn prepare_renew_epoch(
        tracked &self,
        tracked rest: EpochCasRest<T, S>,
        old_epoch_pt: AtomicPointsTo<i64>,
        current: i64,
        head_val: i64,
        old_view: ThreadView,
        tracked epoch_snap: &CounterSnap,
        epoch_ev: TicketEvidence,
        epoch_at_load: AtomicPointsTo<i64>,
        tracked head_snap: &CounterSnap,
        head_ev: TicketEvidence,
        head_at_load: AtomicPointsTo<i64>,
    ) -> (tracked out: (
        EpochCasRest<T, S>,
        Ghost<(MpTailHistory, AtomicPointsTo<i64>, MpEpochHistory, HeadRight)>,
    ))
        requires
            BoundedMpPred::inv(
                self.key(),
                (
                    rest.0,
                    (
                        ((rest.1.0.0, ((old_epoch_pt, Ghost(rest.1.0.1.0)), rest.1.0.1.1)), rest.1.1),
                        rest.1.2,
                    ),
                ),
            ),
            EpochSample::valid_parts(*epoch_snap, epoch_ev, epoch_at_load, self, current, old_view),
            HeadObs::valid_parts(*head_snap, head_ev, head_at_load, self, head_val, old_view),
        ensures
            BoundedMpPred::inv(
                self.key(),
                (
                    out.0.0,
                    (
                        ((out.0.1.0.0, ((old_epoch_pt, Ghost(out.0.1.0.1.0)), out.0.1.0.1.1)), out.0.1.1),
                        out.0.1.2,
                    ),
                ),
            ),
            ({
                let (tails, tail_pt, old_epochs, head) = out.1@;
                &&& tails == out.0.1.0.0.1@
                &&& tail_pt == out.0.1.0.0.0
                &&& old_epochs == out.0.1.0.1.0
                &&& head == HeadRight::from_parts(out.0.1.0.1.1)
                &&& tails.valid(tail_pt)
                &&& old_epochs.valid(old_epoch_pt)
                &&& head.valid()
                &&& coherent(tails, tail_pt, old_epochs, old_epoch_pt, self.key().window_width())
                &&& head_covered(tails, tail_pt, head)
                &&& 0 < self.key().window_width() < TICKET_PERIOD
                &&& tail_step_bounded(tails)
                &&& epoch_grounded(old_epochs, head, self.key().window_width())
                &&& epoch_ev.recorded(old_epoch_pt, old_view)
                &&& head_ev.recorded(head.word(), old_view)
                &&& old_epochs.positions().contains_key(epoch_ev.observation().stamp)
                &&& head.positions().contains_key(head_ev.observation().stamp)
                &&& head.positions()[head_ev.observation().stamp] == head_snap.1@.pos
            }),
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked (ledger_state, ((tail_pair, (epochs, head_parts)), (logs, meta), life_state)) = rest;
        let ghost old_epochs = epochs;
        let tracked (tail_pt, Ghost(tails)) = tail_pair;
        let tracked (tail_log, (mut epoch_log, mut head_log)) = logs;
        let ghost epoch_source = meta.0@;
        let ghost head = HeadRight::from_parts(head_parts);
        expose_pred(
            key,
            (
                ledger_state,
                (
                    (((tail_pt, Ghost(tails)), ((old_epoch_pt, Ghost(old_epochs)), head_parts)),
                     ((tail_log, (epoch_log, head_log)), meta)),
                    life_state,
                ),
            ),
        );
        reveal(counter_words_inv);
        counter_log_authenticate(&mut epoch_log, &self.epoch_log, epoch_snap, old_epoch_pt, old_epochs.positions(), Some(epoch_source));
        counter_log_authenticate(&mut head_log, &self.head_log, head_snap, head.word(), head.positions(), None);
        epoch_at_load.get_timestamp_loc(old_epoch_pt, epoch_ev.observation().seen);
        old_epoch_pt.get_timestamp_monotonic(old_view, epoch_ev.observation().seen);
        head_at_load.get_timestamp_loc(head.word(), head_ev.observation().seen);
        head.word().get_timestamp_monotonic(old_view, head_ev.observation().seen);
        assert(epoch_grounded(old_epochs, head, key.window_width())) by {
            assert forall|e: nat| #[trigger] old_epochs.positions().contains_key(e) implies (
                old_epochs.positions()[e] == key.window_width()
                || exists|h: nat| #[trigger] head.positions().contains_key(h)
                    && old_epochs.positions()[e] == head.positions()[h] + key.window_width()
            ) by {
                match epoch_source[e] {
                    None => {}
                    Some(h) => {
                        assert(head.positions().contains_key(h));
                        assert(old_epochs.positions()[e] == head.positions()[h] + key.window_width());
                    }
                }
            };
        };
        let tracked new_rest: EpochCasRest<T, S> = (
            ledger_state,
            (((tail_pt, Ghost(tails)), (epochs, head_parts)), ((tail_log, (epoch_log, head_log)), meta), life_state),
        );
        expose_pred(
            key,
            (
                new_rest.0,
                (
                    ((new_rest.1.0.0, ((old_epoch_pt, Ghost(new_rest.1.0.1.0)), new_rest.1.0.1.1)), new_rest.1.1),
                    new_rest.1.2,
                ),
            ),
        );
        (new_rest, Ghost((tails, tail_pt, old_epochs, head)))
    }

    pub(in crate::queues) proof fn finish_renew_epoch_cas(
        tracked &self,
        tracked rest: EpochCasRest<T, S>,
        old_epoch_pt: AtomicPointsTo<i64>,
        tracked epoch_pt: AtomicPointsTo<i64>,
        current: i64,
        head_val: i64,
        next_epoch: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        cas_ok: bool,
        event: UpdateData,
        tracked tail_sample: &TailSample,
        tracked epoch_snap: &CounterSnap,
        epoch_ev: TicketEvidence,
        epoch_at_load: AtomicPointsTo<i64>,
        tracked head_snap: &CounterSnap,
        head_ev: TicketEvidence,
        head_at_load: AtomicPointsTo<i64>,
        tracked new_live_ep: Option<LiveEpochObs>,
    ) -> (tracked out: (BoundedMpState<T, S>, Option<EpochSample>))
        requires
            BoundedMpPred::inv(
                self.key(),
                (
                    rest.0,
                    (
                        ((rest.1.0.0, ((old_epoch_pt, Ghost(rest.1.0.1.0)), rest.1.0.1.1)), rest.1.1),
                        rest.1.2,
                    ),
                ),
            ),
            tail_sample.valid(self, current, old_view),
            EpochSample::valid_parts(*epoch_snap, epoch_ev, epoch_at_load, self, current, old_view),
            HeadObs::valid_parts(*head_snap, head_ev, head_at_load, self, head_val, old_view),
            tail_sample.snap.1@.pos <= epoch_snap.1@.pos,
            self.key().window_width() <= i64::MAX,
            (unsigned_ticket_distance(current, head_val) as int) < self.key().window_width(),
            next_epoch == wrapping_add(head_val, self.key().window_width() as i64),
            cas_ok == new_live_ep.is_some(),
            cas_ok ==> {
                &&& update_success(
                    old_epoch_pt, epoch_pt, old_view, new_view, current, next_epoch, Ordering::AcqRel, event,
                )
                &&& rest.1.0.1.0.before_recurrence(epoch_ev.observation().stamp)
                &&& rest.1.0.1.0.positions().contains_key(event.load_timestamp)
                &&& rest.1.0.1.0.positions()[event.load_timestamp] - head_snap.1@.pos < TICKET_PERIOD
                &&& new_live_ep.unwrap().observation() == (TicketObservation {
                    word: self.key().epoch_loc,
                    ticket: next_epoch,
                    stamp: event.load_timestamp + 1,
                    message: event.store_message_view,
                    seen: new_view,
                })
            },
            !cas_ok ==> (epoch_pt == old_epoch_pt && new_view.contains(old_view)),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            cas_ok == out.1.is_some(),
            out.1 matches Some(new_ep) ==> {
                &&& new_ep.valid(self, next_epoch, new_view)
                &&& tail_sample.snap.1@.pos < new_ep.snap.1@.pos
                &&& next_epoch != current
            },
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked (ledger_state, ((tail_pair, (mut epochs, head_parts)), (logs, meta), life_state)) = rest;
        let ghost old_epochs = epochs;
        let tracked (tail_pt, Ghost(tails)) = tail_pair;
        let tracked (mut tail_log, (mut epoch_log, mut head_log)) = logs;
        let tracked (Ghost(mut epoch_source), tail_meta) = meta;
        expose_pred(
            key,
            (
                ledger_state,
                (
                    (((tail_pt, Ghost(tails)), ((old_epoch_pt, Ghost(old_epochs)), head_parts)),
                     ((tail_log, (epoch_log, head_log)), (Ghost(epoch_source), tail_meta))),
                    life_state,
                ),
            ),
        );
        let ghost mut next_epochs = old_epochs;
        let tracked mut out_sample: Option<EpochSample> = None;
        if cas_ok {
            let tracked live = new_live_ep.tracked_unwrap();
            let tracked (sample, Ghost(new_source)) = self.finish_renew_epoch_proof(
                key, current, head_val, next_epoch, old_view, new_view, event,
                tail_pt, tails, old_epoch_pt, epoch_pt, old_epochs, &mut epochs, head_parts,
                &mut tail_log, &mut epoch_log, &mut head_log, epoch_source, tail_meta,
                Life::from_parts(life_state.0), life_state.1.1@,
                tail_sample, epoch_snap, epoch_ev, epoch_at_load, head_snap, head_ev, head_at_load,
                live,
            );
            epoch_source = new_source;
            out_sample = Some(sample);
            next_epochs = epochs;
        }
        let tracked new_state = (
            ledger_state,
            (
                (((tail_pt, Ghost(tails)), ((epoch_pt, Ghost(next_epochs)), head_parts)),
                 ((tail_log, (epoch_log, head_log)), (Ghost(epoch_source), tail_meta))),
                life_state,
            ),
        );
        expose_pred(key, new_state);
        (new_state, out_sample)
    }

    pub(in crate::queues) proof fn extract_tail_pt(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
    ) -> (tracked out: (AtomicPointsTo<i64>, TailCasRest<T, S>))
        requires BoundedMpPred::inv(self.key(), state),
        ensures
            out.0.loc() == self.key().tail_loc,
            BoundedMpPred::inv(
                self.key(),
                (
                    out.1.0,
                    (
                        (((out.0, Ghost(out.1.1.0.0)), out.1.1.0.1), out.1.1.1),
                        out.1.1.2,
                    ),
                ),
            ),
    {
        self.expose_fields();
        expose_pred(self.key(), state);
        reveal(counter_words_inv);
        let tracked (ledger_state, ((words, logs_meta), life_state)) = state;
        let tracked ((tail_pt, old_tails), ep_head) = words;
        let tracked tails = MpTailHistory::with_tail(old_tails, &tail_pt);
        (tail_pt, (ledger_state, ((tails, ep_head), logs_meta, life_state)))
    }

    pub(in crate::queues) proof fn prepare_claim(
        tracked &self,
        tracked rest: TailCasRest<T, S>,
        old_tail_pt: AtomicPointsTo<i64>,
        tail_val: i64,
        old_view: ThreadView,
        tracked tail_snap: &CounterSnap,
        tail_ev: TicketEvidence,
        tail_at_load: AtomicPointsTo<i64>,
    ) -> (tracked out: (TailCasRest<T, S>, Ghost<MpTailHistory>))
        requires
            BoundedMpPred::inv(
                self.key(),
                (
                    rest.0,
                    (
                        (((old_tail_pt, Ghost(rest.1.0.0)), rest.1.0.1), rest.1.1),
                        rest.1.2,
                    ),
                ),
            ),
            TailSample::valid_parts(*tail_snap, tail_ev, tail_at_load, self, tail_val, old_view),
        ensures
            BoundedMpPred::inv(
                self.key(),
                (
                    out.0.0,
                    (
                        (((old_tail_pt, Ghost(out.0.1.0.0)), out.0.1.0.1), out.0.1.1),
                        out.0.1.2,
                    ),
                ),
            ),
            out.1@ == out.0.1.0.0,
            out.1@.valid(old_tail_pt),
            tail_step_bounded(out.1@),
            tail_ev.recorded(old_tail_pt, old_view),
            out.1@.positions().contains_key(tail_ev.observation().stamp),
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked (ledger_state, ((tails, ep_head), (logs, meta), life_state)) = rest;
        let ghost old_tails = tails;
        let tracked (mut tail_log, rest_logs) = logs;
        expose_pred(
            key,
            (
                ledger_state,
                (
                    (((old_tail_pt, Ghost(old_tails)), ep_head), ((tail_log, rest_logs), meta)),
                    life_state,
                ),
            ),
        );
        reveal(counter_words_inv);
        counter_log_authenticate(&mut tail_log, &self.tail_log, tail_snap, old_tail_pt, old_tails.positions(), None);
        tail_at_load.get_timestamp_loc(old_tail_pt, tail_ev.observation().seen);
        old_tail_pt.get_timestamp_monotonic(old_view, tail_ev.observation().seen);
        let tracked new_rest: TailCasRest<T, S> = (
            ledger_state,
            ((tails, ep_head), ((tail_log, rest_logs), meta), life_state),
        );
        expose_pred(
            key,
            (
                new_rest.0,
                (
                    (((old_tail_pt, Ghost(new_rest.1.0.0)), new_rest.1.0.1), new_rest.1.1),
                    new_rest.1.2,
                ),
            ),
        );
        (new_rest, Ghost(old_tails))
    }

    #[verifier::spinoff_prover]
    proof fn finish_claim_cas_claim_view(
    key: BoundedMpKey<T, S>,
    words: super::state::CounterWords,
    meta: super::state::CounterMeta,
    life: MpLife<T, S>,
    rp: crate::queues::consumer_reader::ReaderProgress,
    es: nat,
    epoch_pos: int,
    epoch_sample: EpochSample,
    old_view: ThreadView,
    new_view: ThreadView,
)
    requires
        key.key_valid(),
        counter_words_inv(key, words, meta, life, rp),
        life.valid(),
        life.key == key.life_key,
        0 <= rp.published <= life.consumed,
        ({
            let ((_, _), ((epoch_pt, Ghost(epochs)), _)) = words;
            &&& epochs.positions().contains_key(es)
            &&& epochs.positions()[es] == epoch_pos
            &&& epoch_pt.hist().contains_timestamp(es)
            &&& epoch_pt.hist().thread_view(es) == epoch_sample.evidence.observation().message
            &&& old_view.contains(epoch_sample.evidence.observation().seen)
            &&& epoch_sample.evidence.observation().seen.contains(epoch_sample.evidence.observation().message)
            &&& new_view.contains(old_view)
            &&& new_view.contains(key.base_view)
            &&& 2 * life.end + 2 <= epoch_pos
        }),
    ensures
        life.end - life.consumed < key.capacity as int,
        key.life_key.index(life.end) < key.slots.len(),
        new_view.contains(life.next_seen()),
{
    reveal(counter_words_inv);
    let ((_, _), ((epoch_pt, Ghost(epochs)), head_parts)) = words;
    let head = HeadRight::from_parts(head_parts);
    let (Ghost(epoch_source), _) = meta;
    let ghost p = life.end;
    key.life_key.index_is_mod(p);
    assert(epoch_source.contains_key(es));
    match epoch_source[es] {
        None => {
            assert(epoch_pos == key.window_width());
            assert(2 * (p + 1) <= 2 * key.capacity as int);
            assert(p - life.consumed < key.capacity as int);
            assert(p < key.slots.len());
            life.first_round_seen();
            ThreadView::contains_trans(new_view, key.base_view, key.life_key.initial);
        }
        Some(h) => {
            assert(head.positions().contains_key(h));
            assert(epoch_pos == head.positions()[h] + key.window_width());
            assert(head.word().hist().contains_timestamp(h));
            assert(h <= head.tip());
            if h < head.tip() {
                assert(head.positions()[h] <= head.positions()[head.tip()]);
            }
            assert(head.positions()[h] <= 2 * rp.published);
            assert(2 * (p + 1) <= 2 * life.consumed + 2 * key.capacity as int);
            assert(p - life.consumed < key.capacity as int);
            if p < key.slots.len() {
                life.first_round_seen();
                ThreadView::contains_trans(new_view, key.base_view, key.life_key.initial);
            } else {
                life.next_slot_is_vacant();
                let ghost slot_i = key.life_key.index(p);
                key.life_key.index_is_mod(p);
                assert(slot_i < key.slots.len());
                life.slot_words(slot_i);
                let ghost q = p - key.slots.len();
                assert(life.vacated[slot_i].ticket == q);
                assert(0 <= q);
                assert(2 * q < head.positions()[h]);
                let ghost ret = SlotRetirement {
                    loc: key.life_key.cells[slot_i as int],
                    ticket: q,
                    clear: life.empties[slot_i],
                    seen: life.vacated[slot_i].seen,
                };
                assert(head.word().hist().thread_view(h).contains(ret.seen));
                ThreadView::contains_trans(old_view, epoch_sample.evidence.observation().seen, epoch_sample.evidence.observation().message);
                ThreadView::contains_trans(old_view, epoch_pt.hist().thread_view(es), head.word().hist().thread_view(h));
                ThreadView::contains_trans(old_view, head.word().hist().thread_view(h), ret.seen);
                ThreadView::contains_trans(new_view, old_view, ret.seen);
            }
        }
    }
}

    #[verifier::spinoff_prover]
    proof fn finish_claim_cas_counter_words_inv(
    key: BoundedMpKey<T, S>,
    old_tail_pt: AtomicPointsTo<i64>,
    old_tails: MpTailHistory,
    tail_pt: AtomicPointsTo<i64>,
    tails: MpTailHistory,
    epoch_pt: AtomicPointsTo<i64>,
    epochs: MpEpochHistory,
    head_parts: crate::queues::sp_access::verus::HeadParts,
    epoch_source: Map<nat, Option<nat>>,
    old_grant_tail: Map<int, nat>,
    grant_tail: Map<int, nat>,
    tail_cover: nat,
    old_life: MpLife<T, S>,
    life: MpLife<T, S>,
    rp: crate::queues::consumer_reader::ReaderProgress,
    p: int,
    tail_pos: int,
    write_stamp: nat,
    tail_val: i64,
    next_tail: i64,
    old_view: ThreadView,
    new_view: ThreadView,
    event: UpdateData,
)
    requires
        counter_words_inv(
            key,
            ((old_tail_pt, Ghost(old_tails)), ((epoch_pt, Ghost(epochs)), head_parts)),
            (Ghost(epoch_source), (Ghost(old_grant_tail), Ghost(tail_cover))),
            old_life,
            rp,
        ),
        p == old_life.end,
        tail_pos == 2 * p,
        write_stamp == old_tails.tip() + 1,
        event.load_timestamp == old_tails.tip(),
        update_success(old_tail_pt, tail_pt, old_view, new_view, tail_val, next_tail, Ordering::AcqRel, event),
        tails.valid(tail_pt),
        tails.tip() == write_stamp,
        tails.positions() == old_tails.positions().insert(write_stamp, tail_pos + 2),
        coherent(tails, tail_pt, epochs, epoch_pt, key.window_width()),
        head_covered(tails, tail_pt, HeadRight::from_parts(head_parts)),
        next_tail & RESIZING == 0,
        event.store_message_view.contains(key.base_view),
        new_view.contains(event.store_message_view),
        life.end == p + 1,
        life.consumed == old_life.consumed,
        life.floor == old_life.floor,
        life.vacated == old_life.vacated,
        life.empties == old_life.empties,
        life.marks.contains_key(p),
        life.marks[p]@.granted == new_view,
        forall|q: int| 0 <= q < p ==> (
            #[trigger] old_life.marks.contains_key(q)
            && life.marks.contains_key(q)
            && life.marks[q] == old_life.marks[q]
        ),
        grant_tail == old_grant_tail.insert(p, write_stamp),
    ensures
        counter_words_inv(
            key,
            ((tail_pt, Ghost(tails)), ((epoch_pt, Ghost(epochs)), head_parts)),
            (Ghost(epoch_source), (Ghost(grant_tail), Ghost(tail_cover))),
            life,
            rp,
        ),
{
    let ghost old_meta = (Ghost(epoch_source), (Ghost(old_grant_tail), Ghost(tail_cover)));
    assert(counter_words_inv(
        key,
        ((old_tail_pt, Ghost(old_tails)), ((epoch_pt, Ghost(epochs)), head_parts)),
        old_meta,
        old_life,
        rp,
    ));
    reveal(counter_words_inv);
    let head = HeadRight::from_parts(head_parts);
    old_tails.positions_cover(old_tail_pt);
    assert(old_tail_pt.hist().contains_timestamp(tail_cover));
    assert(tail_cover != write_stamp);
    assert(tail_pt.hist().contains_timestamp(tail_cover));
    assert(tails.positions().contains_key(tail_cover));
    assert(tails.positions()[tail_cover] == old_tails.positions()[tail_cover]);
    assert(tail_pt.hist().value(tail_cover) == old_tail_pt.hist().value(tail_cover));
    assert(tail_pt.hist().thread_view(tail_cover) == old_tail_pt.hist().thread_view(tail_cover));
    assert(tails.positions()[tails.tip()] == 2 * life.end);
    assert forall|s: nat| #[trigger] tails.positions().contains_key(s) implies {
        &&& tail_pt.hist().value(s) & RESIZING == 0
        &&& tail_pt.hist().thread_view(s).contains(key.base_view)
        &&& 0 <= tails.positions()[s]
        &&& tails.positions()[s] % 2 == 0
    } by {
        if s == write_stamp {
            assert(tail_pt.hist().value(s) == next_tail);
            assert(tail_pt.hist().thread_view(s) == event.store_message_view);
        } else {
            assert(old_tails.positions().contains_key(s));
            assert(old_tail_pt.hist().contains_timestamp(s));
            assert(tail_pt.hist().value(s) == old_tail_pt.hist().value(s));
            assert(tail_pt.hist().thread_view(s) == old_tail_pt.hist().thread_view(s));
        }
    };
    assert forall|q: int|
        #![trigger grant_tail.contains_key(q)]
        #![trigger grant_tail[q]]
        0 <= q < life.end implies {
        &&& grant_tail.contains_key(q)
        &&& tails.positions().contains_key(grant_tail[q])
        &&& tails.positions()[grant_tail[q]] == 2 * (q + 1)
        &&& tail_pt.hist().value(grant_tail[q]) & RESIZING == 0
        &&& life.marks[q]@.granted.contains(tail_pt.hist().thread_view(grant_tail[q]))
    } by {
        if q == p {
            assert(grant_tail[p] == write_stamp);
            assert(tail_pt.hist().value(write_stamp) == next_tail);
            assert(tail_pt.hist().thread_view(write_stamp) == event.store_message_view);
            assert(life.marks[p]@.granted == new_view);
            assert(new_view.contains(event.store_message_view));
        } else {
            assert(0 <= q < old_life.end);
            assert(old_meta.1.0@.contains_key(q));
            let w = old_meta.1.0@[q];
            assert(old_grant_tail.contains_key(q));
            assert(grant_tail[q] == w);
            assert(old_tails.positions().contains_key(w));
            assert(old_tail_pt.hist().contains_timestamp(w));
            assert(w != write_stamp);
            assert(tail_pt.hist().value(w) == old_tail_pt.hist().value(w));
            assert(tail_pt.hist().thread_view(w) == old_tail_pt.hist().thread_view(w));
            assert(old_life.marks.contains_key(q));
            assert(life.marks[q] == old_life.marks[q]);
        }
    };
    assert forall|i: usize| i < key.slots.len() && life.vacated.contains_key(i) && life.vacated[i].ticket >= 0 implies
        crate::queues::verus::bounded_reuse_view::head_carries(head, SlotRetirement {
            loc: key.life_key.cells[i as int],
            ticket: (#[trigger] life.vacated[i]).ticket,
            clear: life.empties[i],
            seen: life.vacated[i].seen,
        })
    by {
        assert(life.vacated[i] == old_life.vacated[i]);
        assert(life.empties[i] == old_life.empties[i]);
    };
    assert(tail_step_bounded(tails)) by {
        let base = choose|base: nat| #[trigger] old_tails.positions().contains_key(base)
            && old_tails.positions()[base] == 0
            && forall|s: nat| #[trigger] old_tails.positions().contains_key(s) ==> base <= s;
        assert(tails.positions().contains_key(base));
        assert(base != write_stamp);
        assert(tails.positions()[base] == 0);
        assert forall|s: nat| #[trigger] tails.positions().contains_key(s) implies base <= s by {
            if s == write_stamp {
                assert(old_tails.positions().contains_key(old_tails.tip()));
                assert(base <= old_tails.tip());
            } else {
                assert(old_tails.positions().contains_key(s));
            }
        };
        assert forall|s: nat| #[trigger] tails.positions().contains_key(s)
            && tails.positions().contains_key(s + 1)
            implies 1 <= tails.positions()[s + 1] - tails.positions()[s] <= 2 by {
            if s + 1 == write_stamp {
                assert(s == old_tails.tip());
                assert(tails.positions()[s] == tail_pos);
                assert(tails.positions()[write_stamp] == tail_pos + 2);
            } else {
                tails.positions_cover(tail_pt);
                assert(tail_pt.hist().contains_timestamp(s + 1));
                assert(s + 1 <= tails.tip());
                assert(s != write_stamp);
                assert(old_tails.positions().contains_key(s));
                assert(old_tails.positions().contains_key(s + 1));
            }
        };
    };
}

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn finish_claim_cas(
        tracked &self,
        tracked rest: TailCasRest<T, S>,
        old_tail_pt: AtomicPointsTo<i64>,
        tracked tail_pt: AtomicPointsTo<i64>,
        tail_val: i64,
        next_tail: i64,
        epoch_val: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        cas_ok: bool,
        event: UpdateData,
        tracked tail_snap: &CounterSnap,
        tail_ev: TicketEvidence,
        tail_at_load: AtomicPointsTo<i64>,
        tracked epoch_sample: &EpochSample,
        tracked writer: &mut QueueWrite,
        tracked owned: OwnsOccurrence<T>,
    ) -> (tracked out: (
        BoundedMpState<T, S>,
        Option<ClaimReceipt<T, S>>,
        Option<OwnsOccurrence<T>>,
    ))
        requires
            BoundedMpPred::inv(
                self.key(),
                (
                    rest.0,
                    (
                        (((old_tail_pt, Ghost(rest.1.0.0)), rest.1.0.1), rest.1.1),
                        rest.1.2,
                    ),
                ),
            ),
            old(writer).id() == self.credential_id(), old(writer).ready(),
            TailSample::valid_parts(*tail_snap, tail_ev, tail_at_load, self, tail_val, old_view),
            epoch_sample.valid(self, epoch_val, old_view),
            tail_snap.1@.pos <= epoch_sample.snap.1@.pos,
            tail_val != epoch_val,
            next_tail == wrapping_add(tail_val, INCREMENT),
            cas_ok ==> {
                &&& update_success(
                    old_tail_pt, tail_pt, old_view, new_view, tail_val, next_tail, Ordering::AcqRel, event,
                )
                &&& rest.1.0.0.before_recurrence(tail_ev.observation().stamp)
            },
            !cas_ok ==> (tail_pt == old_tail_pt && new_view.contains(old_view)),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1 matches Some(claim) ==> old(writer).reserved(final(writer), claim.position),
            !cas_ok ==> *final(writer) == *old(writer),
            cas_ok == out.1.is_some(),
            (!cas_ok) == out.2.is_some(),
            out.1 matches Some(claim) ==> {
                &&& claim.valid(self, owned.occurrence().value, new_view)
                &&& claim.occ == owned.occurrence()
                &&& owned.precedes(self.ledger_id(), claim.position)
                &&& claim.tail_word == tail_val
            },
            out.2 matches Some(returned) ==> returned == owned,
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked (
            (((mut ledger_window, mut right_specs), (((mut activated, mut current), (Ghost(mut history), recorded)), (mut win_log, Ghost(mut items))))),
            ((mut tails, ((epoch_pt, Ghost(epochs)), head_parts)),
             ((mut tail_log, (mut epoch_log, head_log)), (Ghost(epoch_source), (Ghost(mut grant_tail), Ghost(tail_cover)))),
             (life_parts, (life_reader, consumer_auth))),
        ) = rest;
        let ghost old_tails = tails;
        let ghost old_words = ((old_tail_pt, Ghost(old_tails)), ((epoch_pt, Ghost(epochs)), head_parts));
        let ghost old_meta = (Ghost(epoch_source), (Ghost(grant_tail), Ghost(tail_cover)));
        expose_pred(
            key,
            (
                ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
                (
                    (old_words, ((tail_log, (epoch_log, head_log)), old_meta)),
                    (life_parts, (life_reader, consumer_auth)),
                ),
            ),
        );
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked mut next_life_parts = life_parts;
        let ghost mut next_tails = old_tails;
        let tracked mut claim_out: Option<ClaimReceipt<T, S>> = None;
        let tracked mut owned_opt: Option<OwnsOccurrence<T>> = Some(owned);
        if cas_ok {
            let ghost head = HeadRight::from_parts(head_parts);
            let ghost rp = consumer_auth@;
            let tracked mut life = Life::unpack(next_life_parts, self.life_instance.clone());
            let ghost old_life = life;

            assert({
                &&& old_tail_pt.loc() == key.tail_loc
                &&& epoch_pt.loc() == key.epoch_loc
                &&& head.word().loc() == key.head_loc
                &&& old_tails.valid(old_tail_pt)
                &&& epochs.valid(epoch_pt)
                &&& head.valid()
                &&& coherent(old_tails, old_tail_pt, epochs, epoch_pt, key.window_width())
                &&& head_covered(old_tails, old_tail_pt, head)
                &&& old_tails.positions()[old_tails.tip()] == 2 * life.end
                &&& old_tail_pt.hist().value(old_tails.tip()) & RESIZING == 0
                &&& old_tails.positions()[old_tails.tip()] % 2 == 0
            }) by {
                reveal(counter_words_inv);
                assert(life == Life::from_parts(life_parts));
                old_tails.positions_cover(old_tail_pt);
            };

            counter_log_authenticate(&mut tail_log, &self.tail_log, tail_snap, old_tail_pt, old_tails.positions(), None);
            counter_log_authenticate(&mut epoch_log, &self.epoch_log, &epoch_sample.snap, epoch_pt, epochs.positions(), Some(epoch_source));

            tail_at_load.get_timestamp_loc(old_tail_pt, tail_ev.observation().seen);
            old_tail_pt.get_timestamp_monotonic(old_view, tail_ev.observation().seen);
            epoch_sample.at_load.get_timestamp_loc(epoch_pt, epoch_sample.evidence.observation().seen);
            epoch_pt.get_timestamp_monotonic(old_view, epoch_sample.evidence.observation().seen);

            let ghost ts = tail_ev.observation().stamp;
            let ghost es = epoch_sample.evidence.observation().stamp;
            let ghost tail_pos = tail_snap.1@.pos;
            let ghost epoch_pos = epoch_sample.snap.1@.pos;

            tails.observed_before_recurrence(old_tail_pt, tail_ev, old_view);
            assert(old_tail_pt.hist().get_value(event.load_timestamp) == Some(tail_val));
            assert(ts <= event.load_timestamp);
            assert(event.load_timestamp == ts);
            tails.update_is_current(old_tail_pt, tail_pt, next_tail, event);
            assert(ts == old_tails.tip());
            assert(tail_pos == 2 * life.end);

            coherent_epoch_bounds(old_tails, old_tail_pt, epochs, epoch_pt, key.window_width(), es);
            assert(tail_pos <= epoch_pos <= tail_pos + key.window_width());
            distinct_tickets_differ_in_position(tail_val, epoch_val, tail_pos, epoch_pos, key.window_width());
            assert(tail_pos + 2 <= epoch_pos);

            assert(INCREMENT == 2i64) by (compute);
            exact_wrapping_credit(tail_val, tail_val, INCREMENT, tail_pos, tail_pos);
            assert(represents(next_tail, tail_pos + 2) && next_tail & RESIZING == 0) by {
                assert(RESIZING == 1i64) by (compute);
                assert(tail_val & 1i64 == 0);
                assert(next_tail == wrapping_add(tail_val, 2i64));
                assert(next_tail & 1i64 == 0) by (bit_vector)
                    requires tail_val & 1i64 == 0, next_tail == wrapping_add(tail_val, 2i64);
            };
            assert((tail_pos + 2) % 2 == 0);

            let ghost write_stamp = event.load_timestamp + 1;
            tails.append(old_tail_pt, tail_pt, next_tail, event, tail_pos + 2);
            claim_keeps(
                old_tails, old_tail_pt, epochs, epoch_pt, key.window_width(),
                tails, tail_pt, old_view, new_view, tail_val, next_tail, event,
                epoch_sample.evidence, tail_pos + 2,
            );
            head_covered_after_tail_write(
                old_tails, old_tail_pt, tails, tail_pt, head, next_tail,
                write_stamp, event.store_message_view, tail_pos + 2,
            );

            ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
            ThreadView::contains_trans(event.store_message_view, new_view, event.intermediate_thread_view);
            ThreadView::contains_trans(event.store_message_view, event.intermediate_thread_view, old_view);
            ThreadView::contains_trans(event.store_message_view, old_view, key.base_view);
            ThreadView::contains_trans(new_view, old_view, key.base_view);

            let ghost p = life.end;
            Self::finish_claim_cas_claim_view(
                key, old_words, old_meta, life, rp, es, epoch_pos, *epoch_sample, old_view, new_view,
            );

            let ghost before_win = full_window(key, life, items);
            let tracked occ_owned = owned_opt.tracked_take();
            let ghost occ = occ_owned.occurrence();
            occ_owned.before_reservation(&self.ledger, &ledger_window);
            let tracked mut perm = occ_owned.into_permission();
            prove_permission_absent(&self.ledger, &ledger_window, &right_specs, &mut perm);

            window_reserve_facts(before_win, occ);
            let ghost reserved_win = Window {
                slots: before_win.slots.push(Slot { item: occ, published: false }),
                ..before_win
            };
            let ghost perm_spec = perm;
            let tracked res_ev = self.ledger.reserve(
                reserved_win.identities_only(), perm_spec, &mut ledger_window, &mut right_specs, perm,
            );
            let tracked res_cert = QueueEvent::from_token(res_ev);
            history.append(before_win, reserved_win, occ);
            history = history.reserve(occ);
            activated = Some(writer.share_permission());
            writer.observe(&current);
            writer.reserve(&mut current, p);

            let tracked (slot_right, vac_cell) = life.claim(new_view);
            items = items.insert(p, occ);
            if let Some(frontier) = current.value() {
                assert(frontier.pending);
                assert forall|i: int| life.consumed <= i < life.end - (frontier.pending as int) implies {
                    &&& !(#[trigger] life.state(i) is Claimed)
                    &&& seen_at(life.points[key.life_key.index(i)], frontier.seen, life.stamp(i))
                } by {
                    assert(old_life.marks.contains_key(i));
                    assert(!(old_life.state(i) is Claimed));
                    assert(life.marks[i] == old_life.marks[i]);
                }
            }
            assert(full_window(key, life, items).slots =~= reserved_win.slots) by {
                let fw = full_window(key, life, items);
                assert(fw.slots.len() == reserved_win.slots.len());
                assert forall|i: int| 0 <= i < fw.slots.len() implies fw.slots[i] == reserved_win.slots[i] by {
                    if i < before_win.slots.len() {
                        assert(life.marks[life.consumed + i] == old_life.marks[life.consumed + i]);
                        assert(items[life.consumed + i] == before_win.slots[i].item);
                    } else {
                        assert(life.consumed + i == p);
                        assert(life.state(p) is Claimed);
                    }
                };
            };
            assert(full_window(key, life, items) == reserved_win);

            window_log_advance(win_log, self.win_log, before_win, reserved_win);
            let tracked win_snap = window_log_snapshot(&mut win_log, &self.win_log, reserved_win);

            let ghost old_grant_tail = grant_tail;
            grant_tail = old_grant_tail.insert(p, write_stamp);
            Self::finish_claim_cas_counter_words_inv(
                key, old_tail_pt, old_tails, tail_pt, tails, epoch_pt, epochs, head_parts,
                epoch_source, old_grant_tail, grant_tail, tail_cover, old_life, life, rp,
                p, tail_pos, write_stamp, tail_val, next_tail, old_view, new_view, event,
            );
            counter_log_preserve(
                tail_log, self.tail_log,
                old_tail_pt, old_tails.positions(), None,
                tail_pt, tails.positions(), None,
                write_stamp, next_tail, event.store_message_view, tail_pos + 2, None,
            );

            claim_out = Some(ClaimReceipt {
                position: p,
                tail_word: tail_val,
                slot_right,
                vac_cell,
                occ,
                before_win,
                reserved_win,
                win_snap,
                reserve_event: res_cert,
            });
            next_life_parts = life.pack();
            next_tails = tails;
        }
        let tracked new_state = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (
                (((tail_pt, Ghost(next_tails)), ((epoch_pt, Ghost(epochs)), head_parts)),
                 ((tail_log, (epoch_log, head_log)), (Ghost(epoch_source), (Ghost(grant_tail), Ghost(tail_cover))))),
                (next_life_parts, (life_reader, consumer_auth)),
            ),
        );
        let ghost final_life = Life::from_parts(new_state.1.1.0);
        assert(life_inv(key, new_state.1.1));
        assert(ledger_inv(key, new_state.0, final_life));
        assert(counter_words_inv(key, new_state.1.0.0, new_state.1.0.1.1, final_life, new_state.1.1.1.1@));
        assert(super::state::counter_logs_inv(key, new_state.1.0.0, new_state.1.0.1.0, new_state.1.0.1.1));
        expose_pred(key, new_state);
        (new_state, claim_out, owned_opt)
    }

    pub(in crate::queues) proof fn open_publish_word(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        position: int,
    ) -> (tracked out: (
        AtomicPointsTo<S::MarkerWord>,
        MpLife<T, S>,
        Ghost<(MpLife<T, S>, super::state::MpLifeParts<T, S>)>,
        (
            super::state::LedgerState<T>,
            (
                (super::state::CounterWords, (super::state::CounterLogs, super::state::CounterMeta)),
                (super::state::MpLifeReader<T, S>, vstd::resource::ghost_var::GhostVarAuth<crate::queues::consumer_reader::ReaderProgress>),
            ),
        ),
    ))
        requires
            BoundedMpPred::inv(self.key(), state),
            0 <= position,
        ensures
            BoundedMpPred::inv(self.key(), (out.3.0, (out.3.1.0, (out.2@.1, out.3.1.1)))),
            out.3.0 == state.0,
            out.3.1.0 == state.1.0,
            out.3.1.1 == state.1.1.1,
            out.2@.1 == state.1.1.0,
            out.2@.0 == Life::from_parts(out.2@.1),
            out.2@.0.valid(),
            out.2@.0.loaned_word.is_none(),
            out.2@.0.key == self.key().life_key,
            out.2@.0.instance == self.key().life_instance,
            out.1.without_word(out.2@.0, self.key().life_key.index(position)),
            out.0 == out.2@.0.points[self.key().life_key.index(position)],
            out.0.loc() == self.key().slots[self.key().life_key.index(position) as int].link_location(),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(life_inv);
        let tracked (ledger_state, (counters, (life_parts, readers))) = state;
        let ghost raw_parts = life_parts;
        let tracked mut life = Life::unpack(life_parts, self.life_instance.clone());
        let ghost before = life;
        let ghost idx = key.life_key.index(position);
        key.life_key.index_is_mod(position);
        let tracked point = life.extract_word(idx);
        (point, life, Ghost((before, raw_parts)), (ledger_state, (counters, readers)))
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn finish_publish_proof(
        tracked &self,
        tracked rest: (
            super::state::LedgerState<T>,
            (
                (super::state::CounterWords, (super::state::CounterLogs, super::state::CounterMeta)),
                (super::state::MpLifeReader<T, S>, vstd::resource::ghost_var::GhostVarAuth<crate::queues::consumer_reader::ReaderProgress>),
            ),
        ),
        tracked life: MpLife<T, S>,
        before: MpLife<T, S>,
        before_parts: super::state::MpLifeParts<T, S>,
        tracked claim: ClaimProof<T>,
        tracked parts: S::PublishedParts,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        store: StoreData,
        start: ThreadView,
        after: ThreadView,
        tracked writer: &mut QueueWrite,
        tracked view: ViewSeen,
    ) -> (tracked out: (BoundedMpState<T, S>, Reservation<T>))
        requires
            before == Life::from_parts(before_parts),
            before.valid(),
            before.key == self.key().life_key,
            before.instance == self.key().life_instance,
            BoundedMpPred::inv(self.key(), (rest.0, (rest.1.0, (before_parts, rest.1.1)))),
            life.without_word(before, self.key().life_key.index(claim.position)),
            claim.valid(self, S::packed_item(parts), start),
            old(writer).id() == self.credential_id(), old(writer).claimed(claim.position),
            old(writer).visible(start), view@ == after,
            S::is_payload_word(word),
            store.order == Ordering::Release,
            store_release(
                before.points[self.key().life_key.index(claim.position)],
                point, start, after, word, store.timestamp, store.message_view,
            ),
            S::packed_records(
                self.key().slots, self.key().life_key.index(claim.position), parts, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view },
            ),
            store.message_view.contains(S::parts_thread_view(parts)),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            out.1.transfers(self.ledger_id(), self.queue_id(), self.capacity(), claim.occ),
            out.1.before.tail() == claim.position,
            old(writer).published(final(writer), after),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, (rest.0, (rest.1.0, (before_parts, rest.1.1))));
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((mut ledger_window, right_specs), (((activated, mut current), (Ghost(history), mut recorded)), (mut win_log, Ghost(items)))),
            (counters, readers)) = rest;
        let tracked ClaimProof {
            position, tail_word: _, slot_right, occ,
            before_win, reserved_win, win_snap, reserve_event,
        } = claim;
        let tracked mut life = life;

        let ghost publishing_win = full_window(key, before, items);
        window_log_relates(&mut win_log, &self.win_log, &win_snap, publishing_win);
        assert(reserved_win.advances(publishing_win));

        use_type_invariant(&slot_right);
        assert(reserved_win.tail() == (position + 1) as nat);
        assert(publishing_win.tail() == before.end as nat);
        assert(0 <= position < before.end);
        life.right_state(&slot_right.ticket, &slot_right.mark);
        assert(before.state(position) is Claimed);
        life.publish(before, slot_right, parts, point, word, store, start, after);
        assert(before.consumed <= position < before.end);
        let ghost offset = position - before.consumed;
        assert(0 <= offset < publishing_win.slots.len());
        assert(before_win.tail() == position as nat);
        assert(offset == (before_win.tail() - publishing_win.head) as int);
        assert(publishing_win.slots[offset] == (Slot { item: items[position], published: false }));
        // From reserved_win.advances(publishing_win), items[position] == occ!
        let ghost res_i = (before_win.tail() - reserved_win.head) as int;
        assert(0 <= res_i < reserved_win.slots.len());
        assert(reserved_win.slots[res_i] == (Slot { item: occ, published: false }));
        assert(publishing_win.head <= reserved_win.head + res_i);
        assert(reserved_win.head + res_i - publishing_win.head == offset);
        assert(publishing_win.slots[offset].item == occ);
        assert(items[position] == occ);

        window_publish_facts(publishing_win, offset);
        let ghost published_win = Window {
            slots: publishing_win.slots.update(offset, Slot { item: occ, published: true }),
            ..publishing_win
        };
        let tracked (auth, returned) = GhostVarAuth::new(occ);
        let tracked (archive, archived) = GhostVarAuth::new(occ);
        let tracked (Tracked(pub_ev), Tracked(ticket)) = self.ledger.publish(
            published_win.identities_only(), offset, (auth.id(), archive.id()), &mut ledger_window,
        );
        recorded.tracked_insert(position as nat, (ticket.clone(), (archive, Some(auth))));
        let tracked pub_cert = QueueEvent::from_token(pub_ev);

        assert(full_window(key, life, items).slots =~= published_win.slots) by {
            let fw = full_window(key, life, items);
            assert(fw.slots.len() == published_win.slots.len());
            assert forall|i: int| 0 <= i < fw.slots.len() implies fw.slots[i] == published_win.slots[i] by {
                let p_i = before.consumed + i;
                if p_i == position {
                    assert(life.state(p_i) is Published);
                    assert(fw.slots[i] == (Slot { item: occ, published: true }));
                } else {
                    assert(life.marks[p_i] == before.marks[p_i]);
                }
            };
        };
        assert(full_window(key, life, items) == published_win);

        window_log_advance(win_log, self.win_log, publishing_win, published_win);

        writer.observe(&current);
        if let Some(frontier) = writer.progress() {
            ThreadView::contains_trans(after, start, frontier.seen);
            assert forall|p: int| life.consumed <= p < life.end implies {
                &&& !(#[trigger] life.state(p) is Claimed)
                &&& seen_at(life.points[key.life_key.index(p)], after, life.stamp(p))
            } by {
                let point = life.points[key.life_key.index(p)];
                if p != position {
                    assert(!(before.state(p) is Claimed));
                    assert(life.marks[p] == before.marks[p]);
                    let prior = before.points[key.life_key.index(p)];
                    assert(prior.loc() == point.loc());
                    prior.get_timestamp_loc(point, frontier.seen);
                    point.get_timestamp_monotonic(after, frontier.seen);
                } else {
                    assert(seen_at(point, after, store.timestamp));
                }
            }
        }
        writer.publish(&mut current, view);
        history.install(publishing_win, published_win, offset);
        let ghost history = history.publish(position as nat);
        let tracked res = Reservation {
            ledger: self.ledger.clone(),
            accepted: (ticket, returned), archived, history,
            before: before_win,
            reserved: reserved_win,
            publishing: publishing_win,
            published: published_win,
            reservation: reserve_event,
            publication: pub_cert,
        };
        assert(res.transfers(self.ledger_id(), self.queue_id(), self.capacity(), occ));

        let tracked new_state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (counters, (life.pack(), readers)),
        );
        assert(life_inv(key, new_state.1.1)) by {
            assert forall|p: int| #[trigger] life.records.contains_key(p) implies {
                &&& life.message(p) matches Some(msg)
                &&& (msg.message.contains(S::parts_thread_view(life.records[p]))
                    || (p == life.consumed && life.floor.contains(S::parts_thread_view(life.records[p]))))
            } by {
                if p == position {
                    assert(life.message(p) == Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view }));
                    assert(life.records[p] == parts);
                } else {
                    assert(before.records.contains_key(p));
                    assert(life.records[p] == before.records[p]);
                    assert(life.message(p) == before.message(p));
                    assert(life.consumed == before.consumed);
                    assert(life.floor == before.floor);
                }
            };
        };
        assert(ledger_inv(key, new_state.0, life)) by {
            reveal(ledger_inv);
            assert(ledger_window.instance_id() == key.ledger.id());
            assert(right_specs.instance_id() == key.ledger.id());
            assert(activated matches Some(tok) ==> tok.instance_id() == key.credential_instance);
            assert(activated.is_none() ==> life.consumed == 0 && life.end == 0);
            assert(life.end - life.consumed <= key.capacity);
            assert(full_window(key, life, items) == published_win);
            assert(published_win.valid());
            assert(ledger_window.value() == published_win.identities_only());
            assert(crate::queues::verus::bounded_mp::logs::window_log_valid(win_log, key.win_log, published_win));
            assert forall|p: int|
                #![trigger items.contains_key(p)]
                #![trigger items[p]]
                life.consumed <= p < life.end implies {
                &&& items.contains_key(p)
                &&& (life.state(p) is Published ==> items[p].value == S::packed_item(life.records[p]))
                &&& (life.state(p) is Loaned ==> items[p].value == S::packed_item(life.reader@.lent.unwrap()))
            } by {
                assert(before.consumed <= p < before.end);
                assert(items.contains_key(p));
                assert(life.reader@ == before.reader@);
                if p == position {
                    assert(items[p] == occ);
                    assert(occ.value == S::packed_item(parts));
                    assert(life.records[p] == parts);
                } else {
                    assert(life.marks[p] == before.marks[p]);
                    if life.state(p) is Published {
                        assert(life.records[p] == before.records[p]);
                    }
                    if life.state(p) is Loaned {
                        assert(before.state(p) is Loaned);
                        assert(life.marks.contains_key(p));
                        assert(p == life.consumed);
                        assert(life.hold() is Loaned);
                        assert(life.reader@.lent.is_some());
                    }
                }
            };
        };
        assert(counter_words_inv(key, new_state.1.0.0, new_state.1.0.1.1, life, new_state.1.1.1.1@)) by {
            reveal(counter_words_inv);
            let ghost tail_pt = new_state.1.0.0.0.0;
            let ghost tails = new_state.1.0.0.0.1@;
            let ghost grant_tail = new_state.1.0.1.1.1.0@;
            tails.positions_cover(tail_pt);
            assert forall|p: int|
                #![trigger grant_tail.contains_key(p)]
                #![trigger grant_tail[p]]
                0 <= p < life.end implies {
                &&& grant_tail.contains_key(p)
                &&& tails.positions().contains_key(grant_tail[p])
                &&& tails.positions()[grant_tail[p]] == 2 * (p + 1)
                &&& tail_pt.hist().value(grant_tail[p]) & RESIZING == 0
                &&& life.marks[p]@.granted.contains(tail_pt.hist().thread_view(grant_tail[p]))
            } by {
                assert(grant_tail.contains_key(p));
                let w = grant_tail[p];
                assert(tails.positions().contains_key(w));
                assert(tail_pt.hist().contains_timestamp(w));
                assert(life.marks[p]@.granted == before.marks[p]@.granted);
            };
        };
        expose_pred(key, new_state);
        assert(BoundedMpPred::inv(key, new_state));
        (new_state, res)
    }
}

} // verus!
