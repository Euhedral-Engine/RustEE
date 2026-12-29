// verus: proven
//! Native multi-producer observations, epoch renewal, and reservation.

use super::QueueWord;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    HeadRight, MpEpochHistory, MpQueueWords, MpTailHistory, TailReservation, TicketEvidence,
    TicketObservation, tail_reservation, ticket_observation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{INCREMENT, RESIZING};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{TICKET_PERIOD, exact_wrapping_credit, represents};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::{
    bounded_full_distance, exact_observed_head_distance, reservation_count,
    unsigned_ticket_distance,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, UpdateData, group_view_history, load_acquire, update_fail,
    update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires self.loc() == old(point).loc(), success == Ordering::AcqRel, failure == Ordering::Relaxed,
        ensures
            final(point).loc() == self.loc(),
            exchange@.success_order == Ordering::AcqRel,
            exchange@.failure_order == Some(Ordering::Relaxed),
            exchange@.weak == Some(false),
            match result {
                Ok(previous) => previous == current && update_success(
                    *old(point), *final(point), old(view)@, final(view)@, previous, new, Ordering::AcqRel, exchange@),
                Err(previous) => previous != current && update_fail(
                    *old(point), *final(point), old(view)@, final(view)@, previous, Ordering::Relaxed, exchange@),
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn compare_exchange(
        &self,
        current: i64,
        new: i64,
        success: Ordering,
        failure: Ordering,
    ) -> Result<i64, i64> {
        let (result, _exchange) = verus_exec_expr! {
            self.0.compare_exchange(current, new, success, failure, Tracked(view), Tracked(point))
        };
        proof_with! { |= _exchange }
        result
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(point): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> observed: (Ghost<TicketEvidence>, Ghost<LoadData>)
        requires self.loc() == point.loc(),
        ensures
            observed.1@.order == Ordering::Acquire,
            observed.0@.observation() == (TicketObservation {
                word: self.loc(), ticket: value, stamp: observed.1@.timestamp,
                message: observed.1@.message_view, seen: final(view)@,
            }),
            observed.0@.recorded(*point, final(view)@),
            load_acquire(*point, old(view)@, final(view)@, value, observed.1@.timestamp, observed.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_observe(&self) -> i64 {
        let atomic = &self.0;
        let (value, _read) = verus_exec_expr! {
            atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))
        };
        proof_decl! {
            broadcast use ticket_observation;
            let ghost evidence = TicketEvidence { observation: TicketObservation {
                word: self.loc(), ticket: value, stamp: _read@.timestamp,
                message: _read@.message_view, seen: view@,
            } };
            assert(evidence.observation() == evidence.observation);
        }
        proof_with! { |= (Ghost(evidence), _read) }
        value
    }

    /// Tests the bounded refusal after the observed distance reaches the configured window.
    #[inline(always)]
    #[verus_spec(full =>
        with Ghost(tail_read): Ghost<TicketEvidence>, Ghost(head_read): Ghost<TicketEvidence>,
            Ghost(tail_word): Ghost<AtomicPointsTo<i64>>, Ghost(history): Ghost<MpTailHistory>,
            Ghost(head): Ghost<HeadRight>, Ghost(seen): Ghost<ThreadView>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(positions): Ghost<(int, int)>
        requires
            self.loc() == tail_word.loc(), self.loc() == words.tail(), head.word().loc() == words.head(),
            words.bounded(), 0 < window, window == words.window(),
            history.valid(tail_word), head.valid(),
            tail_read.recorded(tail_word, seen), head_read.recorded(head.word(), seen),
            history.positions()[tail_read.observation().stamp] == positions.0,
            head.positions()[head_read.observation().stamp] == positions.1,
            used == unsigned_ticket_distance(tail_read.observation().ticket, head_read.observation().ticket),
            used >= window as u64,
            used == window as u64 ==> positions.1 - positions.0 < TICKET_PERIOD - window,
        ensures
            full == (used == window as u64),
            full ==> window <= positions.0 - positions.1,
            full ==> (positions.0 - positions.1) % TICKET_PERIOD == window,
            full && positions.0 - positions.1 < TICKET_PERIOD ==> positions.0 - positions.1 == window,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_bounded_full(&self, used: u64, window: i64) -> bool {
        let full = used <= window as u64;
        proof! {
            if full {
                history.represents_observed(tail_word, tail_read, seen);
                assert(head.word().hist().contains_timestamp(head_read.observation().stamp));
                assert(head.positions().contains_key(head_read.observation().stamp));
                bounded_full_distance(
                    tail_read.observation().ticket, head_read.observation().ticket,
                    window, positions.0, positions.1,
                );
            }
        }
        full
    }

    /// The epoch CAS preserves the observed logical epoch across matching writes.
    /// A matching epoch write must be within one unsigned period of the observed head.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>, Tracked(progress): Tracked<&mut MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(head_read): Ghost<TicketEvidence>, Ghost(head_right): Ghost<HeadRight>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(positions): Ghost<(int, int)>
            -> observed: (Ghost<Option<TicketEvidence>>, Ghost<UpdateData>)
        requires
            self.loc() == old(epoch).loc(), self.loc() == words.epoch(),
            old(progress).valid(*old(epoch)),
            tail_read.observation().word == words.tail(), head_right.word().loc() == words.head(),
            epoch_read.recorded(*old(epoch), old(view)@),
            head_right.valid(), head_read.recorded(head_right.word(), old(view)@),
            old(view)@.contains(tail_read.observation().seen),
            current == epoch_read.observation().ticket == tail_read.observation().ticket,
            head == head_read.observation().ticket,
            0 < window, window == words.window(),
            represents(current, positions.0), represents(head, positions.1),
            unsigned_ticket_distance(current, head) < window as u64,
            head_right.positions()[head_read.observation().stamp] == positions.1,
            old(progress).positions()[epoch_read.observation().stamp] == positions.0,
            old(progress).before_recurrence(epoch_read.observation().stamp),
            forall |read: nat| #[trigger] old(epoch).hist().get_value(read) == Some(current)
                && (old(epoch).get_timestamp(old(view)@) matches Some(floor) && floor <= read)
                && !old(epoch).hist().contains_timestamp(read + 1)
                ==> 0 <= positions.0 - positions.1 < TICKET_PERIOD,
            old(progress).renewal_fits(*old(epoch), old(view)@, current, positions.1 + window),
        ensures
            final(progress).valid(*final(epoch)),
            result.0 == wrapping_add(head, window),
            represents(result.0, positions.1 + window),
            observed.1@.success_order == Ordering::AcqRel,
            observed.1@.failure_order == Some(Ordering::Relaxed),
            observed.1@.weak == Some(false),
            final(view)@.contains(old(view)@),
            observed.0@.is_some() == result.1.is_ok(),
            match result.1 {
                Ok(previous) => {
                    let evidence = observed.0@.unwrap();
                    &&& previous == current
                    &&& epoch_read.observation().stamp <= observed.1@.load_timestamp
                    &&& old(progress).positions().contains_key(observed.1@.load_timestamp)
                    &&& old(progress).positions()[observed.1@.load_timestamp] == positions.0
                    &&& unsigned_ticket_distance(current, head) as int == positions.0 - positions.1
                    &&& 0 <= positions.0 - positions.1 < window
                    &&& final(progress).installed() == old(progress).installed()
                    &&& final(progress).tip() == if old(progress).tip() < observed.1@.load_timestamp + 1 {
                        observed.1@.load_timestamp + 1
                    } else { old(progress).tip() }
                    &&& final(progress).positions() == old(progress).positions().insert(
                        observed.1@.load_timestamp + 1, positions.1 + window)
                    &&& update_success(*old(epoch), *final(epoch), old(view)@, final(view)@,
                        current, result.0, Ordering::AcqRel, observed.1@)
                    &&& evidence.observation() == (TicketObservation {
                        word: self.loc(), ticket: result.0, stamp: observed.1@.load_timestamp + 1,
                        message: observed.1@.store_message_view, seen: final(view)@,
                    })
                    &&& evidence.recorded(*final(epoch), final(view)@)
                    &&& observed.1@.store_message_view.contains(head_read.observation().seen)
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(*old(epoch), *final(epoch), old(view)@, final(view)@,
                        other, Ordering::Relaxed, observed.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_renew_epoch(
        &self,
        current: i64,
        head: i64,
        window: i64,
    ) -> (i64, Result<i64, i64>) {
        let next = head.wrapping_add(window);
        proof_decl! { let ghost event; }
        let result = {
            proof_with! { Tracked(epoch), Tracked(view) => Ghost(event) }
            self.compare_exchange(current, next, Ordering::AcqRel, Ordering::Relaxed)
        };
        proof_decl! {
            broadcast use ticket_observation;
            exact_wrapping_credit(head, head, window, positions.1, positions.1);
            let ghost evidence = if result.is_ok() {
                assert(old(epoch).hist().get_value(event.load_timestamp) == Some(current));
                exact_observed_head_distance(current, head, positions.0, positions.1);
                progress.positions_cover(*old(epoch));
                assert(old(epoch).hist().contains_timestamp(event.load_timestamp));
                assert(progress.positions().contains_key(event.load_timestamp));
                super::super::verus::multi_producer::coherence::epoch_value_fixes_position_from(
                    *progress, *old(epoch), current, epoch_read.observation().stamp, event.load_timestamp,
                );
                progress.record_renewal(*old(epoch), *epoch, old(view)@, epoch_read, next, event, positions.1 + window);
                let entry = TicketEvidence { observation: TicketObservation {
                    word: self.loc(), ticket: next, stamp: event.load_timestamp + 1,
                    message: event.store_message_view, seen: view@,
                } };
                assert(entry.observation() == entry.observation);
                Some(entry)
            } else {
                None
            };
        }
        proof_with! { |= (Ghost(evidence), Ghost(event)) }
        (next, result)
    }

    /// The observed tail write must be within one counter period of the current write.
    /// The epoch receipt must grant room for that same logical tail position.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epoch_history): Tracked<&MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_credit): Ghost<TicketEvidence>,
            Ghost(words): Ghost<MpQueueWords>,
            Ghost(positions): Ghost<(int, int)>, Ghost(wanted): Ghost<i64>
            -> observed: (Tracked<Option<TailReservation>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == words.tail(), old(progress).valid(*old(tail)),
            tail_read.recorded(*old(tail), old(view)@), epoch_credit.recorded(*epoch, old(view)@),
            epoch.loc() == words.epoch(),
            epoch_history.valid(*epoch),
            epoch_history.positions()[epoch_credit.observation().stamp] == positions.1,
            current == tail_read.observation().ticket, current & RESIZING == 0,
            old(progress).before_recurrence(tail_read.observation().stamp),
            old(progress).positions()[tail_read.observation().stamp] == positions.0,
            0 < words.window(),
            represents(current, positions.0), represents(epoch_credit.observation().ticket, positions.1),
            positions.0 % 2 == 0, positions.1 % 2 == 0,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
            if SINGLE {
                count == INCREMENT
            } else {
                let room = wrapping_sub(epoch_credit.observation().ticket, current);
                0 < room && count == if wanted < room { wanted } else { room }
            },
            old(tail).hist().is_max_timestamp(tail_read.observation().stamp)
                ==> 0 < positions.1 - positions.0 <= words.window(),
        ensures
            final(progress).valid(*final(tail)), final(view)@.contains(old(view)@),
            observed.1@.success_order == Ordering::AcqRel,
            observed.1@.failure_order == Some(Ordering::Relaxed),
            observed.1@.weak == Some(false),
            observed.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& observed.1@.load_timestamp == tail_read.observation().stamp
                    &&& old(tail).hist().is_max_timestamp(observed.1@.load_timestamp)
                    &&& final(tail).hist().is_max_timestamp(observed.1@.load_timestamp + 1)
                    &&& old(progress).tip() == observed.1@.load_timestamp
                    &&& final(progress).tip() == observed.1@.load_timestamp + 1
                    &&& final(progress).positions() == old(progress).positions().insert(final(progress).tip(), positions.0 + count)
                    &&& 0 < count <= wanted && positions.0 + count <= positions.1
                    &&& count % 2 == 0
                    &&& count as int == if wanted <= positions.1 - positions.0 { wanted as int } else { positions.1 - positions.0 }
                    &&& represents(wrapping_add(current, count), positions.0 + count)
                    &&& observed.0@.unwrap().interval() == (self.loc(), observed.1@.load_timestamp + 1,
                        positions.0, positions.0 + count)
                    &&& observed.1@.store_message_view.contains(tail_read.observation().message)
                    &&& observed.1@.store_message_view.contains(epoch_credit.observation().seen)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, wrapping_add(current, count), Ordering::AcqRel, observed.1@)
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(*old(tail), *final(tail), old(view)@, final(view)@,
                        other, Ordering::Relaxed, observed.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_claim<const SINGLE: bool>(
        &self,
        current: i64,
        count: i64,
    ) -> Result<i64, i64> {
        proof_decl! { let ghost before = *tail; let ghost start = view@; }
        let next = current.wrapping_add(count);
        let (result, _operation) = claim_tail_word!(self, current, next, &mut *view, &mut *tail);
        proof_decl! {
            if result.is_ok() {
                assert(before.hist().contains_timestamp(_operation@.load_timestamp));
                progress.update_is_current(before, *tail, next, _operation@);
            }
            let tracked grant = Self::record_claim::<SINGLE>(
                before, *tail, *epoch, progress, *epoch_history, start, view@,
                tail_read, epoch_credit, words, positions, wanted, current, count, result, _operation@,
            );
        }
        proof_with! { |= (Tracked(grant), _operation) }
        result
    }
}

verus! {

impl QueueWord {
    /// Turn the actual strong CAS result into a logical interval.
    pub(super) proof fn record_claim<const SINGLE: bool>(
        before: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, epoch: AtomicPointsTo<i64>,
        tracked progress: &mut MpTailHistory, epoch_history: MpEpochHistory, start: ThreadView, seen: ThreadView,
        tail_read: TicketEvidence, epoch_credit: TicketEvidence, words: MpQueueWords, positions: (int, int),
        wanted: i64, current: i64, count: i64, result: Result<i64, i64>, event: UpdateData,
    ) -> (tracked granted: Option<TailReservation>)
        requires
            before.loc() == words.tail(), old(progress).valid(before),
            tail_read.recorded(before, start), epoch_credit.recorded(epoch, start),
            epoch.loc() == words.epoch(),
            epoch_history.valid(epoch),
            epoch_history.positions()[epoch_credit.observation().stamp] == positions.1,
            current == tail_read.observation().ticket, current & RESIZING == 0,
            result.is_ok() ==>
                old(progress).positions()[event.load_timestamp] - positions.0 < TICKET_PERIOD,
            old(progress).positions()[tail_read.observation().stamp] == positions.0,
            0 < words.window(),
            represents(current, positions.0), represents(epoch_credit.observation().ticket, positions.1),
            positions.0 % 2 == 0, positions.1 % 2 == 0,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
            if SINGLE {
                count == INCREMENT
            } else {
                let room = wrapping_sub(epoch_credit.observation().ticket, current);
                0 < room && count == if wanted < room { wanted } else { room }
            },
            before.hist().is_max_timestamp(tail_read.observation().stamp)
                ==> 0 < positions.1 - positions.0 <= words.window(),
            event.success_order == Ordering::AcqRel, event.failure_order == Some(Ordering::Relaxed), event.weak == Some(false),
            match result {
                Ok(previous) => previous == current && update_success(
                    before, after, start, seen, current, wrapping_add(current, count), Ordering::AcqRel, event),
                Err(other) => current != other && update_fail(before, after, start, seen, other, Ordering::Relaxed, event),
            },
        ensures
            final(progress).valid(after), seen.contains(start),
            event.success_order == Ordering::AcqRel,
            event.failure_order == Some(Ordering::Relaxed),
            event.weak == Some(false),
            granted.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& event.load_timestamp == tail_read.observation().stamp
                    &&& before.hist().is_max_timestamp(event.load_timestamp)
                    &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                    &&& old(progress).tip() == event.load_timestamp
                    &&& final(progress).tip() == event.load_timestamp + 1
                    &&& final(progress).positions() == old(progress).positions().insert(final(progress).tip(), positions.0 + count)
                    &&& 0 < count <= wanted && positions.0 + count <= positions.1
                    &&& count % 2 == 0
                    &&& count as int == if wanted <= positions.1 - positions.0 { wanted as int } else { positions.1 - positions.0 }
                    &&& represents(wrapping_add(current, count), positions.0 + count)
                    &&& granted.unwrap().interval() == (before.loc(), event.load_timestamp + 1,
                        positions.0, positions.0 + count)
                    &&& event.store_message_view.contains(tail_read.observation().message)
                    &&& event.store_message_view.contains(epoch_credit.observation().seen)
                    &&& update_success(before, after, start, seen,
                        current, wrapping_add(current, count), Ordering::AcqRel, event)
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(before, after, start, seen,
                        other, Ordering::Relaxed, event)
                },
            },
    {
        broadcast use tail_reservation;
        if result.is_ok() {
            progress.match_tail_read(before, tail_read, start, event.load_timestamp);
            assert(before.hist().get_value(event.load_timestamp) == Some(current));
            assert(before.hist().contains_timestamp(event.load_timestamp));
            progress.update_is_current(before, after, wrapping_add(current, count), event);
            reservation_count::<SINGLE>(
                current, epoch_credit.observation().ticket, positions, wanted, count, words.window(),
            );
            progress.append(before, after, wrapping_add(current, count), event, positions.0 + count);
            let tracked reserved = TailReservation {
                interval: (before.loc(), event.load_timestamp + 1, positions.0, positions.0 + count),
            };
            assert(reserved.interval() == reserved.interval);
            Some(reserved)
        } else {
            None
        }
    }
}

} // verus!
