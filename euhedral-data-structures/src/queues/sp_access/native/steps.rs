// verus: proven
//! Producer-loop steps: one native call with the lemmas that belong to it, stated over the
//! closed producer state so the loop does not repeat the native postcondition.

use super::QueueWord;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{Chunk, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    ChunkGenerations, HeadRight, MpEpochHistory, MpQueueWords, MpTailHistory, ResizeClaim,
    ResizeSample, TailReservation, TicketEvidence, TicketObservation, claim_ticket_unfrozen,
    claim_won, epoch_loaded, epoch_position_bound, epoch_tip_bound, finish_won,
    freeze_ticket_frozen, freeze_won, head_loaded, install_won, producer_state,
    producer_state_valid, renewal_above_tail, renewal_premises, renewal_won, state_later,
    tail_loaded,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core_config::Config;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{INCREMENT, RESIZING};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::TICKET_PERIOD;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::update_success;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
impl QueueWord {
    /// Load the tail word: the state still holds, and the loaded stamp is within one period
    /// of the tip.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(value =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<int>
            -> read: Ghost<TicketEvidence>
        requires
            self.loc() == tail.loc(),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, final(view)@),
            read@.recorded(*tail, final(view)@),
            read@.observation().ticket == value,
            progress.before_recurrence(read@.observation().stamp),
            progress.positions().contains_key(read@.observation().stamp),
            represents(value, progress.positions()[read@.observation().stamp]),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_load_tail(&self) -> i64 {
        proof_decl! {
            let ghost before = view@;
            let ghost evidence;
            let ghost load;
        }
        let value = {
            proof_with! { Tracked(&*tail), Tracked(&mut *view) => (Ghost(evidence), Ghost(load)) }
            self.mp_observe()
        };
        proof! {
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            progress.represents_observed(*tail, evidence, view@);
            progress.positions_cover(*tail);
            tail_loaded(*progress, *tail, *epochs, *epoch, *head, window, before, view@, evidence);
        }
        proof_with! { |= Ghost(evidence) }
        value
    }

    /// Load the epoch word after an unfrozen tail load: the credit lies in the tail's window.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(value =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(window): Ghost<int>
            -> read: Ghost<TicketEvidence>
        requires
            self.loc() == epoch.loc(),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, old(view)@),
            tail_read.recorded(*tail, old(view)@),
            tail_read.observation().ticket & RESIZING == 0,
        ensures
            final(view)@.contains(old(view)@),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, final(view)@),
            read@.recorded(*epoch, final(view)@),
            read@.observation().ticket == value,
            epochs.before_recurrence(read@.observation().stamp),
            epochs.positions().contains_key(read@.observation().stamp),
            represents(value, epochs.positions()[read@.observation().stamp]),
            progress.positions()[tail_read.observation().stamp] % 2 == 0,
            epochs.positions()[read@.observation().stamp] % 2 == 0,
            progress.positions()[tail_read.observation().stamp]
                <= epochs.positions()[read@.observation().stamp],
            tail.hist().is_max_timestamp(tail_read.observation().stamp)
                ==> epochs.positions()[read@.observation().stamp]
                    <= progress.positions()[tail_read.observation().stamp] + window,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_load_epoch(&self) -> i64 {
        proof_decl! {
            let ghost before = view@;
            let ghost evidence;
            let ghost load;
        }
        let value = {
            proof_with! { Tracked(&*epoch), Tracked(&mut *view) => (Ghost(evidence), Ghost(load)) }
            self.mp_observe()
        };
        proof! {
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            epochs.represents_observed(*epoch, evidence, view@);
            epochs.positions_cover(*epoch);
            epoch_loaded(*progress, *tail, *epochs, *epoch, *head, window, before, view@,
                tail_read, evidence, load);
        }
        proof_with! { |= Ghost(evidence) }
        value
    }

    /// Observe the head word: the state still holds, the stamp is a head write that represents
    /// the loaded ticket, and it lies within one period below the latest epoch position.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(value =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<int>
            -> read: Ghost<TicketEvidence>
        requires
            self.loc() == head.word().loc(),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, final(view)@),
            read@.recorded(head.word(), final(view)@),
            read@.observation().word == head.word().loc(),
            read@.observation().ticket == value,
            head.positions().contains_key(read@.observation().stamp),
            represents(value, head.positions()[read@.observation().stamp]),
            epochs.positions()[epochs.tip()] - head.positions()[read@.observation().stamp]
                < TICKET_PERIOD,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_load_head(&self) -> i64 {
        proof_decl! {
            let ghost before = view@;
            let ghost evidence;
            let ghost load;
        }
        let value = {
            proof_with! { Tracked(head.borrow_word()), Tracked(&mut *view) => (Ghost(evidence), Ghost(load)) }
            self.mp_observe()
        };
        proof! {
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            assert(head.word().hist().contains_timestamp(evidence.observation().stamp));
            head_loaded(*progress, *tail, *epochs, *epoch, *head, window, before, view@,
                evidence.observation().stamp);
        }
        proof_with! { |= Ghost(evidence) }
        value
    }

    /// Refuse a bounded reservation as full: the observed tail and head writes, taken at the
    /// loop's view, are exactly the window apart. A different distance is another producer's
    /// progress and the loop samples again.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(full =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(head_read): Ghost<TicketEvidence>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(window_int): Ghost<int>
        requires
            self.loc() == tail.loc(), self.loc() == words.tail(),
            head.word().loc() == words.head(), epoch.loc() == words.epoch(),
            words.bounded(), 0 < window, window == words.window(), window_int == window as int,
            producer_state(*progress, *tail, *epochs, *epoch, *head, window_int, view@),
            tail_read.recorded(*tail, view@), head_read.recorded(head.word(), view@),
            progress.positions().contains_key(tail_read.observation().stamp),
            head.positions().contains_key(head_read.observation().stamp),
            used == unsigned_ticket_distance(tail_read.observation().ticket,
                head_read.observation().ticket),
            used >= window as u64,
            used == window as u64 ==> head.positions()[head_read.observation().stamp]
                - progress.positions()[tail_read.observation().stamp] < TICKET_PERIOD - window,
        ensures
            full == (used == window as u64),
            full ==> window <= progress.positions()[tail_read.observation().stamp]
                - head.positions()[head_read.observation().stamp],
            full && progress.positions()[tail_read.observation().stamp]
                - head.positions()[head_read.observation().stamp] < TICKET_PERIOD
                ==> progress.positions()[tail_read.observation().stamp]
                    - head.positions()[head_read.observation().stamp] == window,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_refuse_full(&self, used: u64, window: i64) -> bool {
        proof! {
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window_int, view@);
        }
        {
            proof_with! { Ghost(tail_read), Ghost(head_read), Ghost(*tail), Ghost(*progress),
            Ghost(*head), Ghost(view@), Ghost(words),
            Ghost((progress.positions()[tail_read.observation().stamp],
                head.positions()[head_read.observation().stamp])) }
            self.mp_bounded_full(used, window)
        }
    }

    /// Renew the epoch from a sampled head: the state holds with the renewed epoch history on
    /// a win, and with the later view on a loss. A renewal that reads an
    /// older epoch fits above every later epoch write because the sampled head is covered by a
    /// tail write whose view the renewer has loaded.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&mut MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(head_read): Ghost<TicketEvidence>, Ghost(words): Ghost<MpQueueWords>,
            Ghost(window): Ghost<int>
            -> renewed: (Ghost<Option<TicketEvidence>>, Ghost<UpdateData>)
        requires
            self.loc() == old(epoch).loc(), self.loc() == words.epoch(),
            producer_state(*progress, *tail, *old(epochs), *old(epoch), *head, window, old(view)@),
            tail.loc() == words.tail(), head.word().loc() == words.head(),
            tail_read.recorded(*tail, old(view)@),
            epoch_read.recorded(*old(epoch), old(view)@),
            head_read.recorded(head.word(), old(view)@),
            head.positions().contains_key(head_read.observation().stamp),
            current == epoch_read.observation().ticket == tail_read.observation().ticket,
            head_ticket == head_read.observation().ticket,
            0 < window < TICKET_PERIOD, window % 2 == 0, window == words.window(),
            window_ticket == window,
            represents(current, old(epochs).positions()[epoch_read.observation().stamp]),
            represents(head_ticket, head.positions()[head_read.observation().stamp]),
            unsigned_ticket_distance(current, head_ticket) < window as u64,
            old(epochs).before_recurrence(epoch_read.observation().stamp),
            progress.positions().contains_key(tail_read.observation().stamp),
            represents(current, progress.positions()[tail_read.observation().stamp]),
            progress.positions()[tail_read.observation().stamp]
                <= old(epochs).positions()[epoch_read.observation().stamp],
            tail.hist().is_max_timestamp(tail_read.observation().stamp)
                ==> old(epochs).positions()[epoch_read.observation().stamp]
                    <= progress.positions()[tail_read.observation().stamp] + window,
            old(epochs).positions()[old(epochs).tip()]
                - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
        ensures
            final(view)@.contains(old(view)@),
            renewed.0@.is_some() == result.1.is_ok(),
            result.1.is_ok() ==> {
                &&& result.1 == Ok::<i64, i64>(current)
                &&& result.0 == wrapping_add(head_ticket, window_ticket)
                &&& renewed.0@.unwrap().recorded(*final(epoch), final(view)@)
                &&& renewed.0@.unwrap().observation().ticket == result.0
                &&& renewed.0@.unwrap().observation().word == words.epoch()
                &&& final(epoch).loc() == old(epoch).loc()
                &&& final(epochs).positions().contains_key(renewed.0@.unwrap().observation().stamp)
                &&& represents(result.0, final(epochs).positions()[renewed.0@.unwrap().observation().stamp])
                &&& final(epochs).positions()[renewed.0@.unwrap().observation().stamp] % 2 == 0
                &&& tail.hist().is_max_timestamp(tail_read.observation().stamp) ==> {
                    &&& progress.positions().contains_key(tail_read.observation().stamp)
                    &&& final(epochs).positions()[renewed.0@.unwrap().observation().stamp]
                        <= progress.positions()[tail_read.observation().stamp] + window
                    &&& progress.positions()[tail_read.observation().stamp]
                        < final(epochs).positions()[renewed.0@.unwrap().observation().stamp]
                }
                &&& producer_state(*progress, *tail, *final(epochs), *final(epoch), *head,
                    window, final(view)@)
            },
            result.1.is_err() ==> {
                &&& *final(epoch) == *old(epoch)
                &&& *final(epochs) == *old(epochs)
                &&& producer_state(*progress, *tail, *final(epochs), *final(epoch), *head,
                    window, final(view)@)
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_renew(
        &self,
        current: i64,
        head_ticket: i64,
        window_ticket: i64,
    ) -> (i64, Result<i64, i64>) {
        proof_decl! {
            let ghost positions = (epochs.positions()[epoch_read.observation().stamp],
                head.positions()[head_read.observation().stamp]);
            let ghost before = view@;
            let ghost epochs_before = *epochs;
            let ghost epoch_before = *epoch;
            let ghost renewal;
            let ghost event;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            assert(epoch.hist().get_value(epoch_read.observation().stamp) == Some(current));
            renewal_premises(*progress, *tail, *epochs, *epoch, *head, window, before, current,
                epoch_read.observation().stamp, head_read);
        }
        let (next, result) = {
            proof_with! { Tracked(&mut *epoch), Tracked(&mut *epochs), Tracked(&mut *view),
            Ghost(tail_read), Ghost(epoch_read), Ghost(head_read), Ghost(*head), Ghost(words),
            Ghost(positions) => (Ghost(renewal), Ghost(event)) }
            self.mp_renew_epoch(current, head_ticket, window_ticket)
        };
        proof! {
            if result.is_ok() {
                renewal_won(*progress, *tail, epochs_before, epoch_before, *head, window, *epochs,
                    *epoch, before, view@, current, next, event, head_read, renewal.unwrap());
                epochs.positions_cover(*epoch);
                epochs.represents_observed(*epoch, renewal.unwrap(), view@);
                producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, view@);
                if tail.hist().is_max_timestamp(tail_read.observation().stamp) {
                    renewal_above_tail(current, progress.positions()[tail_read.observation().stamp],
                        positions.0, positions.1, window);
                    epoch_position_bound(*progress, *tail, *epochs, *epoch, *head, window, view@,
                        renewal.unwrap().observation().stamp, tail_read.observation().stamp);
                }
            } else {
                state_later(*progress, *tail, epochs_before, epoch_before, *head, window, before,
                    view@);
            }
        }
        proof_with! { |= (Ghost(renewal), Ghost(event)) }
        (next, result)
    }

    /// Claim `count` places from the tail: on a win the state holds with the extended tail
    /// history and the claimed interval is returned; on a loss it holds at the later view.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(credit): Ghost<TicketEvidence>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(window): Ghost<int>, Ghost(wanted): Ghost<i64>
            -> observed: (Tracked<Option<TailReservation>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == words.tail(), epoch.loc() == words.epoch(),
            head.word().loc() == words.head(),
            producer_state(*old(progress), *old(tail), *epochs, *epoch, *head, window, old(view)@),
            tail_read.recorded(*old(tail), old(view)@), credit.recorded(*epoch, old(view)@),
            old(progress).positions().contains_key(tail_read.observation().stamp),
            epochs.positions().contains_key(credit.observation().stamp),
            current == tail_read.observation().ticket, current & RESIZING == 0,
            old(progress).before_recurrence(tail_read.observation().stamp),
            0 < window, window == words.window(),
            represents(current, old(progress).positions()[tail_read.observation().stamp]),
            represents(credit.observation().ticket, epochs.positions()[credit.observation().stamp]),
            old(progress).positions()[tail_read.observation().stamp] % 2 == 0,
            epochs.positions()[credit.observation().stamp] % 2 == 0,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
            if SINGLE {
                count == INCREMENT
            } else {
                let room = wrapping_sub(credit.observation().ticket, current);
                0 < room && count == if wanted < room { wanted } else { room }
            },
            old(tail).hist().is_max_timestamp(tail_read.observation().stamp)
                ==> 0 < epochs.positions()[credit.observation().stamp]
                    - old(progress).positions()[tail_read.observation().stamp] <= window,
        ensures
            final(view)@.contains(old(view)@),
            observed.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& observed.1@.load_timestamp == tail_read.observation().stamp
                    &&& old(tail).hist().is_max_timestamp(observed.1@.load_timestamp)
                    &&& old(progress).tip() == observed.1@.load_timestamp
                    &&& final(progress).tip() == observed.1@.load_timestamp + 1
                    &&& 0 < count <= wanted
                    &&& count % 2 == 0
                    &&& observed.0@.unwrap().interval() == (self.loc(),
                        observed.1@.load_timestamp + 1,
                        old(progress).positions()[tail_read.observation().stamp],
                        old(progress).positions()[tail_read.observation().stamp] + count)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, wrapping_add(current, count), Ordering::AcqRel, observed.1@)
                    &&& producer_state(*final(progress), *final(tail), *epochs, *epoch, *head,
                        window, final(view)@)
                    &&& epochs.sees_install(*epoch, final(view)@)
                },
                Err(_) => {
                    &&& *final(progress) == *old(progress)
                    &&& *final(tail) == *old(tail)
                    &&& producer_state(*final(progress), *final(tail), *epochs, *epoch, *head,
                        window, final(view)@)
                },
            },
            final(tail).loc() == old(tail).loc(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_claim_won<const SINGLE: bool>(
        &self,
        current: i64,
        count: i64,
    ) -> Result<i64, i64> {
        proof_decl! {
            let ghost positions = (progress.positions()[tail_read.observation().stamp],
                epochs.positions()[credit.observation().stamp]);
            let ghost before = view@;
            let ghost tails_before = *progress;
            let ghost tail_before = *tail;
            let tracked reservation;
            let ghost event;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
        }
        let result = {
            proof_with! { Tracked(&mut *tail), Tracked(epoch), Tracked(&mut *progress),
            Tracked(epochs), Tracked(&mut *view), Ghost(tail_read), Ghost(credit),
            Ghost(words), Ghost(positions), Ghost(wanted) => (Tracked(reservation), Ghost(event)) }
            self.mp_claim::<SINGLE>(current, count)
        };
        proof! {
            if result.is_ok() {
                claim_ticket_unfrozen(current, count);
                claim_won(tails_before, tail_before, *epochs, *epoch, *head, window, *progress,
                    *tail, before, view@, current, wrapping_add(current, count), event, credit,
                    positions.0 + count);
            } else {
                state_later(*progress, *tail, *epochs, *epoch, *head, window, before, view@);
            }
        }
        proof_with! { |= (Tracked(reservation), Ghost(event)) }
        result
    }
}

#[verus_verify]
impl QueueWord {
    /// Freeze the tail at an exhausted sample: on a win the state holds with the frozen tail
    /// write, and the resize right records that this thread's view sees it.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(sample): Ghost<ResizeSample>, Ghost(config): Ghost<Config>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(window): Ghost<int>
            -> frozen: (Tracked<Option<ResizeClaim>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == sample.tail, self.loc() == words.tail(),
            epoch.loc() == sample.epoch, epoch.loc() == words.epoch(),
            head.word().loc() == words.head(),
            producer_state(*old(progress), *old(tail), *epochs, *epoch, *head, window, old(view)@),
            sample.ticket == current, current & RESIZING == 0,
            represents(current, sample.logical_tail),
            config.valid_credit_window(), !config.bounded_mode(), sample.window == config.credit_window(),
            !words.bounded(), sample.window == words.window(), window == words.window(),
            tail_read.recorded(*old(tail), old(view)@),
            tail_read.observation().ticket == current,
            tail_read.observation().stamp == sample.tail_stamp,
            old(progress).before_recurrence(sample.tail_stamp),
            old(progress).positions()[sample.tail_stamp] == sample.logical_tail,
            epoch_read.recorded(*epoch, old(view)@),
            epoch_read.observation().ticket == current,
            epoch_read.observation().stamp == sample.epoch_stamp,
            old(tail).hist().is_max_timestamp(sample.tail_stamp)
                ==> epochs.positions()[sample.epoch_stamp] == sample.logical_tail,
        ensures
            final(view)@.contains(old(view)@),
            frozen.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    let claim = frozen.0@.unwrap();
                    &&& previous == current
                    &&& claim.sample() == sample
                    &&& claim.head() == words.head()
                    &&& claim.freeze() == frozen.1@
                    &&& frozen.1@.load_timestamp == sample.tail_stamp
                    &&& claim.installed().is_none()
                    &&& claim.linked().is_none()
                    &&& claim.frozen(*final(tail), final(view)@)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, current | RESIZING, Ordering::AcqRel, frozen.1@)
                    &&& old(tail).hist().is_max_timestamp(sample.tail_stamp)
                    &&& final(progress).tip() == frozen.1@.load_timestamp + 1
                    &&& final(progress).positions()[frozen.1@.load_timestamp + 1]
                        == sample.logical_tail + RESIZING
                    &&& producer_state(*final(progress), *final(tail), *epochs, *epoch, *head,
                        window, final(view)@)
                    &&& epochs.sees_install(*epoch, final(view)@)
                },
                Err(_) => {
                    &&& *final(progress) == *old(progress)
                    &&& *final(tail) == *old(tail)
                    &&& producer_state(*final(progress), *final(tail), *epochs, *epoch, *head,
                        window, final(view)@)
                },
            },
            final(tail).loc() == old(tail).loc(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_freeze_won(&self, current: i64) -> Result<i64, i64> {
        proof_decl! {
            let ghost before = view@;
            let ghost tails_before = *progress;
            let ghost tail_before = *tail;
            let tracked claim;
            let ghost event;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
        }
        let result = {
            proof_with! { Tracked(&mut *tail), Tracked(epoch), Tracked(&mut *progress),
            Tracked(epochs), Tracked(&mut *view), Ghost(tail_read), Ghost(epoch_read),
            Ghost(sample), Ghost(config), Ghost(words) => (Tracked(claim), Ghost(event)) }
            self.mp_freeze(current)
        };
        proof! {
            if result.is_ok() {
                freeze_ticket_frozen(current);
                freeze_won(tails_before, tail_before, *epochs, *epoch, *head, window, *progress,
                    *tail, before, view@, current, current | RESIZING, event,
                    sample.logical_tail + RESIZING);
            } else {
                state_later(*progress, *tail, *epochs, *epoch, *head, window, before, view@);
            }
        }
        proof_with! { |= (Tracked(claim), Ghost(event)) }
        result
    }
}

#[verus_verify]
impl QueueWord {
    /// Install the successor epoch one window above the frozen logical tail: the state holds
    /// with the new epoch history, and the resize right records the install.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(
        with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(epochs): Tracked<&mut MpEpochHistory>, Tracked(tail): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(head): Tracked<&HeadRight>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(head_read): Ghost<TicketEvidence>,
            Ghost(state_window): Ghost<int>
            -> write: Ghost<StoreData>
        requires
            self.loc() == old(epoch).loc(), self.loc() == old(claim).sample().epoch,
            head.word().loc() == old(claim).head(),
            producer_state(*progress, *tail, *old(epochs), *old(epoch), *head, state_window, old(view)@),
            old(epochs).sees_install(*old(epoch), old(view)@),
            old(epochs).positions()[old(claim).sample().epoch_stamp] == old(claim).sample().logical_tail,
            progress.tip() == old(claim).freeze().load_timestamp + 1,
            progress.positions()[progress.tip()] == old(claim).sample().logical_tail + RESIZING,
            old(claim).sample().logical_tail % 2 == 0, window % 2 == 0,
            state_window == window as int,
            old(claim).frozen(*tail, old(view)@),
            old(claim).installed().is_none(), old(claim).linked().is_none(),
            ticket == old(claim).sample().ticket, window == old(claim).sample().window,
            0 < window, represents(ticket, old(claim).sample().logical_tail),
            old(epoch).hist().get_value(old(claim).sample().epoch_stamp) == Some(ticket),
            old(epoch).get_timestamp(old(view)@) matches Some(seen) && old(claim).sample().epoch_stamp <= seen,
            head_read.recorded(head.word(), old(view)@),
            head.positions().contains_key(head_read.observation().stamp),
            old(claim).sample().logical_tail + window
                - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
        ensures
            final(claim).sample() == old(claim).sample(),
            final(claim).head() == old(claim).head(),
            final(claim).freeze() == old(claim).freeze(),
            final(claim).linked().is_none(),
            final(claim).installed() == Some((write@, final(view)@)),
            final(claim).frozen(*tail, final(view)@),
            final(view)@.contains(old(view)@),
            final(epochs).positions().contains_key(write@.timestamp),
            final(epochs).installed() == write@.timestamp,
            final(epochs).positions()[write@.timestamp] == old(claim).sample().logical_tail + window,
            final(epoch).loc() == old(epoch).loc(),
            sees_latest(*final(epoch), final(view)@, write@.timestamp),
            write@.message_view.contains(old(view)@),
            producer_state(*progress, *tail, *final(epochs), *final(epoch), *head, state_window,
                final(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the install receipt with unit"
    )]
    pub(in crate::queues) fn mp_install_won(&self, ticket: i64, window: i64) {
        proof_decl! {
            let ghost before = view@;
            let ghost epochs_before = *epochs;
            let ghost epoch_before = *epoch;
            let ghost position = claim.sample().logical_tail + window;
            let ghost write;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, state_window, before);
            epoch_tip_bound(*progress, *tail, *epochs, *epoch, *head, state_window, before);
            freeze_ticket_frozen(claim.sample().ticket);
            assert(tail.hist().value(progress.tip()) & RESIZING != 0);
            assert(RESIZING == 1) by {
                reveal(RESIZING);
                reveal(INCREMENT);
                assert(RESIZING == 1) by (compute_only);
            };
            assert(progress.positions()[progress.tip()] == claim.sample().logical_tail + 1);
            assert(epochs.positions()[epochs.tip()] <= position && position % 2 == 0) by {
                let e = epochs.positions()[epochs.tip()];
                let lt = claim.sample().logical_tail;
                assert(e <= lt + 1 + window);
                assert(e % 2 == 0);
                assert(lt % 2 == 0);
                assert(window % 2 == 0);
            };
        }
        {
            proof_with! { Tracked(&mut *claim), Tracked(&mut *epoch), Tracked(&mut *epochs),
            Tracked(tail), Tracked(&mut *view) => Ghost(write) }
            self.mp_install_epoch(ticket, window);
        }
        proof_decl! {
            install_won(*progress, *tail, epochs_before, epoch_before, *head, state_window,
                *epochs, *epoch, before, view@, wrapping_add(ticket, window), write, position,
                head_read);
        }
        proof_with! { |= Ghost(write) }
        ()
    }

    /// Reopen the tail after the link: the state holds with the unfrozen tail write, which
    /// the installed epoch authorizes.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(previous =>
        with Tracked(claim): Tracked<ResizeClaim>, Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(epochs): Tracked<&MpEpochHistory>, Tracked(head): Tracked<&HeadRight>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(window): Ghost<int>
            -> exchange: Ghost<UpdateData>
        requires
            self.loc() == old(tail).loc(),
            producer_state(*old(progress), *old(tail), *epochs, *epoch, *head, window, old(view)@),
            head.word().loc() == claim.head(), epoch.loc() == claim.sample().epoch,
            window == claim.sample().window,
            claim.frozen(*old(tail), old(view)@),
            old(progress).tip() == claim.freeze().load_timestamp + 1,
            old(progress).positions()[claim.freeze().load_timestamp + 1]
                == claim.sample().logical_tail + RESIZING,
            claim.installed().is_some(), claim.linked().is_some(),
            old(view)@.contains(claim.linked().unwrap().message_view),
            claim.linked().unwrap().message_view.contains(claim.installed().unwrap().1),
            claim.sample().ticket & RESIZING == 0,
            represents(claim.sample().ticket, claim.sample().logical_tail),
            claim.sample().logical_tail % 2 == 0, 2 <= window,
            epochs.positions().contains_key(claim.installed().unwrap().0.timestamp),
            epochs.installed() == claim.installed().unwrap().0.timestamp,
            epochs.positions()[claim.installed().unwrap().0.timestamp]
                == claim.sample().logical_tail + window,
            sees_latest(*epoch, claim.installed().unwrap().1, claim.installed().unwrap().0.timestamp),
        ensures
            final(view)@.contains(old(view)@),
            previous == claim.sample().ticket | RESIZING,
            exchange@.load_timestamp == claim.freeze().load_timestamp + 1,
            exchange@.store_message_view.contains(claim.linked().unwrap().message_view),
            exchange@.store_message_view.contains(claim.installed().unwrap().1),
            final(progress).tip() == exchange@.load_timestamp + 1,
            previous & RESIZING != 0,
            final(tail).loc() == old(tail).loc(),
            update_success(*old(tail), *final(tail), old(view)@, final(view)@, previous,
                wrapping_add(previous, RESIZING), Ordering::Release, exchange@),
            final(progress).positions() == old(progress).positions().insert(final(progress).tip(),
                claim.sample().logical_tail + INCREMENT),
            producer_state(*final(progress), *final(tail), *epochs, *epoch, *head, window,
                final(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_finish_won(&self) -> i64 {
        proof_decl! {
            let ghost before = view@;
            let ghost tails_before = *progress;
            let ghost tail_before = *tail;
            let ghost installed = claim.installed().unwrap();
            let ghost sample = claim.sample();
            let ghost exchange;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            assert(INCREMENT == 2) by {
                reveal(INCREMENT);
                assert(INCREMENT == 2) by (compute_only);
            };
            freeze_ticket_frozen(claim.sample().ticket);
        }
        let previous = {
            proof_with! { Tracked(claim), Tracked(&mut *tail), Tracked(&mut *progress),
            Tracked(&mut *view) => Ghost(exchange) }
            self.mp_finish_resize()
        };
        proof_decl! {
            finish_won(tails_before, tail_before, *epochs, *epoch, *head, window, *progress,
                *tail, before, view@, previous, wrapping_add(previous, RESIZING), exchange,
                installed.1, installed.0.timestamp, sample.logical_tail + INCREMENT);
        }
        proof_with! { |= Ghost(exchange) }
        previous
    }
}

verus! {

/// A successful claim or freeze carries the sampled chunk's identity into
/// the next tail write.
#[allow(dead_code, reason = "called by the producer loop once it is ported")]
pub(in crate::queues) proof fn won_ledger<T, S: SlotStorage<T>>(
    tracked ledger: &mut ChunkGenerations<T, S>, chunk_word: AtomicPointsTo<*mut Chunk<T, S>>,
    tail_before: AtomicPointsTo<i64>, tail_after: AtomicPointsTo<i64>, prior_view: ThreadView,
    after_view: ThreadView, before_chunk_read: ThreadView, chunk_stamp: nat,
    chunk: *mut Chunk<T, S>, tail_read: TicketEvidence, tail_value: i64, stored: i64,
    event: UpdateData,
)
    requires
        old(ledger).valid(chunk_word, tail_before),
        update_success(tail_before, tail_after, prior_view, after_view, tail_value,
            stored, Ordering::AcqRel, event),
        tail_before.hist().is_max_timestamp(tail_read.observation().stamp),
        event.load_timestamp == tail_read.observation().stamp,
        tail_before.hist().value(tail_read.observation().stamp) & RESIZING == 0,
        before_chunk_read.contains(tail_before.hist().thread_view(tail_read.observation().stamp)),
        before_chunk_read.contains(old(ledger).base()),
        chunk_word.hist().get_value(chunk_stamp) == Some(chunk),
        chunk_word.get_timestamp(before_chunk_read) matches Some(floor) ==> floor <= chunk_stamp,
    ensures
        final(ledger).valid(chunk_word, tail_after),
        final(ledger).tail() == old(ledger).tail(), final(ledger).chunk() == old(ledger).chunk(),
        final(ledger).slots() == old(ledger).slots(), final(ledger).base() == old(ledger).base(),
        final(ledger).staged().is_none(),
        final(ledger).tip() == event.load_timestamp + 1,
        final(ledger).knows(final(ledger).generation_at(final(ledger).tip())),
        final(ledger).identity(final(ledger).generation_at(final(ledger).tip())).binds(chunk),
        exists|s: nat| #![trigger final(ledger).generation_at(s)] final(ledger).knows(final(ledger).generation_at(s))
            && final(ledger).identity(final(ledger).generation_at(s)).binds(chunk),
{
    let stamp = tail_read.observation().stamp;
    ledger.sampled_generation(chunk_word, tail_before, stamp, before_chunk_read, chunk_stamp, chunk);
    let ghost before = *ledger;
    assert(ledger.tip() == stamp);
    let ghost g = ledger.generation_at(stamp);
    ledger.advance(chunk_word, tail_before, tail_after, prior_view, after_view, tail_value,
        stored, event);
    assert(before.knows(g));
    assert(ledger.knows(g));
    assert(ledger.identity(g) == before.identity(g));
    assert(before.identity(g).binds(chunk));
    assert(ledger.generation_at(ledger.tip()) == g);
}

} // verus!
