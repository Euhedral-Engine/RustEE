// verus: proven
//! Native multi-producer freeze, successor credit, and reopening.

use super::QueueWord;
use crate::queues::queue_utils::RESIZING;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    MpEpochHistory, MpQueueWords, MpTailHistory, ResizeClaim, ResizeSample, TicketEvidence,
    resize_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core_config::Config;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    exact_wrapping_credit, published_latest, represents, sees_latest,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_release, update_fail,
    update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

verus! {
broadcast use {group_view_history, resize_fields};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(previous =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires self.loc() == old(point).loc(),
        ensures
            exchange@.success_order == Ordering::Release,
            exchange@.failure_order.is_none(),
            exchange@.weak.is_none(),
            update_success(*old(point), *final(point), old(view)@, final(view)@,
                previous, wrapping_add(previous, delta), Ordering::Release, exchange@),
        opens_invariants none
        no_unwind
    )]
    fn fetch_add_release(&self, delta: i64) -> i64 {
        let (previous, _exchange) = verus_exec_expr! {
            self.0.fetch_add_wrapping(delta, Ordering::Release, Tracked(view), Tracked(point))
        };
        proof_with! { |= _exchange }
        previous
    }

    /// The observed tail write must be within one counter period of the current write.
    /// A current tail sample needs an epoch at the same exhausted logical position.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epoch_history): Tracked<&MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(sample): Ghost<ResizeSample>,
            Ghost(config): Ghost<Config>, Ghost(words): Ghost<MpQueueWords>
            -> freeze: (Tracked<Option<ResizeClaim>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == sample.tail, self.loc() == words.tail(),
            epoch.loc() == sample.epoch, epoch.loc() == words.epoch(),
            sample.ticket == current,
            current & RESIZING == 0,
            represents(current, sample.logical_tail),
            config.valid_credit_window(), !config.bounded_mode(), sample.window == config.credit_window(),
            !words.bounded(), sample.window == words.window(),
            old(progress).valid(*old(tail)), tail_read.recorded(*old(tail), old(view)@),
            tail_read.observation().ticket == current, tail_read.observation().stamp == sample.tail_stamp,
            old(progress).before_recurrence(sample.tail_stamp),
            old(progress).positions()[sample.tail_stamp] == sample.logical_tail,
            epoch_read.recorded(*epoch, old(view)@),
            epoch_read.observation().ticket == current, epoch_read.observation().stamp == sample.epoch_stamp,
            epoch_history.valid(*epoch),
            old(tail).hist().is_max_timestamp(sample.tail_stamp)
                ==> epoch_history.positions()[sample.epoch_stamp] == sample.logical_tail,
        ensures
            freeze.1@.success_order == Ordering::AcqRel,
            freeze.1@.failure_order == Some(Ordering::Relaxed),
            freeze.1@.weak == Some(false),
            final(view)@.contains(old(view)@),
            final(progress).valid(*final(tail)),
            epoch_read.recorded(*epoch, final(view)@),
            freeze.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    let claim = freeze.0@.unwrap();
                    &&& previous == current
                    &&& freeze.1@.load_timestamp == sample.tail_stamp
                    &&& old(tail).hist().is_max_timestamp(sample.tail_stamp)
                    &&& final(tail).hist().is_max_timestamp(sample.tail_stamp + 1)
                    &&& epoch_history.positions()[sample.epoch_stamp] == sample.logical_tail
                    &&& old(progress).tip() == sample.tail_stamp
                    &&& final(progress).tip() == sample.tail_stamp + 1
                    &&& final(progress).positions()
                        == old(progress).positions().insert(final(progress).tip(), sample.logical_tail + RESIZING)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, current | RESIZING, Ordering::AcqRel, freeze.1@)
                    &&& claim.sample() == sample
                    &&& claim.head() == words.head()
                    &&& claim.freeze() == freeze.1@
                    &&& claim.installed().is_none()
                    &&& claim.linked().is_none()
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& tail_read.recorded(*final(tail), final(view)@)
                    &&& update_fail(*old(tail), *final(tail), old(view)@, final(view)@,
                        other, Ordering::Relaxed, freeze.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_freeze(&self, current: i64) -> Result<i64, i64> {
        proof_decl! { let ghost event; }
        proof! { progress.observed_before_recurrence(*tail, tail_read, view@); }
        let result = {
            proof_with! { Tracked(tail), Tracked(view) => Ghost(event) }
            self.compare_exchange(
                current,
                current | RESIZING,
                Ordering::AcqRel,
                Ordering::Relaxed,
            )
        };
        proof_decl! {
            epoch.get_timestamp_monotonic(view@, old(view)@);
            let tracked claim = if result.is_ok() {
                assert(old(tail).hist().get_value(event.load_timestamp) == Some(current));
                assert(old(tail).hist().contains_timestamp(event.load_timestamp));
                progress.update_is_current(*old(tail), *tail, current | RESIZING, event);
                assert(RESIZING == 1) by (compute);
                assert(current <= i64::MAX - 1 && (current | 1) == current + 1) by (bit_vector)
                    requires current & 1 == 0;
                exact_wrapping_credit(current, current, RESIZING, sample.logical_tail, sample.logical_tail);
                assert(wrapping_add(current, RESIZING) == current | RESIZING);
                progress.append(*old(tail), *tail, current | RESIZING, event, sample.logical_tail + RESIZING);
                Some(ResizeClaim::begin(words, sample, event))
            } else {
                tail.get_timestamp_monotonic(view@, old(view)@);
                None
            };
        }
        proof_with! { |= (Tracked(claim), Ghost(event)) }
        result
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(point): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(epoch_history): Tracked<&mut MpEpochHistory>,
            Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(), self.loc() == old(claim).sample().epoch,
            old(epoch_history).valid(*old(point)), old(epoch_history).sees_install(*old(point), old(view)@),
            old(epoch_history).positions()[old(claim).sample().epoch_stamp] == old(claim).sample().logical_tail,
            old(epoch_history).positions()[old(epoch_history).tip()] <= old(claim).sample().logical_tail + window,
            old(claim).frozen(*tail, old(view)@),
            old(claim).installed().is_none(), old(claim).linked().is_none(),
            ticket == old(claim).sample().ticket, window == old(claim).sample().window,
            0 < window, represents(ticket, old(claim).sample().logical_tail),
            old(point).hist().get_value(old(claim).sample().epoch_stamp) == Some(ticket),
            old(point).get_timestamp(old(view)@) matches Some(seen) && old(claim).sample().epoch_stamp <= seen,
        ensures
            final(claim).sample() == old(claim).sample(),
            final(claim).head() == old(claim).head(),
            final(claim).freeze() == old(claim).freeze(),
            final(claim).linked().is_none(),
            final(claim).installed() == Some((write@, final(view)@)),
            final(claim).frozen(*tail, final(view)@),
            final(epoch_history).valid(*final(point)), final(epoch_history).installed() == write@.timestamp,
            final(epoch_history).tip() == write@.timestamp,
            final(epoch_history).positions() == old(epoch_history).positions().insert(
                write@.timestamp, old(claim).sample().logical_tail + window),
            sees_latest(*final(point), final(view)@, write@.timestamp),
            write@.order == Ordering::Release,
            write@.message_view.contains(old(view)@),
            old(claim).sample().epoch_stamp < write@.timestamp,
            old(epoch_history).tip() < write@.timestamp,
            represents(wrapping_add(ticket, window), old(claim).sample().logical_tail + window),
            store_release(*old(point), *final(point), old(view)@, final(view)@,
                wrapping_add(ticket, window), write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the epoch receipt with unit"
    )]
    pub(in crate::queues) fn mp_install_epoch(&self, ticket: i64, window: i64) {
        proof_decl! { let ghost before = view@; }
        let epoch = ticket.wrapping_add(window);
        let atomic = &self.0;
        let _event = verus_exec_expr! {
            atomic.store(epoch, Ordering::Release, Tracked(view), Tracked(point))
        };
        proof! {
            exact_wrapping_credit(ticket, ticket, window, claim.sample.logical_tail, claim.sample.logical_tail);
            tail.get_timestamp_monotonic(view@, before);
            epoch_history.record_install(*old(point), *point, before, view@, epoch, _event@, claim.sample.logical_tail + window);
            claim.installed = Some((_event@, view@));
        }
        proof_with! { |= _event }
        ()
    }

    #[inline(always)]
    #[verus_spec(previous =>
        with Tracked(claim): Tracked<ResizeClaim>, Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires
            self.loc() == old(tail).loc(),
            claim.frozen(*old(tail), old(view)@),
            old(progress).valid(*old(tail)),
            old(progress).positions()[claim.freeze().load_timestamp + 1] == claim.sample().logical_tail + RESIZING,
            claim.installed().is_some(), claim.linked().is_some(),
            old(view)@.contains(claim.linked().unwrap().message_view),
            claim.linked().unwrap().message_view.contains(claim.installed().unwrap().1),
            claim.sample().ticket & RESIZING == 0,
            represents(claim.sample().ticket, claim.sample().logical_tail),
        ensures
            exchange@.success_order == Ordering::Release,
            exchange@.failure_order.is_none(),
            exchange@.weak.is_none(),
            exchange@.load_timestamp == claim.freeze().load_timestamp + 1,
            previous == claim.sample().ticket | RESIZING,
            wrapping_add(previous, RESIZING) == wrapping_add(claim.sample().ticket, INCREMENT),
            wrapping_add(previous, RESIZING) & RESIZING == 0,
            represents(wrapping_add(previous, RESIZING), claim.sample().logical_tail + INCREMENT),
            exchange@.store_message_view.contains(claim.installed().unwrap().1),
            exchange@.store_message_view.contains(claim.linked().unwrap().message_view),
            update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                previous, wrapping_add(previous, RESIZING), Ordering::Release, exchange@),
            sees_latest(*final(tail), final(view)@, exchange@.load_timestamp + 1),
            final(progress).valid(*final(tail)),
            final(progress).tip() == exchange@.load_timestamp + 1,
            final(progress).positions() == old(progress).positions().insert(final(progress).tip(),
                claim.sample().logical_tail + INCREMENT),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_finish_resize(&self) -> i64 {
        proof_decl! { let ghost event; let ghost prior = *tail; let ghost before = view@; }
        let previous = {
            proof_with! { Tracked(tail), Tracked(view) => Ghost(event) }
            self.fetch_add_release(RESIZING)
        };
        proof! {
            assert(prior.hist().contains_timestamp(event.load_timestamp));
            let ticket = claim.sample.ticket;
            assert(RESIZING == 1) by (compute);
            assert(INCREMENT == 2) by (compute);
            assert(ticket <= i64::MAX - 1 && (ticket | 1) == ticket + 1) by (bit_vector)
                requires ticket & 1 == 0;
            let next = wrapping_add(ticket, 2);
            if ticket == i64::MAX - 1 {
                assert(next == i64::MIN);
                assert(next & 1 == 0) by (bit_vector) requires next == i64::MIN;
            } else {
                assert(next == ticket + 2);
                assert(next & 1 == 0) by (bit_vector) requires next == ticket + 2, ticket & 1 == 0;
            }
            assert(wrapping_add(previous, 1) == wrapping_add(ticket, 2));
            exact_wrapping_credit(ticket, ticket, INCREMENT, claim.sample.logical_tail, claim.sample.logical_tail);
            published_latest(prior, *tail, before, view@, wrapping_add(previous, RESIZING), event.load_timestamp,
                StoreData { order: Ordering::Release, timestamp: event.load_timestamp + 1, message_view: event.store_message_view });
            progress.update_is_current(prior, *tail, wrapping_add(previous, RESIZING), event);
            progress.append(prior, *tail, wrapping_add(previous, RESIZING), event, claim.sample.logical_tail + INCREMENT);
        }
        proof_with! { |= Ghost(event) }
        previous
    }
}
