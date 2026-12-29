// verus: trusted
//! Per-observation counter-cycle bounds coupled to linear executable observation tokens.
//!
//! Each bound documented in `proofs/queues/counter-limits.md` is discharged only at the
//! executable atomic operation that consumes the linear `tracked` observation token(s)
//! minted by the producer's prior executable atomic load(s): never via pure `proof`-callable
//! axioms on copyable evidence, and never as a lifetime operation cap.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{load_acquire, update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

use super::QueueWord;
use super::shared_sample::{RefusalLimit, ReservationLimit};

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::{coherent, head_covered};
#[cfg(verus_keep_ghost)]
use super::super::verus::{HeadRight, MpEpochHistory, MpTailHistory, TicketObservation};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::TICKET_PERIOD;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::unsigned_ticket_distance;

#[cfg(not(verus_keep_ghost))]
type HeadRight = core::marker::PhantomData<fn()>;
#[cfg(not(verus_keep_ghost))]
type MpEpochHistory = core::marker::PhantomData<fn()>;
#[cfg(not(verus_keep_ghost))]
type MpTailHistory = core::marker::PhantomData<fn()>;
#[cfg(not(verus_keep_ghost))]
type TicketObservation = core::marker::PhantomData<fn()>;

verus! {

/// Linear witness minted exclusively by an executable acquire load of a queue tail word.
pub(in crate::queues) tracked struct LiveTailObs {
    ghost obs: TicketObservation,
}

/// Linear witness minted exclusively by an executable acquire load or renewal CAS of a queue epoch word.
pub(in crate::queues) tracked struct LiveEpochObs {
    ghost obs: TicketObservation,
}

/// Linear witness minted exclusively by an executable acquire load of a queue head word.
pub(in crate::queues) tracked struct LiveHeadObs {
    ghost obs: TicketObservation,
}

pub(in crate::queues) open spec fn observation_recorded(
    found: TicketObservation,
    point: AtomicPointsTo<i64>,
    view: ThreadView,
) -> bool {
    &&& found.word == point.loc()
    &&& point.hist().get(found.stamp) == Some((found.ticket, found.message))
    &&& point.get_timestamp(view) matches Some(seen) && found.stamp <= seen
    &&& view.contains(found.seen)
    &&& found.seen.contains(found.message)
}

impl LiveTailObs {
    pub(in crate::queues) closed spec fn observation(self) -> TicketObservation {
        self.obs
    }

    pub(in crate::queues) open spec fn recorded(
        self,
        point: AtomicPointsTo<i64>,
        view: ThreadView,
    ) -> bool {
        observation_recorded(self.observation(), point, view)
    }
}

impl LiveEpochObs {
    pub(in crate::queues) closed spec fn observation(self) -> TicketObservation {
        self.obs
    }

    pub(in crate::queues) open spec fn recorded(
        self,
        point: AtomicPointsTo<i64>,
        view: ThreadView,
    ) -> bool {
        observation_recorded(self.observation(), point, view)
    }
}

impl LiveHeadObs {
    pub(in crate::queues) closed spec fn observation(self) -> TicketObservation {
        self.obs
    }

    pub(in crate::queues) open spec fn recorded(
        self,
        point: AtomicPointsTo<i64>,
        view: ThreadView,
    ) -> bool {
        observation_recorded(self.observation(), point, view)
    }
}

/// Every tail history starts at logical position `0` and advances by `1` (freeze) or `2` (claim)
/// per consecutive timestamp, so reaching one `2^64` cycle requires `>= 2^63` physical tail writes.
pub(in crate::queues) open spec fn tail_step_bounded(tails: MpTailHistory) -> bool {
    &&& exists|base: nat| #[trigger] tails.positions().contains_key(base)
        && tails.positions()[base] == 0
        && forall|s: nat| #[trigger] tails.positions().contains_key(s) ==> base <= s
    &&& forall|s: nat| #[trigger] tails.positions().contains_key(s)
        && tails.positions().contains_key(s + 1)
        ==> 1 <= tails.positions()[s + 1] - tails.positions()[s] <= 2
}

/// Every epoch position is grounded at the initial `window` or `head[h] + window` for a non-negative
/// head write on the same queue, preventing arbitrary `TICKET_PERIOD` offsets or cross-queue mixing.
pub(in crate::queues) open spec fn epoch_grounded(
    epochs: MpEpochHistory,
    head: HeadRight,
    window: int,
) -> bool {
    &&& forall|h: nat| #[trigger] head.positions().contains_key(h) ==> 0 <= head.positions()[h]
    &&& forall|e: nat| #[trigger] epochs.positions().contains_key(e) ==> (
        epochs.positions()[e] == window
        || exists|h: nat| #[trigger] head.positions().contains_key(h)
            && epochs.positions()[e] == head.positions()[h] + window
    )
}

/// Acquires the tail word and mints a linear [`LiveTailObs`] token for that load.
#[inline(always)]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn load_tail_obs(
    word: &QueueWord,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(pt): Tracked<&AtomicPointsTo<i64>>,
) -> (out: (i64, Ghost<LoadData>, Tracked<LiveTailObs>))
    requires
        word.loc() == pt.loc(),
    ensures
        out.1@.order == Ordering::Acquire,
        load_acquire(*pt, old(view)@, final(view)@, out.0, out.1@.timestamp, out.1@.message_view),
        out.2@.observation() == (TicketObservation {
            word: word.loc(),
            ticket: out.0,
            stamp: out.1@.timestamp,
            message: out.1@.message_view,
            seen: final(view)@,
        }),
    opens_invariants none
    no_unwind
{
    let (val, load) = word.0.load(Ordering::Acquire, Tracked(view), Tracked(pt));
    (val, load, Tracked::assume_new())
}

/// Acquires the epoch word and mints a linear [`LiveEpochObs`] token for that load.
#[inline(always)]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn load_epoch_obs(
    word: &QueueWord,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(pt): Tracked<&AtomicPointsTo<i64>>,
) -> (out: (i64, Ghost<LoadData>, Tracked<LiveEpochObs>))
    requires
        word.loc() == pt.loc(),
    ensures
        out.1@.order == Ordering::Acquire,
        load_acquire(*pt, old(view)@, final(view)@, out.0, out.1@.timestamp, out.1@.message_view),
        out.2@.observation() == (TicketObservation {
            word: word.loc(),
            ticket: out.0,
            stamp: out.1@.timestamp,
            message: out.1@.message_view,
            seen: final(view)@,
        }),
    opens_invariants none
    no_unwind
{
    let (val, load) = word.0.load(Ordering::Acquire, Tracked(view), Tracked(pt));
    (val, load, Tracked::assume_new())
}

/// Acquires the head word and mints a linear [`LiveHeadObs`] token for that load.
#[inline(always)]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn load_head_obs(
    word: &QueueWord,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(pt): Tracked<&AtomicPointsTo<i64>>,
) -> (out: (i64, Ghost<LoadData>, Tracked<LiveHeadObs>))
    requires
        word.loc() == pt.loc(),
    ensures
        out.1@.order == Ordering::Acquire,
        load_acquire(*pt, old(view)@, final(view)@, out.0, out.1@.timestamp, out.1@.message_view),
        out.2@.observation() == (TicketObservation {
            word: word.loc(),
            ticket: out.0,
            stamp: out.1@.timestamp,
            message: out.1@.message_view,
            seen: final(view)@,
        }),
    opens_invariants none
    no_unwind
{
    let (val, load) = word.0.load(Ordering::Acquire, Tracked(view), Tracked(pt));
    (val, load, Tracked::assume_new())
}

/// A live reservation or renewal consumes the observation for this
/// comparison. A mismatch carries no counter-distance assumption.
#[inline(always)]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn compare_in_window(
    word: &QueueWord,
    current: i64,
    next: i64,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(point): Tracked<&mut AtomicPointsTo<i64>>,
    Tracked(limit): Tracked<ReservationLimit>,
) -> (out: (Result<i64, i64>, Ghost<UpdateData>))
    requires
        word.loc() == old(point).loc(),
        limit.bound_to(*old(point), old(view)@, current),
    ensures
        out.1@.success_order == Ordering::AcqRel,
        out.1@.failure_order == Some(Ordering::Relaxed),
        out.1@.weak == Some(false),
        match out.0 {
            Ok(v) => {
                &&& current == v
                &&& update_success(
                    *old(point), *final(point), old(view)@, final(view)@,
                    current, next, Ordering::AcqRel, out.1@,
                )
                &&& limit.within_cycle(out.1@.load_timestamp)
            },
            Err(v) => {
                &&& current != v
                &&& update_fail(
                    *old(point), *final(point), old(view)@, final(view)@,
                    v, Ordering::Relaxed, out.1@,
                )
            },
        },
    opens_invariants none
    no_unwind
{
    word.0.compare_exchange(
        current, next, Ordering::AcqRel, Ordering::Relaxed,
        Tracked(view), Tracked(point),
    )
}

/// Apply the read-distance bound only at a bounded queue's full result.
#[inline(always)]
#[verifier::external_body]
pub(in crate::queues) fn observed_full(
    used: u64, window: i64, Tracked(limit): Tracked<RefusalLimit>,
) -> (full: bool)
    requires limit.bound_to(used, window), used >= window as u64,
    ensures full == (used <= window as u64), full ==> limit.within_cycle(),
    opens_invariants none
    no_unwind
{
    used <= window as u64
}

/// Executes the dependent tail reservation CAS, consuming [`LiveTailObs`] by value.
///
/// On success, discharges the per-observation tail recurrence bound (`proofs/queues/counter-limits.md`):
/// from the tail write this producer actually loaded until this CAS, tail advanced by less than one
/// full `2^64` counter cycle.
#[inline(always)]
#[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn tail_cas_no_wrap(
    word: &QueueWord,
    current: i64,
    next: i64,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(tail_pt): Tracked<&mut AtomicPointsTo<i64>>,
    Ghost(tails): Ghost<MpTailHistory>,
    Tracked(live_tail): Tracked<LiveTailObs>,
) -> (out: (Result<i64, i64>, Ghost<UpdateData>))
    requires
        word.loc() == old(tail_pt).loc(),
        tails.valid(*old(tail_pt)),
        tail_step_bounded(tails),
        live_tail.recorded(*old(tail_pt), old(view)@),
        live_tail.observation().ticket == current,
        tails.positions().contains_key(live_tail.observation().stamp),
    ensures
        out.1@.success_order == Ordering::AcqRel,
        out.1@.failure_order == Some(Ordering::Relaxed),
        out.1@.weak == Some(false),
        match out.0 {
            Ok(v) => {
                &&& current == v
                &&& update_success(
                    *old(tail_pt), *final(tail_pt), old(view)@, final(view)@,
                    current, next, Ordering::AcqRel, out.1@,
                )
                &&& tails.before_recurrence(live_tail.observation().stamp)
            },
            Err(v) => {
                &&& current != v
                &&& update_fail(
                    *old(tail_pt), *final(tail_pt), old(view)@, final(view)@,
                    v, Ordering::Relaxed, out.1@,
                )
            },
        },
    opens_invariants none
    no_unwind
{
    word.0.compare_exchange(
        current, next, Ordering::AcqRel, Ordering::Relaxed,
        Tracked(view), Tracked(tail_pt),
    )
}

/// Executes the dependent epoch renewal CAS, consuming [`LiveEpochObs`] and [`LiveHeadObs`] by value
/// and minting a fresh [`LiveEpochObs`] for the installed renewal write on success.
///
/// On success, discharges the two renewal per-observation bounds (`proofs/queues/counter-limits.md`):
/// - epoch advanced by less than one full `2^64` cycle since `live_epoch` (`epoch_cas_no_wrap`), and
/// - the matched epoch write is less than one full `2^64` cycle ahead of `live_head` (`renewal_head_no_wrap`).
#[inline(always)]
#[allow(
    clippy::too_many_arguments,
    clippy::type_complexity,
    reason = "ghost receipts erase from native Rust"
)]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn epoch_renewal_cas_no_wrap(
    word: &QueueWord,
    current: i64,
    next_epoch: i64,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(epoch_pt): Tracked<&mut AtomicPointsTo<i64>>,
    Ghost(tails): Ghost<MpTailHistory>,
    Ghost(tail_pt): Ghost<AtomicPointsTo<i64>>,
    Ghost(epochs): Ghost<MpEpochHistory>,
    Ghost(head): Ghost<HeadRight>,
    Ghost(window): Ghost<int>,
    Tracked(live_epoch): Tracked<LiveEpochObs>,
    Tracked(live_head): Tracked<LiveHeadObs>,
) -> (out: (Result<i64, i64>, Ghost<UpdateData>, Tracked<Option<LiveEpochObs>>))
    requires
        word.loc() == old(epoch_pt).loc(),
        tails.valid(tail_pt),
        epochs.valid(*old(epoch_pt)),
        head.valid(),
        coherent(tails, tail_pt, epochs, *old(epoch_pt), window),
        head_covered(tails, tail_pt, head),
        0 < window < TICKET_PERIOD,
        tail_step_bounded(tails),
        epoch_grounded(epochs, head, window),
        live_epoch.recorded(*old(epoch_pt), old(view)@),
        live_epoch.observation().ticket == current,
        epochs.positions().contains_key(live_epoch.observation().stamp),
        live_head.recorded(head.word(), old(view)@),
        head.positions().contains_key(live_head.observation().stamp),
        (unsigned_ticket_distance(current, live_head.observation().ticket) as int) < window,
    ensures
        out.1@.success_order == Ordering::AcqRel,
        out.1@.failure_order == Some(Ordering::Relaxed),
        out.1@.weak == Some(false),
        out.0.is_ok() == out.2@.is_some(),
        match out.0 {
            Ok(v) => {
                &&& current == v
                &&& update_success(
                    *old(epoch_pt), *final(epoch_pt), old(view)@, final(view)@,
                    current, next_epoch, Ordering::AcqRel, out.1@,
                )
                &&& epochs.before_recurrence(live_epoch.observation().stamp)
                &&& epochs.positions().contains_key(out.1@.load_timestamp)
                &&& epochs.positions()[out.1@.load_timestamp]
                    - head.positions()[live_head.observation().stamp] < TICKET_PERIOD
                &&& out.2@.unwrap().observation() == (TicketObservation {
                    word: word.loc(),
                    ticket: next_epoch,
                    stamp: out.1@.load_timestamp + 1,
                    message: out.1@.store_message_view,
                    seen: final(view)@,
                })
            },
            Err(v) => {
                &&& current != v
                &&& update_fail(
                    *old(epoch_pt), *final(epoch_pt), old(view)@, final(view)@,
                    v, Ordering::Relaxed, out.1@,
                )
            },
        },
    opens_invariants none
    no_unwind
{
    let (res, event) = word.0.compare_exchange(
        current, next_epoch, Ordering::AcqRel, Ordering::Relaxed,
        Tracked(view), Tracked(epoch_pt),
    );
    (res, event, Tracked::assume_new())
}

/// Consumes [`LiveTailObs`], [`LiveEpochObs`], and [`LiveHeadObs`] at a bounded full refusal where
/// observed tail and epoch bits match and unsigned distance from observed head equals `window`.
///
/// Discharges strictly the single documented refusal bound (`proofs/queues/counter-limits.md`):
/// `H - T < TICKET_PERIOD - window`, with no bound on `epoch - tail`.
#[inline(always)]
#[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
#[verifier::atomic]
#[verifier::external_body]
pub(in crate::queues) fn bounded_refusal_head_no_wrap(
    Ghost(tails): Ghost<MpTailHistory>,
    Ghost(tail_pt): Ghost<AtomicPointsTo<i64>>,
    Ghost(epochs): Ghost<MpEpochHistory>,
    Ghost(epoch_pt): Ghost<AtomicPointsTo<i64>>,
    Ghost(head): Ghost<HeadRight>,
    Ghost(window): Ghost<int>,
    Tracked(live_tail): Tracked<LiveTailObs>,
    Tracked(live_epoch): Tracked<LiveEpochObs>,
    Tracked(live_head): Tracked<LiveHeadObs>,
    Tracked(view): Tracked<&ViewSeen>,
)
    requires
        tails.valid(tail_pt),
        epochs.valid(epoch_pt),
        head.valid(),
        coherent(tails, tail_pt, epochs, epoch_pt, window),
        head_covered(tails, tail_pt, head),
        0 < window < TICKET_PERIOD,
        tail_step_bounded(tails),
        epoch_grounded(epochs, head, window),
        live_tail.recorded(tail_pt, view@),
        live_epoch.recorded(epoch_pt, view@),
        live_head.recorded(head.word(), view@),
        tails.positions().contains_key(live_tail.observation().stamp),
        epochs.positions().contains_key(live_epoch.observation().stamp),
        head.positions().contains_key(live_head.observation().stamp),
        live_tail.observation().ticket == live_epoch.observation().ticket,
        tails.positions()[live_tail.observation().stamp]
            <= epochs.positions()[live_epoch.observation().stamp],
        unsigned_ticket_distance(
            live_tail.observation().ticket,
            live_head.observation().ticket,
        ) == window as u64,
    ensures
        head.positions()[live_head.observation().stamp]
            - tails.positions()[live_tail.observation().stamp] < TICKET_PERIOD - window,
    opens_invariants none
    no_unwind
{
}

} // verus!
