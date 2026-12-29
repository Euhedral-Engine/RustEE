// verus: proven
//! A head write never passes a tail write, so a producer's head sample is not above the epoch
//! position it read.
//!
//! A consumer publishes a head only after it has acquired the release store of every slot
//! below it, and that store follows the producer's tail write that granted the place. The
//! consumer side states this as `head_covered`: the message view of each head write contains
//! the view of an unfrozen tail write whose logical position is at least the head's. The consumer
//! discharges the append premise of `head_append_keeps` when it publishes a head.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, load_timestamp_in_view, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

use super::coherence::{
    coherent, coherent_epoch_even, coherent_tail_even, coherent_tail_sees_install,
    epoch_value_fixes_position_from, first_install, gap_before, install_stamp,
    latest_install_sees_all, renewal_sees_install, seen_by, tail_write_credit,
};
use super::{MpEpochHistory, MpTailHistory, ResizeClaim};
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::verus::HeadRight;
use crate::queues::sp_access::verus::TicketEvidence;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use crate::queues::verus::ticket_period::{
    exact_observed_head_distance, same_position_before_recurrence, unsigned_ticket_distance,
};

verus! {

broadcast use group_view_history;

/// Every head write's message view contains the view of an unfrozen tail write at or above its
/// position.
pub(in crate::queues) closed spec fn head_covered(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight,
) -> bool {
    forall |h: nat| #![trigger head.positions().contains_key(h)]
        head.positions().contains_key(h) ==> exists |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= tails.positions()[t]
            && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t))
}

/// A head write is less than one period below the latest epoch position, as seen from a view
/// floor: the oldest head write the view can still load is within a period of the epoch tip.
pub(in crate::queues) closed spec fn head_no_wrap(
    epochs: MpEpochHistory, head: HeadRight, view: ThreadView,
) -> bool {
    exists |oldest: nat| #![trigger head.positions()[oldest]]
        head.positions().contains_key(oldest)
        && epochs.positions()[epochs.tip()] - head.positions()[oldest] < TICKET_PERIOD
        && match head.word().get_timestamp(view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        }
}

/// A head with one write that a tail write covers.
pub(in crate::queues) proof fn head_covered_initial(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, first: nat, covering: nat,
)
    requires
        tails.valid(tail), head.valid(),
        head.positions().dom() == set![first],
        tails.positions().contains_key(covering), tail.hist().value(covering) & RESIZING == 0,
        head.positions()[first] <= tails.positions()[covering],
        head.word().hist().thread_view(first).contains(tail.hist().thread_view(covering)),
    ensures head_covered(tails, tail, head),
{
    assert forall |h: nat| #![trigger head.positions()[h]]
        head.positions().contains_key(h) implies exists |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= tails.positions()[t]
            && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t))
    by {
        assert(h == first);
    };
}

/// A head write whose storing view contains the view of a tail write at or above it keeps the
/// heads covered.
pub(in crate::queues) proof fn head_append_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, after: HeadRight,
    stored: i64, write: nat, message: ThreadView, covering: nat,
)
    requires
        head_covered(tails, tail, head),
        store_insert_history(head.word(), after.word(), stored, write, message),
        after.positions().dom() == head.positions().dom().insert(write),
        forall |h: nat| head.positions().contains_key(h) ==> #[trigger] after.positions()[h] == head.positions()[h],
        tails.positions().contains_key(covering), tail.hist().value(covering) & RESIZING == 0,
        after.positions()[write] <= tails.positions()[covering],
        message.contains(tail.hist().thread_view(covering)),
    ensures head_covered(tails, tail, after),
{
    assert forall |h: nat| #![trigger after.positions()[h]]
        after.positions().contains_key(h) implies exists |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && after.positions()[h] <= tails.positions()[t]
            && after.word().hist().thread_view(h).contains(tail.hist().thread_view(t))
    by {
        if h == write {
            assert(after.word().hist().thread_view(write) == message);
        } else {
            assert(head.positions().contains_key(h));
            let t = choose |t: nat| #![trigger tails.positions()[t]]
                tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
                && head.positions()[h] <= tails.positions()[t]
                && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t));
            assert(after.word().hist().thread_view(h) == head.word().hist().thread_view(h));
        }
    };
}

/// A later view keeps the head premise.
pub(in crate::queues) proof fn head_no_wrap_later(
    epochs: MpEpochHistory, head: HeadRight, before: ThreadView, after: ThreadView,
)
    requires head_no_wrap(epochs, head, before), after.contains(before),
    ensures head_no_wrap(epochs, head, after),
{
    head.word().get_timestamp_monotonic(after, before);
    let oldest = choose |oldest: nat| #![trigger head.positions()[oldest]]
        head.positions().contains_key(oldest)
        && epochs.positions()[epochs.tip()] - head.positions()[oldest] < TICKET_PERIOD
        && match head.word().get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(head.positions().contains_key(oldest));
}

/// An epoch tip at the same position keeps the head premise.
pub(in crate::queues) proof fn head_no_wrap_same_position(
    epochs: MpEpochHistory, after_epochs: MpEpochHistory, head: HeadRight, view: ThreadView,
)
    requires
        head_no_wrap(epochs, head, view),
        after_epochs.positions()[after_epochs.tip()] == epochs.positions()[epochs.tip()],
    ensures head_no_wrap(after_epochs, head, view),
{
    let oldest = choose |oldest: nat| #![trigger head.positions()[oldest]]
        head.positions().contains_key(oldest)
        && epochs.positions()[epochs.tip()] - head.positions()[oldest] < TICKET_PERIOD
        && match head.word().get_timestamp(view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(head.positions().contains_key(oldest));
}

/// A renewal sits one window above the sampled head, which the view has recorded.
pub(in crate::queues) proof fn head_no_wrap_renewed(
    after_epochs: MpEpochHistory, head: HeadRight, view: ThreadView, head_read: TicketEvidence,
    window: int,
)
    requires
        head.valid(), head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
        0 < window < TICKET_PERIOD,
        after_epochs.positions()[after_epochs.tip()]
            == head.positions()[head_read.observation().stamp] + window,
    ensures head_no_wrap(after_epochs, head, view),
{
    let stamp = head_read.observation().stamp;
    assert(head.positions().contains_key(stamp));
}

/// An epoch tip less than one period above a recorded head write keeps the head premise.
pub(in crate::queues) proof fn head_no_wrap_installed(
    after_epochs: MpEpochHistory, head: HeadRight, view: ThreadView, head_read: TicketEvidence,
)
    requires
        head.valid(), head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
        after_epochs.positions()[after_epochs.tip()]
            - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
    ensures head_no_wrap(after_epochs, head, view),
{
    let stamp = head_read.observation().stamp;
    assert(head.positions().contains_key(stamp));
}

/// A view that has seen the first head write, under an epoch less than one period above it.
pub(in crate::queues) proof fn head_no_wrap_initial(
    epochs: MpEpochHistory, head: HeadRight, view: ThreadView, first: nat,
)
    requires
        head.valid(), head.positions().contains_key(first),
        epochs.positions().contains_key(epochs.tip()),
        epochs.positions()[epochs.tip()] - head.positions()[first] < TICKET_PERIOD,
        head.word().get_timestamp(view) matches Some(floor) && first <= floor,
    ensures head_no_wrap(epochs, head, view),
{
}

/// The tail write covering one recorded head write.
pub(in crate::queues) proof fn head_covered_at(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, h: nat,
)
    requires head_covered(tails, tail, head), head.positions().contains_key(h),
    ensures
        exists |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= tails.positions()[t]
            && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t)),
{
}

/// A tail write leaves the heads covered.
pub(in crate::queues) proof fn head_covered_after_tail_write(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, after_tails: MpTailHistory,
    after: AtomicPointsTo<i64>, head: HeadRight, stored: i64, write: nat, message: ThreadView,
    position: int,
)
    requires
        tails.valid(tail), head_covered(tails, tail, head),
        store_insert_history(tail, after, stored, write, message),
        after_tails.positions() == tails.positions().insert(write, position),
    ensures head_covered(after_tails, after, head),
{
    assert forall |h: nat| #![trigger head.positions()[h]]
        head.positions().contains_key(h) implies exists |t: nat| #![trigger after_tails.positions()[t]]
            after_tails.positions().contains_key(t) && after.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= after_tails.positions()[t]
            && head.word().hist().thread_view(h).contains(after.hist().thread_view(t))
    by {
        assert(head.positions().contains_key(h));
        head_covered_at(tails, tail, head, h);
        let t = choose |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= tails.positions()[t]
            && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t));
        tails.positions_cover(tail);
        assert(tail.hist().contains_timestamp(t));
        assert(!tail.hist().contains_timestamp(write));
        assert(t != write);
        assert(after.hist().value(t) == tail.hist().value(t));
        assert(after_tails.positions().contains_key(t));
        assert(after.hist().thread_view(t) == tail.hist().thread_view(t));
        assert(after_tails.positions()[t] == tails.positions()[t]);
        assert(after.hist().value(t) & RESIZING == 0);
        assert(head.word().hist().thread_view(h).contains(after.hist().thread_view(t)));
        assert(after_tails.positions().contains_key(t) && after.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= after_tails.positions()[t]
            && head.word().hist().thread_view(h).contains(after.hist().thread_view(t)));
    };
}

/// A head stamp loaded from a view that has not wrapped is within one period of the epoch tip.
pub(in crate::queues) proof fn head_load_bound(
    epochs: MpEpochHistory, head: HeadRight, before: ThreadView, after: ThreadView, stamp: nat,
)
    requires
        head.valid(), head.word().hist().contains_timestamp(stamp),
        head_no_wrap(epochs, head, before), load_timestamp_in_view(head.word(), before, after, stamp),
    ensures
        head.positions().contains_key(stamp),
        epochs.positions()[epochs.tip()] - head.positions()[stamp] < TICKET_PERIOD,
{
    let oldest = choose |oldest: nat| #![trigger head.positions()[oldest]]
        head.positions().contains_key(oldest)
        && epochs.positions()[epochs.tip()] - head.positions()[oldest] < TICKET_PERIOD
        && match head.word().get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(oldest <= stamp);
    assert(head.positions().contains_key(stamp));
    if oldest < stamp {
        assert(head.positions()[oldest] <= head.positions()[stamp]);
    }
}

/// The unfrozen tail write that covers a sampled head, with its view inside the view that
/// loaded the head.
pub(in crate::queues) proof fn covering_in_view(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, view: ThreadView,
    head_read: TicketEvidence,
) -> (covering: nat)
    requires
        head_covered(tails, tail, head),
        head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
    ensures
        tails.positions().contains_key(covering), tail.hist().value(covering) & RESIZING == 0,
        head.positions()[head_read.observation().stamp] <= tails.positions()[covering],
        view.contains(tail.hist().thread_view(covering)),
{
    let stamp = head_read.observation().stamp;
    let covering = choose |t: nat| #![trigger tails.positions()[t]]
        tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
        && head.positions()[stamp] <= tails.positions()[t]
        && head.word().hist().thread_view(stamp).contains(tail.hist().thread_view(t));
    let message = head_read.observation().message;
    assert(head.word().hist().thread_view(stamp) == message);
    ThreadView::contains_trans(view, head_read.observation().seen, message);
    ThreadView::contains_trans(view, message, tail.hist().thread_view(covering));
    covering
}

/// The premise of an epoch renewal about the logical distance to the sampled head.
///
/// The head write is covered by an unfrozen tail write, which has seen an epoch write at or
/// above its position. The renewer loaded the head, so it has seen that epoch write too: the
/// epoch write it renews is at or above it, and so at or above the head. It is also within
/// one period of the sampled head, because the latest epoch position is.
pub(in crate::queues) proof fn renewal_distance(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, current: i64, epoch_stamp: nat,
    head_read: TicketEvidence, later: ThreadView,
)
    requires
        tails.valid(tail), epochs.valid(epoch), head.valid(),
        coherent(tails, tail, epochs, epoch, window), head_covered(tails, tail, head),
        head_read.recorded(head.word(), later),
        epoch.hist().get_value(epoch_stamp) == Some(current),
        epochs.before_recurrence(epoch_stamp),
        epoch.get_timestamp(later) matches Some(floor) && epoch_stamp <= floor,
        head.positions().contains_key(head_read.observation().stamp),
        epochs.positions()[epochs.tip()] - head.positions()[head_read.observation().stamp]
            < TICKET_PERIOD,
    ensures
        forall |read: nat| #[trigger] epoch.hist().get_value(read) == Some(current)
            && (epoch.get_timestamp(later) matches Some(floor) && floor <= read)
            && !epoch.hist().contains_timestamp(read + 1)
            ==> 0 <= epochs.positions()[epoch_stamp] - head.positions()[head_read.observation().stamp]
                < TICKET_PERIOD,
{
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    let head_stamp = head_read.observation().stamp;
    assert forall |read: nat| #[trigger] epoch.hist().get_value(read) == Some(current)
        && (epoch.get_timestamp(later) matches Some(floor) && floor <= read)
        && !epoch.hist().contains_timestamp(read + 1)
        implies 0 <= epochs.positions()[epoch_stamp] - head.positions()[head_stamp]
            < TICKET_PERIOD by {
        assert(epoch.hist().contains_timestamp(read));
        let covering = covering_in_view(tails, tail, head, later, head_read);
        assert(tails.positions().contains_key(covering));
        assert(tail.hist().value(covering) & RESIZING == 0);
        let credit = tail_write_credit(tails, tail, epochs, epoch, window, covering);
        epoch.get_timestamp_monotonic(later, tail.hist().thread_view(covering));
        assert(tails.positions().contains_key(covering));
        assert(seen_by(epoch, later, credit));
        assert(credit <= read);
        assert(epochs.positions().contains_key(read));
        if credit < read {
            assert(epochs.positions()[credit] <= epochs.positions()[read]);
        }
        epoch_value_fixes_position_from(epochs, epoch, current, epoch_stamp, read);
        assert(epoch.hist().contains_timestamp(epoch_stamp));
        assert(epoch_stamp <= epochs.tip());
        if epoch_stamp < epochs.tip() {
            assert(epochs.positions()[epoch_stamp] <= epochs.positions()[epochs.tip()]);
        }
    };
}

/// A renewal sampled from a covered head fits above every later epoch write.
///
/// A delayed renewal can only write into a free place that sits below an install. The tail
/// write that covers the head is above the logical tail of that install, or the head is at or
/// below it. In the first case the renewer has seen the install, so it cannot write below it;
/// in the second the renewal position is at or below the install position.
pub(in crate::queues) proof fn renewal_fits_from_head(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView,
    head_read: TicketEvidence, expected: i64,
)
    requires
        tails.valid(tail), epochs.valid(epoch), head.valid(),
        coherent(tails, tail, epochs, epoch, window), head_covered(tails, tail, head),
        head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
        0 < window,
    ensures
        epochs.renewal_fits(epoch, view, expected,
            head.positions()[head_read.observation().stamp] + window),
{
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    let head_stamp = head_read.observation().stamp;
    let position = head.positions()[head_stamp] + window;
    assert forall |read: nat, later: nat|
        #![trigger epoch.hist().get_value(read), epochs.positions()[later]]
        epoch.hist().get_value(read) == Some(expected)
        && (epoch.get_timestamp(view) matches Some(floor) && floor <= read)
        && !epoch.hist().contains_timestamp(read + 1)
        && read < later && epochs.positions().contains_key(later)
        implies position <= epochs.positions()[later]
    by {
        assert(epoch.hist().contains_timestamp(read));
        let install = renewal_sees_install(tails, tail, epochs, epoch, window, read, later);
        if install < later {
            assert(epochs.positions()[install] <= epochs.positions()[later]);
        }
        let covering = covering_in_view(tails, tail, head, view, head_read);
        if head.positions()[head_stamp] > epochs.positions()[install] - window {
            epoch.get_timestamp_monotonic(view, tail.hist().thread_view(covering));
            assert(seen_by(epoch, tail.hist().thread_view(covering), install));
            assert(false);
        }
    };
}

/// An unchanged-position head Release store preserves `head_covered` by inheriting the prior
/// head tip's covering unfrozen tail write.
pub(in crate::queues) proof fn head_append_keeps_same_position(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, after: HeadRight,
    stored: i64, write: nat, message: ThreadView,
)
    requires
        head.valid(),
        head_covered(tails, tail, head),
        store_insert_history(head.word(), after.word(), stored, write, message),
        after.positions().dom() == head.positions().dom().insert(write),
        forall |h: nat| head.positions().contains_key(h) ==> #[trigger] after.positions()[h] == head.positions()[h],
        after.positions()[write] == head.positions()[head.tip()],
        message.contains(head.word().hist().thread_view(head.tip())),
    ensures head_covered(tails, tail, after),
{
    assert(head.word().hist().contains_timestamp(head.tip()));
    assert(head.positions().contains_key(head.tip()));
    head_covered_at(tails, tail, head, head.tip());
    let covering = choose |t: nat| #![trigger tails.positions()[t]]
        tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
        && head.positions()[head.tip()] <= tails.positions()[t]
        && head.word().hist().thread_view(head.tip()).contains(tail.hist().thread_view(t));
    ThreadView::contains_trans(message, head.word().hist().thread_view(head.tip()), tail.hist().thread_view(covering));
    head_append_keeps(tails, tail, head, after, stored, write, message, covering);
}

/// A consumer head Release store after acquiring a published `FULL` slot preserves `head_covered`:
/// the `FULL` Release message view carries the unfrozen tail claim write `t_claim` that granted the
/// slot, so the consumer's head store view transitively contains `tail.hist().thread_view(t_claim)`.
pub(in crate::queues) proof fn head_append_keeps_from_full(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, after: HeadRight,
    stored: i64, write: nat, message: ThreadView, full_message_view: ThreadView, t_claim: nat,
)
    requires
        head_covered(tails, tail, head),
        store_insert_history(head.word(), after.word(), stored, write, message),
        after.positions().dom() == head.positions().dom().insert(write),
        forall |h: nat| head.positions().contains_key(h) ==> #[trigger] after.positions()[h] == head.positions()[h],
        tails.positions().contains_key(t_claim),
        tail.hist().value(t_claim) & RESIZING == 0,
        after.positions()[write] <= tails.positions()[t_claim],
        message.contains(full_message_view),
        full_message_view.contains(tail.hist().thread_view(t_claim)),
    ensures head_covered(tails, tail, after),
{
    ThreadView::contains_trans(message, full_message_view, tail.hist().thread_view(t_claim));
    head_append_keeps(tails, tail, head, after, stored, write, message, t_claim);
}

/// A consumer boundary head Release store at chunk-crossing position `L` preserves `head_covered`
/// even before the resizer runs `mp_finish_won` / `mp_finish_shared`: the `LINK` Release message
/// view carries the freeze CAS's `store_message_view`, which (by AcqRel freeze) contains the
/// pre-freeze unfrozen tail write at `t_unfrozen = claim.freeze().load_timestamp` with position `L`.
pub(in crate::queues) proof fn head_append_keeps_from_link(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, head: HeadRight, after: HeadRight,
    stored: i64, write: nat, message: ThreadView, link_message_view: ThreadView, claim: ResizeClaim,
)
    requires
        head_covered(tails, tail, head),
        store_insert_history(head.word(), after.word(), stored, write, message),
        after.positions().dom() == head.positions().dom().insert(write),
        forall |h: nat| head.positions().contains_key(h) ==> #[trigger] after.positions()[h] == head.positions()[h],
        after.positions()[write] <= claim.sample().logical_tail,
        tails.positions().contains_key(claim.freeze().load_timestamp),
        tails.positions()[claim.freeze().load_timestamp] == claim.sample().logical_tail,
        tail.hist().value(claim.freeze().load_timestamp) & RESIZING == 0,
        claim.freeze().store_message_view.contains(tail.hist().thread_view(claim.freeze().load_timestamp)),
        link_message_view.contains(claim.freeze().store_message_view),
        message.contains(link_message_view),
    ensures head_covered(tails, tail, after),
{
    let t_unfrozen = claim.freeze().load_timestamp;
    ThreadView::contains_trans(message, link_message_view, claim.freeze().store_message_view);
    ThreadView::contains_trans(message, claim.freeze().store_message_view, tail.hist().thread_view(t_unfrozen));
    head_append_keeps(tails, tail, head, after, stored, write, message, t_unfrozen);
}

/// View `view` carries unfrozen tail write `t`, an authorizing epoch credit at or above `t`,
/// and every epoch install whose logical tail sits strictly below `t`.
/// Satisfied both when `view.contains(tail.hist().thread_view(t))` (AcqRel claims / frozen LINK)
/// and directly by the Release-reopen thread view of `commit_finish`.
pub(in crate::queues) closed spec fn view_covers_tail(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
) -> bool {
    &&& tails.positions().contains_key(t)
    &&& tail.hist().value(t) & RESIZING == 0
    &&& seen_by(tail, view, t)
    &&& exists |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, view, c)
    &&& forall |e: nat| #[trigger] epochs.positions().contains_key(e)
        && (first_install(epochs, e)
            || (install_stamp(epochs, e) && tails.positions()[t] > epochs.positions()[e] - window + 1))
        ==> seen_by(epoch, view, e)
}

/// Live-invariant head coverage: every head write's message view covers an unfrozen tail write
/// at or above its position in the sense of `view_covers_tail`.
pub(in crate::queues) closed spec fn head_covered_live(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight,
) -> bool {
    forall |h: nat| #![trigger head.positions().contains_key(h)]
        head.positions().contains_key(h) ==> exists |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t)
}

pub(in crate::queues) proof fn view_covers_tail_seen(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
)
    requires view_covers_tail(tails, tail, epochs, epoch, window, view, t),
    ensures
        tails.positions().contains_key(t),
        tail.hist().value(t) & RESIZING == 0,
        seen_by(tail, view, t),
{}

pub(in crate::queues) proof fn view_covers_tail_credit(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
) -> (credit: nat)
    requires view_covers_tail(tails, tail, epochs, epoch, window, view, t),
    ensures
        epochs.positions().contains_key(credit),
        tails.positions()[t] <= epochs.positions()[credit],
        seen_by(epoch, view, credit),
{
    choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, view, c)
}

pub(in crate::queues) proof fn view_covers_tail_monotonic(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, v1: ThreadView, v2: ThreadView, t: nat,
)
    requires
        view_covers_tail(tails, tail, epochs, epoch, window, v1, t),
        v2.contains(v1),
    ensures
        view_covers_tail(tails, tail, epochs, epoch, window, v2, t),
{
    tail.get_timestamp_monotonic(v2, v1);
    epoch.get_timestamp_monotonic(v2, v1);
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, v1, c);
    assert(seen_by(epoch, v2, c));
}

pub(in crate::queues) proof fn view_covers_tail_from_message(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
)
    requires
        tails.valid(tail), epochs.valid(epoch),
        coherent(tails, tail, epochs, epoch, window),
        tails.positions().contains_key(t),
        tail.hist().value(t) & RESIZING == 0,
        seen_by(tail, tail.hist().thread_view(t), t),
        view.contains(tail.hist().thread_view(t)),
    ensures
        view_covers_tail(tails, tail, epochs, epoch, window, view, t),
{
    let msg = tail.hist().thread_view(t);
    tail.get_timestamp_monotonic(view, msg);
    epoch.get_timestamp_monotonic(view, msg);
    let c = tail_write_credit(tails, tail, epochs, epoch, window, t);
    assert(seen_by(epoch, view, c));
    assert forall |e: nat| #[trigger] epochs.positions().contains_key(e)
        && (first_install(epochs, e)
            || (install_stamp(epochs, e) && tails.positions()[t] > epochs.positions()[e] - window + 1))
        implies seen_by(epoch, view, e) by {
        coherent_tail_sees_install(tails, tail, epochs, epoch, window, t, e);
        assert(seen_by(epoch, msg, e));
    };
}

pub(in crate::queues) proof fn view_covers_tail_from_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat, credit: nat,
)
    requires
        epochs.valid(epoch),
        tails.positions().contains_key(t),
        tail.hist().value(t) & RESIZING == 0,
        seen_by(tail, view, t),
        epochs.positions().contains_key(credit),
        epochs.installed() <= credit,
        tails.positions()[t] <= epochs.positions()[credit],
        seen_by(epoch, view, credit),
    ensures
        view_covers_tail(tails, tail, epochs, epoch, window, view, t),
{
    latest_install_sees_all(epochs, epoch, view, credit);
    assert(seen_by(epoch, view, credit));
}

pub(in crate::queues) proof fn view_covers_tail_after_tail_write(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    after_tails: MpTailHistory, after_tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        tails.valid(tail),
        view_covers_tail(tails, tail, epochs, epoch, window, view, t),
        store_insert_history(tail, after_tail, stored, write, message),
        after_tails.positions() == tails.positions().insert(write, position),
    ensures
        view_covers_tail(after_tails, after_tail, epochs, epoch, window, view, t),
{
    tails.positions_cover(tail);
    assert(tail.hist().contains_timestamp(t));
    assert(t != write);
    after_tail.get_timestamp_loc(tail, view);
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, view, c);
    assert(after_tails.positions()[t] <= epochs.positions()[c]);
}

pub(in crate::queues) proof fn view_covers_tail_after_epoch_renew(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    after_epochs: MpEpochHistory, after_epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
    stored: i64, load_stamp: nat, message: ThreadView, position: int,
)
    requires
        epochs.valid(epoch),
        view_covers_tail(tails, tail, epochs, epoch, window, view, t),
        epochs.positions().contains_key(load_stamp),
        store_insert_history(epoch, after_epoch, stored, load_stamp + 1, message),
        after_epochs.installed() == epochs.installed(),
        after_epochs.positions() == epochs.positions().insert(load_stamp + 1, position),
    ensures
        view_covers_tail(tails, tail, after_epochs, after_epoch, window, view, t),
{
    epochs.positions_cover(epoch);
    let write = load_stamp + 1;
    after_epoch.get_timestamp_loc(epoch, view);
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, view, c);
    assert(epoch.hist().contains_timestamp(c));
    assert(c != write);
    assert(after_epochs.positions().contains_key(c) && after_epochs.positions()[c] == epochs.positions()[c]);
    assert(seen_by(after_epoch, view, c));
    assert forall |e: nat| #[trigger] after_epochs.positions().contains_key(e)
        && (first_install(after_epochs, e)
            || (install_stamp(after_epochs, e) && tails.positions()[t] > after_epochs.positions()[e] - window + 1))
        implies seen_by(after_epoch, view, e) by {
        assert(e != write) by {
            if e == write {
                assert(after_epochs.positions().contains_key(load_stamp));
                assert(!first_install(after_epochs, write));
                assert(!gap_before(after_epochs, write));
                assert(epochs.installed() != write);
            }
        };
        assert(epochs.positions().contains_key(e));
        assert(after_epochs.positions()[e] == epochs.positions()[e]);
        if first_install(after_epochs, e) {
            assert(first_install(epochs, e)) by {
                assert forall |x: nat| #[trigger] epochs.positions().contains_key(x) implies e <= x by {
                    assert(after_epochs.positions().contains_key(x));
                };
            };
        } else {
            assert(install_stamp(epochs, e)) by {
                if e != epochs.installed() {
                    assert(gap_before(after_epochs, e));
                    assert(gap_before(epochs, e));
                }
            };
        }
        assert(seen_by(epoch, view, e));
    };
}

pub(in crate::queues) proof fn view_covers_tail_after_epoch_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    after_epochs: MpEpochHistory, after_epoch: AtomicPointsTo<i64>,
    window: int, view: ThreadView, t: nat,
    stored: i64, write: nat, message: ThreadView, frozen_tail: int,
)
    requires
        tails.valid(tail), epochs.valid(epoch),
        view_covers_tail(tails, tail, epochs, epoch, window, view, t),
        tail.hist().value(tails.tip()) & RESIZING != 0,
        tails.positions()[tails.tip()] == frozen_tail + 1,
        store_insert_history(epoch, after_epoch, stored, write, message),
        epochs.tip() < write,
        after_epochs.installed() == write,
        after_epochs.positions() == epochs.positions().insert(write, frozen_tail + window),
    ensures
        view_covers_tail(tails, tail, after_epochs, after_epoch, window, view, t),
{
    tails.positions_cover(tail);
    epochs.positions_cover(epoch);
    after_epoch.get_timestamp_loc(epoch, view);
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[t] <= epochs.positions()[c]
        && seen_by(epoch, view, c);
    assert(epoch.hist().contains_timestamp(c));
    assert(c != write);
    assert(after_epochs.positions().contains_key(c) && after_epochs.positions()[c] == epochs.positions()[c]);
    assert(seen_by(after_epoch, view, c));
    assert(tail.hist().contains_timestamp(t));
    assert(t < tails.tip());
    assert(tails.positions()[t] < frozen_tail + 1);
    assert forall |e: nat| #[trigger] after_epochs.positions().contains_key(e)
        && (first_install(after_epochs, e)
            || (install_stamp(after_epochs, e) && tails.positions()[t] > after_epochs.positions()[e] - window + 1))
        implies seen_by(after_epoch, view, e) by {
        assert(e != write) by {
            if e == write {
                assert(epochs.positions().contains_key(epochs.tip()));
                assert(after_epochs.positions().contains_key(epochs.tip()));
                assert(!first_install(after_epochs, write));
                assert(after_epochs.positions()[write] - window + 1 == frozen_tail + 1);
            }
        };
        assert(epochs.positions().contains_key(e));
        assert(after_epochs.positions()[e] == epochs.positions()[e]);
        if first_install(after_epochs, e) {
            assert(first_install(epochs, e)) by {
                assert forall |x: nat| #[trigger] epochs.positions().contains_key(x) implies e <= x by {
                    assert(after_epochs.positions().contains_key(x));
                };
            };
        } else {
            assert(gap_before(after_epochs, e));
            assert(gap_before(epochs, e));
            assert(install_stamp(epochs, e));
        }
        assert(seen_by(epoch, view, e));
    };
}

pub(in crate::queues) proof fn head_covered_live_from_covered(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight,
)
    requires
        tails.valid(tail), epochs.valid(epoch), head.valid(),
        coherent(tails, tail, epochs, epoch, window),
        head_covered(tails, tail, head),
        forall |s: nat| #[trigger] tails.positions().contains_key(s) ==> seen_by(tail, tail.hist().thread_view(s), s),
    ensures
        head_covered_live(tails, tail, epochs, epoch, window, head),
{
    assert forall |h: nat| #[trigger] head.positions().contains_key(h) implies
        exists |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t) by {
        head_covered_at(tails, tail, head, h);
        let t = choose |t: nat| #![trigger tails.positions()[t]]
            tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
            && head.positions()[h] <= tails.positions()[t]
            && head.word().hist().thread_view(h).contains(tail.hist().thread_view(t));
        view_covers_tail_from_message(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t);
    };
}

pub(in crate::queues) proof fn head_covered_live_at(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight, h: nat,
)
    requires
        head_covered_live(tails, tail, epochs, epoch, window, head),
        head.positions().contains_key(h),
    ensures
        exists |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t),
{}

pub(in crate::queues) proof fn head_covered_live_after_tail_write(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    after_tails: MpTailHistory, after_tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        tails.valid(tail),
        head_covered_live(tails, tail, epochs, epoch, window, head),
        store_insert_history(tail, after_tail, stored, write, message),
        after_tails.positions() == tails.positions().insert(write, position),
    ensures
        head_covered_live(after_tails, after_tail, epochs, epoch, window, head),
{
    assert forall |h: nat| #[trigger] head.positions().contains_key(h) implies
        exists |t: nat| #![trigger after_tails.positions()[t]]
            head.positions()[h] <= after_tails.positions()[t]
            && view_covers_tail(after_tails, after_tail, epochs, epoch, window, head.word().hist().thread_view(h), t) by {
        tails.positions_cover(tail);
        head_covered_live_at(tails, tail, epochs, epoch, window, head, h);
        let t = choose |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t);
        view_covers_tail_after_tail_write(
            tails, tail, after_tails, after_tail, epochs, epoch, window,
            head.word().hist().thread_view(h), t, stored, write, message, position,
        );
        assert(t != write);
        assert(after_tails.positions()[t] == tails.positions()[t]);
    };
}

pub(in crate::queues) proof fn head_covered_live_after_epoch_renew(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    after_epochs: MpEpochHistory, after_epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight,
    stored: i64, load_stamp: nat, message: ThreadView, position: int,
)
    requires
        epochs.valid(epoch),
        head_covered_live(tails, tail, epochs, epoch, window, head),
        epochs.positions().contains_key(load_stamp),
        store_insert_history(epoch, after_epoch, stored, load_stamp + 1, message),
        after_epochs.installed() == epochs.installed(),
        after_epochs.positions() == epochs.positions().insert(load_stamp + 1, position),
    ensures
        head_covered_live(tails, tail, after_epochs, after_epoch, window, head),
{
    assert forall |h: nat| #[trigger] head.positions().contains_key(h) implies
        exists |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, after_epochs, after_epoch, window, head.word().hist().thread_view(h), t) by {
        head_covered_live_at(tails, tail, epochs, epoch, window, head, h);
        let t = choose |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t);
        view_covers_tail_after_epoch_renew(
            tails, tail, epochs, epoch, after_epochs, after_epoch, window,
            head.word().hist().thread_view(h), t, stored, load_stamp, message, position,
        );
    };
}

pub(in crate::queues) proof fn head_covered_live_after_epoch_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    after_epochs: MpEpochHistory, after_epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight,
    stored: i64, write: nat, message: ThreadView, frozen_tail: int,
)
    requires
        tails.valid(tail), epochs.valid(epoch),
        head_covered_live(tails, tail, epochs, epoch, window, head),
        tail.hist().value(tails.tip()) & RESIZING != 0,
        tails.positions()[tails.tip()] == frozen_tail + 1,
        store_insert_history(epoch, after_epoch, stored, write, message),
        epochs.tip() < write,
        after_epochs.installed() == write,
        after_epochs.positions() == epochs.positions().insert(write, frozen_tail + window),
    ensures
        head_covered_live(tails, tail, after_epochs, after_epoch, window, head),
{
    assert forall |h: nat| #[trigger] head.positions().contains_key(h) implies
        exists |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, after_epochs, after_epoch, window, head.word().hist().thread_view(h), t) by {
        head_covered_live_at(tails, tail, epochs, epoch, window, head, h);
        let t = choose |t: nat| #![trigger tails.positions()[t]]
            head.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t);
        view_covers_tail_after_epoch_install(
            tails, tail, epochs, epoch, after_epochs, after_epoch, window,
            head.word().hist().thread_view(h), t, stored, write, message, frozen_tail,
        );
    };
}

pub(in crate::queues) proof fn head_live_append_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight, after: HeadRight,
    stored: i64, write: nat, message: ThreadView, covering: nat,
)
    requires
        head_covered_live(tails, tail, epochs, epoch, window, head),
        store_insert_history(head.word(), after.word(), stored, write, message),
        after.positions().dom() == head.positions().dom().insert(write),
        forall |h: nat| head.positions().contains_key(h) ==> #[trigger] after.positions()[h] == head.positions()[h],
        after.positions()[write] <= tails.positions()[covering],
        view_covers_tail(tails, tail, epochs, epoch, window, message, covering),
    ensures
        head_covered_live(tails, tail, epochs, epoch, window, after),
{
    assert forall |h: nat| #[trigger] after.positions().contains_key(h) implies
        exists |t: nat| #![trigger tails.positions()[t]]
            after.positions()[h] <= tails.positions()[t]
            && view_covers_tail(tails, tail, epochs, epoch, window, after.word().hist().thread_view(h), t) by {
        if h == write {
            assert(after.word().hist().thread_view(write) == message);
            assert(after.positions()[write] <= tails.positions()[covering]);
        } else {
            assert(head.positions().contains_key(h));
            head_covered_live_at(tails, tail, epochs, epoch, window, head, h);
            let t = choose |t: nat| #![trigger tails.positions()[t]]
                head.positions()[h] <= tails.positions()[t]
                && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(h), t);
            assert(after.word().hist().thread_view(h) == head.word().hist().thread_view(h));
        }
    };
}

pub(in crate::queues) proof fn covering_live_in_view(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, head: HeadRight, view: ThreadView, head_read: TicketEvidence,
) -> (covering: nat)
    requires
        head_covered_live(tails, tail, epochs, epoch, window, head),
        head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
    ensures
        head.positions()[head_read.observation().stamp] <= tails.positions()[covering],
        view_covers_tail(tails, tail, epochs, epoch, window, view, covering),
{
    let stamp = head_read.observation().stamp;
    head_covered_live_at(tails, tail, epochs, epoch, window, head, stamp);
    let covering = choose |t: nat| #![trigger tails.positions()[t]]
        head.positions()[stamp] <= tails.positions()[t]
        && view_covers_tail(tails, tail, epochs, epoch, window, head.word().hist().thread_view(stamp), t);
    let message = head_read.observation().message;
    assert(head.word().hist().thread_view(stamp) == message);
    ThreadView::contains_trans(view, head_read.observation().seen, message);
    view_covers_tail_monotonic(tails, tail, epochs, epoch, window, message, view, covering);
    covering
}

/// Record the grant strictly above the logical write that the successful
/// comparison read. A later chunk installation may already be in history.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn record_live_renewal(
    tracked epochs: &mut MpEpochHistory, tails: MpTailHistory, tail: AtomicPointsTo<i64>,
    prior: AtomicPointsTo<i64>, updated: AtomicPointsTo<i64>, head: HeadRight,
    window: i64, sample: TicketEvidence, observed: TicketEvidence, before: ThreadView,
    next: i64, event: UpdateData,
)
    requires
        tails.valid(tail), old(epochs).valid(prior), head.valid(),
        coherent(tails, tail, *old(epochs), prior, window as int),
        head_covered_live(tails, tail, *old(epochs), prior, window as int, head),
        0 < window, window % 2 == 0,
        sample.recorded(prior, before),
        observed.recorded(head.word(), before),
        head.positions().contains_key(observed.observation().stamp),
        represents(observed.observation().ticket, head.positions()[observed.observation().stamp]),
        represents(next, head.positions()[observed.observation().stamp] + window),
        unsigned_ticket_distance(sample.observation().ticket, observed.observation().ticket) < window as u64,
        prior.hist().get_value(event.load_timestamp) == Some(sample.observation().ticket),
        prior.get_timestamp(before) matches Some(floor) && floor <= event.load_timestamp,
        store_insert_history(prior, updated, next, event.load_timestamp + 1, event.store_message_view),
        old(epochs).positions()[event.load_timestamp]
            - head.positions()[observed.observation().stamp] < TICKET_PERIOD,
    ensures
        final(epochs).valid(updated),
        old(epochs).positions().contains_key(event.load_timestamp),
        final(epochs).installed() == old(epochs).installed(),
        final(epochs).tip() == if old(epochs).tip() < event.load_timestamp + 1 {
            event.load_timestamp + 1
        } else { old(epochs).tip() },
        final(epochs).positions() == old(epochs).positions().insert(
            event.load_timestamp + 1, head.positions()[observed.observation().stamp] + window,
        ),
        old(epochs).positions()[sample.observation().stamp] < head.positions()[observed.observation().stamp] + window,
        next != sample.observation().ticket,
{
    let current = sample.observation().ticket;
    let position = head.positions()[observed.observation().stamp] + window;
    renewal_distance_live(
        tails, tail, *epochs, prior, head, window as int, current,
        sample.observation().stamp, observed, before, event.load_timestamp, next,
    );
    renewal_fits_from_head_live(tails, tail, *epochs, prior, head, window as int, before, observed, current);
    epochs.record_renewal(prior, updated, before, sample, next, event, position);
}

/// A successful renewal can insert before a later install. It must move
/// forward from the write that the comparison actually matched. The sampled
/// epoch can have the same bits at an earlier position.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn renewal_distance_live(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, current: i64, epoch_stamp: nat,
    head_read: TicketEvidence, later: ThreadView, read: nat, next: i64,
)
    requires
        tails.valid(tail), epochs.valid(epoch), head.valid(),
        coherent(tails, tail, epochs, epoch, window),
        head_covered_live(tails, tail, epochs, epoch, window, head),
        head_read.recorded(head.word(), later),
        0 < window < TICKET_PERIOD,
        represents(head_read.observation().ticket, head.positions()[head_read.observation().stamp]),
        represents(next, head.positions()[head_read.observation().stamp] + window),
        unsigned_ticket_distance(current, head_read.observation().ticket) < window,
        epoch.hist().get_value(epoch_stamp) == Some(current),
        epoch.hist().get_value(read) == Some(current),
        epoch.get_timestamp(later) matches Some(floor) && epoch_stamp <= floor <= read,
        head.positions().contains_key(head_read.observation().stamp),
        epochs.positions()[read] - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
    ensures
        epochs.positions().contains_key(read),
        epochs.positions()[epoch_stamp] <= epochs.positions()[read],
        0 <= epochs.positions()[read] - head.positions()[head_read.observation().stamp] < window,
        next != current,
{
    epochs.positions_cover(epoch);
    assert(epoch.hist().contains_timestamp(read));
    assert(epoch.hist().contains_timestamp(epoch_stamp));
    if epoch_stamp < read {
        assert(epochs.positions()[epoch_stamp] <= epochs.positions()[read]);
    }
    let covering = covering_live_in_view(tails, tail, epochs, epoch, window, head, later, head_read);
    let credit = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[covering] <= epochs.positions()[c]
        && seen_by(epoch, later, c);
    assert(credit <= read);
    if credit < read {
        assert(epochs.positions()[credit] <= epochs.positions()[read]);
    }
    // The comparison can match a different write of the same bits.
    // Measure the grant from that write and the head used to compute it.
    let h = head.positions()[head_read.observation().stamp];
    let matched = epochs.positions()[read];
    assert(h <= matched);
    assert(represents(current, matched));
    exact_observed_head_distance(current, head_read.observation().ticket, matched, h);
    if next == current {
        same_position_before_recurrence(current, matched, h + window);
    }
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn renewal_fits_from_head_live(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView,
    head_read: TicketEvidence, expected: i64,
)
    requires
        tails.valid(tail), epochs.valid(epoch), head.valid(),
        coherent(tails, tail, epochs, epoch, window),
        head_covered_live(tails, tail, epochs, epoch, window, head),
        head_read.recorded(head.word(), view),
        head.positions().contains_key(head_read.observation().stamp),
        0 < window, window % 2 == 0,
    ensures
        epochs.renewal_fits(epoch, view, expected,
            head.positions()[head_read.observation().stamp] + window),
{
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    let head_stamp = head_read.observation().stamp;
    let position = head.positions()[head_stamp] + window;
    assert forall |read: nat, later: nat|
        #![trigger epoch.hist().get_value(read), epochs.positions()[later]]
        epoch.hist().get_value(read) == Some(expected)
        && (epoch.get_timestamp(view) matches Some(floor) && floor <= read)
        && !epoch.hist().contains_timestamp(read + 1)
        && read < later && epochs.positions().contains_key(later)
        implies position <= epochs.positions()[later]
    by {
        assert(epoch.hist().contains_timestamp(read));
        let install = renewal_sees_install(tails, tail, epochs, epoch, window, read, later);
        if install < later {
            assert(epochs.positions()[install] <= epochs.positions()[later]);
        }
        let covering = covering_live_in_view(tails, tail, epochs, epoch, window, head, view, head_read);
        if head.positions()[head_stamp] > epochs.positions()[install] - window {
            coherent_tail_even(tails, tail, epochs, epoch, window, covering);
            coherent_epoch_even(tails, tail, epochs, epoch, window, install);
            let a = tails.positions()[covering];
            let b = epochs.positions()[install];
            assert(a % 2 == 0 && b % 2 == 0 && window % 2 == 0 && a > b - window ==> a > b - window + 1)
                by (nonlinear_arith);
            assert(epochs.positions().contains_key(install));
            assert(install_stamp(epochs, install));
            assert(seen_by(epoch, view, install));
            assert(false);
        }
    };
}

} // verus!
