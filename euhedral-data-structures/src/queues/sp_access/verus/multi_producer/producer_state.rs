// verus: proven
//! The state a producer's reservation loop carries, bundled in one closed predicate.
//!
//! Each step of the loop (a load, a renewal, a claim, a freeze) has one lemma that takes the
//! state before the step and the native step's postcondition, and returns the state after it.
//! The loop body then holds only native calls and one lemma call per branch.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, load_acquire,
    load_timestamp_in_view, store_release, update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::wrapping::i64_specs::wrapping_add;

use super::coherence::{
    claim_keeps, coherent, coherent_epoch_bounds, coherent_initial, epoch_append_keeps,
    epoch_load_before_recurrence, epoch_no_wrap, epoch_no_wrap_after_gap_write,
    epoch_no_wrap_at_tip, epoch_no_wrap_later, frozen_append_keeps, read_credit,
    same_ticket_same_position, seen_by, tail_load_before_recurrence, tail_no_wrap,
    tail_no_wrap_at_tip, tail_no_wrap_later, tip_sees_install, unfrozen_append_keeps,
};
use super::head_cover::{
    head_covered, head_covered_after_tail_write, head_covered_at, head_covered_initial,
    head_load_bound, head_no_wrap, head_no_wrap_initial, head_no_wrap_installed,
    head_no_wrap_later, head_no_wrap_renewed, head_no_wrap_same_position, renewal_distance,
    renewal_fits_from_head,
};
use super::{MpEpochHistory, MpQueueWords, MpTailHistory};
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE, RESIZING};
use crate::queues::sp_access::verus::{HeadRight, ProducerTickets, TicketEvidence};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};

verus! {

broadcast use group_view_history;

/// Everything the loop knows about the three words at one view.
pub(in crate::queues) closed spec fn producer_state(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView,
) -> bool {
    &&& tails.valid(tail) &&& epochs.valid(epoch) &&& head.valid()
    &&& coherent(tails, tail, epochs, epoch, window)
    &&& head_covered(tails, tail, head)
    &&& tail_no_wrap(tails, tail, view)
    &&& epoch_no_wrap(epochs, epoch, view)
    &&& head_no_wrap(epochs, head, view)
}

/// The creation order and singleton writes required to start the multi-producer histories.
pub(in crate::queues) open spec fn ready_for_mp(tickets: ProducerTickets, head: HeadRight, view: ThreadView) -> bool {
    &&& tickets.valid() && tickets.owns_tail() && tickets.positions().pending.is_none() && tickets.positions().current.is_none()
    &&& tickets.tail_word().hist().is_singleton(tickets.positions().tail_stamp,
        (tickets.tail_word().hist().value(tickets.positions().tail_stamp),
         tickets.tail_word().hist().thread_view(tickets.positions().tail_stamp)))
    &&& tickets.epoch_word().hist().is_singleton(tickets.positions().epoch_stamp,
        (tickets.epoch_word().hist().value(tickets.positions().epoch_stamp),
         tickets.epoch_word().hist().thread_view(tickets.positions().epoch_stamp)))
    &&& tickets.positions().tail == 0 && tickets.positions().epoch == tickets.positions().window
    &&& tickets.positions().window <= 2 * ((MAX_SIZE as int) - 1)
    &&& head.valid() && head.word().loc() == tickets.positions().head
    &&& head.positions() == Map::empty().insert(head.tip(), 0int)
    &&& tickets.tail_word().hist().thread_view(tickets.positions().tail_stamp).contains(
        tickets.epoch_word().hist().thread_view(tickets.positions().epoch_stamp))
    &&& head.word().hist().thread_view(head.tip()).contains(
        tickets.tail_word().hist().thread_view(tickets.positions().tail_stamp))
    &&& view.contains(head.word().hist().thread_view(head.tip()))
    &&& tickets.tail_word().get_timestamp(
        tickets.tail_word().hist().thread_view(tickets.positions().tail_stamp))
        == Some(tickets.positions().tail_stamp)
    &&& tickets.epoch_word().get_timestamp(
        tickets.epoch_word().hist().thread_view(tickets.positions().epoch_stamp))
        == Some(tickets.positions().epoch_stamp)
    &&& head.word().get_timestamp(head.word().hist().thread_view(head.tip())) == Some(head.tip())
}

/// The first state of the loop, built from the construction's postcondition: the three words
/// are created in the order epoch, tail, head, each from the view of the one before, and the
/// creating view is the view the first loop iteration starts from.
pub(in crate::queues) proof fn producer_state_start(
    tracked tickets: ProducerTickets, head: HeadRight, view: ThreadView,
) -> (tracked words: (
    AtomicPointsTo<i64>, AtomicPointsTo<i64>, Ghost<MpQueueWords>, MpTailHistory, MpEpochHistory,
))
    requires ready_for_mp(tickets, head, view),
    ensures
        words.0 == tickets.tail_word(), words.1 == tickets.epoch_word(),
        words.2@.tail() == words.0.loc(), words.2@.epoch() == words.1.loc(),
        words.2@.head() == head.word().loc(), words.2@.window() == tickets.positions().window,
        words.2@.bounded() == tickets.positions().bounded,
        words.3.tip() == tickets.positions().tail_stamp,
        words.3.positions() == Map::empty().insert(tickets.positions().tail_stamp, 0int),
        words.4.tip() == tickets.positions().epoch_stamp,
        words.4.installed() == tickets.positions().epoch_stamp,
        words.4.positions() == Map::empty().insert(tickets.positions().epoch_stamp, tickets.positions().epoch),
        producer_state(words.3, words.0, words.4, words.1, head, words.2@.window() as int, view),
{
    let p = tickets.positions();
    let tail_stamp = p.tail_stamp;
    let epoch_stamp = p.epoch_stamp;
    let tail_view = tickets.tail_word().hist().thread_view(tail_stamp);
    let epoch_view = tickets.epoch_word().hist().thread_view(epoch_stamp);
    let head_view = head.word().hist().thread_view(head.tip());
    let tail_point = tickets.tail_word();
    let epoch_point = tickets.epoch_word();
    let tracked words = tickets.into_mp();
    let tails = words.3;
    let epochs = words.4;
    // A tail value congruent to position 0 modulo one period is 0.
    let tail_value = tail_point.hist().value(tail_stamp);
    assert(represents(tail_value, 0));
    assert(tail_value == 0);
    assert(tail_value & RESIZING == 0) by (bit_vector) requires tail_value == 0;
    epoch_point.get_timestamp_monotonic(tail_view, epoch_view);
    epoch_point.get_timestamp_monotonic(view, epoch_view);
    tail_point.get_timestamp_monotonic(view, tail_view);
    head.word().get_timestamp_monotonic(view, head_view);
    ThreadView::contains_trans(view, head_view, tail_view);
    ThreadView::contains_trans(view, tail_view, epoch_view);
    assert(seen_by(words.1, tail_view, epoch_stamp));
    coherent_initial(tails, words.0, epochs, words.1, p.window as int, tail_stamp, epoch_stamp);
    head_covered_initial(tails, words.0, head, head.tip(), tail_stamp);
    tail_no_wrap_at_tip(tails, words.0, view, tail_stamp);
    epoch_no_wrap_at_tip(epochs, words.1, view, epoch_stamp);
    assert(epochs.positions().contains_key(epochs.tip()));
    head_no_wrap_initial(epochs, head, view, head.tip());
    words
}

/// The validity and coherence of the three histories, for the native calls that take it.
pub(in crate::queues) proof fn producer_state_valid(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView,
)
    requires producer_state(tails, tail, epochs, epoch, head, window, view),
    ensures
        tails.valid(tail),
        epochs.valid(epoch),
        head.valid(),
        coherent(tails, tail, epochs, epoch, window),
        head_covered(tails, tail, head),
{
}

/// The latest epoch position is even and at most one window above the latest tail position.
pub(in crate::queues) proof fn epoch_tip_bound(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView,
)
    requires producer_state(tails, tail, epochs, epoch, head, window, view),
    ensures
        epochs.positions()[epochs.tip()] <= tails.positions()[tails.tip()] + window,
        epochs.positions()[epochs.tip()] % 2 == 0,
{
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    assert(epochs.positions().contains_key(epochs.tip()));
    assert(tails.positions().contains_key(tails.tip()));
    coherent_epoch_bounds(tails, tail, epochs, epoch, window, epochs.tip());
}

/// An epoch position is even, and at most one window above the tail position of the latest
/// tail write.
pub(in crate::queues) proof fn epoch_position_bound(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView, e: nat,
    tail_stamp: nat,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, view),
        epochs.positions().contains_key(e), tail.hist().is_max_timestamp(tail_stamp),
    ensures
        epochs.positions()[e] % 2 == 0,
        tails.positions().contains_key(tail_stamp),
        epochs.positions()[e] <= tails.positions()[tail_stamp] + window,
{
    tails.positions_cover(tail);
    assert(tails.tip() == tail_stamp);
    assert(tails.positions().contains_key(tails.tip()));
    coherent_epoch_bounds(tails, tail, epochs, epoch, window, e);
}

/// An even claim leaves the resizing bit of an unfrozen ticket clear.
pub(in crate::queues) proof fn claim_ticket_unfrozen(current: i64, count: i64)
    requires current & RESIZING == 0, count % 2 == 0,
    ensures wrapping_add(current, count) & RESIZING == 0,
{
    reveal(RESIZING);
    reveal(INCREMENT);
    assert(RESIZING == 1) by (compute_only);
    let sum = wrapping_add(current, count);
    assert(sum == current + count || sum == current + count - 0x1_0000_0000_0000_0000
        || sum == current + count + 0x1_0000_0000_0000_0000);
    assert(sum & 1 == 0) by (bit_vector)
        requires current & 1 == 0, count % 2 == 0,
            sum == current + count || sum == current + count - 0x1_0000_0000_0000_0000
                || sum == current + count + 0x1_0000_0000_0000_0000;
}

/// A freeze ticket carries the resizing bit.
pub(in crate::queues) proof fn freeze_ticket_frozen(current: i64)
    ensures (current | RESIZING) & RESIZING != 0,
{
    reveal(RESIZING);
    reveal(INCREMENT);
    assert(RESIZING == 1) by (compute_only);
    assert((current | 1i64) & 1i64 != 0) by (bit_vector);
}

/// A load that changes no history only grows the view.
pub(in crate::queues) proof fn state_later(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, before: ThreadView, after: ThreadView,
)
    requires producer_state(tails, tail, epochs, epoch, head, window, before), after.contains(before),
    ensures producer_state(tails, tail, epochs, epoch, head, window, after),
{
    tail_no_wrap_later(tails, tail, before, after);
    epoch_no_wrap_later(epochs, epoch, before, after);
    head_no_wrap_later(epochs, head, before, after);
}

/// The tail load: the loaded stamp is within one period of the tip.
pub(in crate::queues) proof fn tail_loaded(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, before: ThreadView, after: ThreadView,
    read: TicketEvidence,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, before), after.contains(before),
        read.recorded(tail, after), tail.hist().contains_timestamp(read.observation().stamp),
        load_timestamp_in_view(tail, before, after, read.observation().stamp),
    ensures
        producer_state(tails, tail, epochs, epoch, head, window, after),
        tails.before_recurrence(read.observation().stamp),
{
    tail_load_before_recurrence(tails, tail, before, after, read.observation().stamp);
    state_later(tails, tail, epochs, epoch, head, window, before, after);
}

/// The head load: the loaded stamp is within one period of the epoch tip.
pub(in crate::queues) proof fn head_loaded(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, before: ThreadView, after: ThreadView,
    stamp: nat,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, before), after.contains(before),
        head.word().hist().contains_timestamp(stamp),
        load_timestamp_in_view(head.word(), before, after, stamp),
    ensures
        producer_state(tails, tail, epochs, epoch, head, window, after),
        head.positions().contains_key(stamp),
        epochs.positions()[epochs.tip()] - head.positions()[stamp] < TICKET_PERIOD,
{
    head_load_bound(epochs, head, before, after, stamp);
    state_later(tails, tail, epochs, epoch, head, window, before, after);
}

/// A renewal lies above the tail position the renewer read and at most one window above it.
///
/// The tail ticket equals the epoch ticket the renewer read, and the epoch position is within a
/// window above the tail position, so both are one position. The renewed position is a window
/// above the sampled head, which the epoch position exceeds by less than a window.
pub(in crate::queues) proof fn renewal_above_tail(
    current: i64, tail_pos: int, epoch_pos: int, head_pos: int, window: int,
)
    requires
        represents(current, tail_pos), represents(current, epoch_pos),
        tail_pos <= epoch_pos <= tail_pos + window, 0 < window < TICKET_PERIOD,
        0 <= epoch_pos - head_pos < window,
    ensures 0 < head_pos + window - tail_pos <= window,
{
    same_ticket_same_position(current, tail_pos, epoch_pos);
}

/// The premises of an epoch renewal, from the renewer having seen the latest install.
///
/// The sampled head is within one period
/// below the epoch position the renewer read.
pub(in crate::queues) proof fn renewal_premises(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, view: ThreadView, current: i64,
    epoch_stamp: nat, head_read: TicketEvidence,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, view),
        head_read.recorded(head.word(), view), 0 < window,
        epoch.hist().get_value(epoch_stamp) == Some(current),
        epochs.before_recurrence(epoch_stamp),
        epoch.get_timestamp(view) matches Some(floor) && epoch_stamp <= floor,
        head.positions().contains_key(head_read.observation().stamp),
        epochs.positions()[epochs.tip()] - head.positions()[head_read.observation().stamp]
            < TICKET_PERIOD,
    ensures
        forall |read: nat| #[trigger] epoch.hist().get_value(read) == Some(current)
            && (epoch.get_timestamp(view) matches Some(floor) && floor <= read)
            && !epoch.hist().contains_timestamp(read + 1)
            ==> 0 <= epochs.positions()[epoch_stamp] - head.positions()[head_read.observation().stamp]
                < TICKET_PERIOD,
        epochs.renewal_fits(epoch, view, current,
            head.positions()[head_read.observation().stamp] + window),
{
    renewal_distance(tails, tail, epochs, epoch, head, window, current, epoch_stamp, head_read,
        view);
    renewal_fits_from_head(tails, tail, epochs, epoch, head, window, view, head_read, current);
}

/// The epoch load after an unfrozen tail load: credit lies in the tail's window.
pub(in crate::queues) proof fn epoch_loaded(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, before: ThreadView, after: ThreadView,
    tail_read: TicketEvidence, epoch_read: TicketEvidence, epoch_load: LoadData,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, before), after.contains(before),
        tail_read.recorded(tail, before), tail_read.observation().ticket & RESIZING == 0,
        load_acquire(epoch, before, after, epoch_read.observation().ticket, epoch_load.timestamp,
            epoch_load.message_view),
        epoch_read.observation().stamp == epoch_load.timestamp,
        epoch.hist().contains_timestamp(epoch_read.observation().stamp),
    ensures
        producer_state(tails, tail, epochs, epoch, head, window, after),
        epochs.before_recurrence(epoch_read.observation().stamp),
        tails.positions()[tail_read.observation().stamp] % 2 == 0,
        epochs.positions()[epoch_read.observation().stamp] % 2 == 0,
        tails.positions()[tail_read.observation().stamp] <= epochs.positions()[epoch_read.observation().stamp],
        tail.hist().is_max_timestamp(tail_read.observation().stamp)
            ==> epochs.positions()[epoch_read.observation().stamp]
                <= tails.positions()[tail_read.observation().stamp] + window,
{
    epoch_load_before_recurrence(epochs, epoch, before, after, epoch_read.observation().stamp);
    read_credit(tails, tail, epochs, epoch, window, tail_read, epoch_read, before, after, epoch_load);
    state_later(tails, tail, epochs, epoch, head, window, before, after);
}

/// A renewal that wrote the epoch: one window above the sampled head.
pub(in crate::queues) proof fn renewal_won(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, after_epochs: MpEpochHistory,
    after: AtomicPointsTo<i64>, old_view: ThreadView, new_view: ThreadView, current: i64,
    stored: i64, event: UpdateData, head_read: TicketEvidence, written: TicketEvidence,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, old_view),
        after_epochs.valid(after), 0 < window < TICKET_PERIOD, window % 2 == 0,
        update_success(epoch, after, old_view, new_view, current, stored, Ordering::AcqRel, event),
        written.observation().stamp == event.load_timestamp + 1,
        written.recorded(after, new_view),
        head_read.recorded(head.word(), old_view),
        head.positions().contains_key(head_read.observation().stamp),
        after_epochs.positions() == epochs.positions().insert(
            event.load_timestamp + 1, head.positions()[head_read.observation().stamp] + window),
        after_epochs.tip() == if epochs.tip() < event.load_timestamp + 1 {
            event.load_timestamp + 1
        } else { epochs.tip() },
        after_epochs.installed() == epochs.installed(),
    ensures producer_state(tails, tail, after_epochs, after, head, window, new_view),
{
    let write = (event.load_timestamp + 1) as nat;
    let stamp = head_read.observation().stamp;
    let position = head.positions()[stamp] + window;
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    head_covered_at(tails, tail, head, stamp);
    let covering = choose |t: nat| #![trigger tails.positions()[t]]
        tails.positions().contains_key(t) && tail.hist().value(t) & RESIZING == 0
        && head.positions()[stamp] <= tails.positions()[t];
    assert(tail.hist().contains_timestamp(covering));
    assert(tails.positions()[covering] <= tails.positions()[tails.tip()]);
    assert(head.positions()[stamp] % 2 == 0);
    assert(epoch.hist().contains_timestamp(event.load_timestamp));
    assert(epochs.positions().contains_key(event.load_timestamp));
    assert(((write - 1) as nat) == event.load_timestamp);
    epoch_append_keeps(
        tails, tail, epochs, epoch, window, after_epochs, after, stored, write,
        event.store_message_view, position,
    );
    ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(new_view, event.intermediate_thread_view, old_view);
    tail_no_wrap_later(tails, tail, old_view, new_view);
    if epochs.tip() < write {
        epoch_no_wrap_at_tip(after_epochs, after, new_view, write);
        head_no_wrap_renewed(after_epochs, head, new_view, head_read, window);
    } else {
        epoch_no_wrap_after_gap_write(
            epochs, epoch, after_epochs, after, old_view, new_view, stored, write,
            event.store_message_view, position,
        );
        head_no_wrap_later(epochs, head, old_view, new_view);
        assert(epochs.positions().contains_key(epochs.tip()));
        assert(epochs.tip() != write);
        assert(after_epochs.positions()[after_epochs.tip()] == epochs.positions()[epochs.tip()]);
        head_no_wrap_same_position(epochs, after_epochs, head, new_view);
    }
}

/// The install of the successor epoch by a resizer that froze the tail: one window above the
/// frozen logical tail, and less than one period above a sampled head.
pub(in crate::queues) proof fn install_won(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, after_epochs: MpEpochHistory,
    after: AtomicPointsTo<i64>, old_view: ThreadView, new_view: ThreadView, stored: i64,
    write: StoreData, position: int, head_read: TicketEvidence,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, old_view),
        after_epochs.valid(after),
        store_release(epoch, after, old_view, new_view, stored, write.timestamp, write.message_view),
        after_epochs.positions() == epochs.positions().insert(write.timestamp, position),
        after_epochs.tip() == write.timestamp, epochs.tip() < write.timestamp,
        after_epochs.installed() == write.timestamp,
        position <= tails.positions()[tails.tip()] + window, position % 2 == 0,
        tails.positions()[tails.tip()] == position - window + 1,
        head_read.recorded(head.word(), old_view),
        head.positions().contains_key(head_read.observation().stamp),
        position - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
        tail.hist().value(tails.tip()) & RESIZING != 0,
    ensures producer_state(tails, tail, after_epochs, after, head, window, new_view),
{
    epochs.positions_cover(epoch);
    tails.positions_cover(tail);
    assert(epoch.hist().contains_timestamp(epochs.installed()));
    epoch_append_keeps(
        tails, tail, epochs, epoch, window, after_epochs, after, stored, write.timestamp,
        write.message_view, position,
    );
    tail_no_wrap_later(tails, tail, old_view, new_view);
    epoch_no_wrap_at_tip(after_epochs, after, new_view, write.timestamp);
    head_no_wrap_installed(after_epochs, head, new_view, head_read);
}

/// An acquiring update that read an unfrozen latest tail write has seen the latest install.
pub(in crate::queues) proof fn update_sees_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, window: int, old_view: ThreadView,
    new_view: ThreadView, current: i64, stored: i64, event: UpdateData,
)
    requires
        tails.valid(tail), epochs.valid(epoch), coherent(tails, tail, epochs, epoch, window),
        update_success(tail, after, old_view, new_view, current, stored, Ordering::AcqRel, event),
        tails.tip() == event.load_timestamp, current & RESIZING == 0,
    ensures epochs.sees_install(epoch, new_view),
{
    assert(tail.hist().value(tails.tip()) == current);
    assert(tail.hist().thread_view(tails.tip()) == event.load_message_view);
    ThreadView::contains_trans(new_view, event.store_message_view, event.load_message_view);
    tip_sees_install(tails, tail, epochs, epoch, window, new_view);
}

/// A claim that wrote the tail with credit from an observed epoch write.
pub(in crate::queues) proof fn claim_won(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, after_tails: MpTailHistory,
    after: AtomicPointsTo<i64>, old_view: ThreadView, new_view: ThreadView, current: i64,
    stored: i64, event: UpdateData, credit: TicketEvidence, position: int,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, old_view),
        after_tails.valid(after),
        update_success(tail, after, old_view, new_view, current, stored, Ordering::AcqRel, event),
        tails.tip() == event.load_timestamp, after_tails.tip() == event.load_timestamp + 1,
        after_tails.positions() == tails.positions().insert(event.load_timestamp + 1, position),
        stored & RESIZING == 0, position % 2 == 0,
        credit.recorded(epoch, old_view), epochs.positions().contains_key(credit.observation().stamp),
        position <= epochs.positions()[credit.observation().stamp],
        current & RESIZING == 0,
    ensures
        producer_state(after_tails, after, epochs, epoch, head, window, new_view),
        epochs.sees_install(epoch, new_view),
{
    producer_state_valid(tails, tail, epochs, epoch, head, window, old_view);
    update_sees_install(
        tails, tail, after, epochs, epoch, window, old_view, new_view, current, stored, event,
    );
    claim_keeps(
        tails, tail, epochs, epoch, window, after_tails, after, old_view, new_view, current,
        stored, event, credit, position,
    );
    head_covered_after_tail_write(
        tails, tail, after_tails, after, head, stored, event.load_timestamp + 1,
        event.store_message_view, position,
    );
    tail_no_wrap_at_tip(after_tails, after, new_view, event.load_timestamp + 1);
    ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(new_view, event.intermediate_thread_view, old_view);
    epoch_no_wrap_later(epochs, epoch, old_view, new_view);
    head_no_wrap_later(epochs, head, old_view, new_view);
}

/// The reopening write of a resizer: the tail unfrozen again at the next place, authorized by
/// the epoch write the resizer installed, whose view the reopening store carries.
pub(in crate::queues) proof fn finish_won(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, after_tails: MpTailHistory,
    after: AtomicPointsTo<i64>, old_view: ThreadView, new_view: ThreadView, current: i64,
    stored: i64, event: UpdateData, installed_view: ThreadView, install_stamp: nat,
    position: int,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, old_view),
        after_tails.valid(after),
        update_success(tail, after, old_view, new_view, current, stored, Ordering::Release, event),
        tails.tip() == event.load_timestamp, after_tails.tip() == event.load_timestamp + 1,
        after_tails.positions() == tails.positions().insert(event.load_timestamp + 1, position),
        stored & RESIZING == 0, position % 2 == 0,
        epochs.positions().contains_key(install_stamp), position <= epochs.positions()[install_stamp],
        event.store_message_view.contains(installed_view),
        seen_by(epoch, installed_view, install_stamp),
        epochs.installed() <= install_stamp, current & RESIZING != 0,
    ensures producer_state(after_tails, after, epochs, epoch, head, window, new_view),
{
    producer_state_valid(tails, tail, epochs, epoch, head, window, old_view);
    assert(tail.hist().value(tails.tip()) == current);
    unfrozen_append_keeps(
        tails, tail, epochs, epoch, window, after_tails, after, stored, event.load_timestamp + 1,
        event.store_message_view, position, install_stamp, installed_view,
    );
    head_covered_after_tail_write(
        tails, tail, after_tails, after, head, stored, event.load_timestamp + 1,
        event.store_message_view, position,
    );
    tail_no_wrap_at_tip(after_tails, after, new_view, event.load_timestamp + 1);
    ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(new_view, event.intermediate_thread_view, old_view);
    epoch_no_wrap_later(epochs, epoch, old_view, new_view);
    head_no_wrap_later(epochs, head, old_view, new_view);
}

/// A freeze that wrote the tail with the resizing bit set.
pub(in crate::queues) proof fn freeze_won(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, head: HeadRight, window: int, after_tails: MpTailHistory,
    after: AtomicPointsTo<i64>, old_view: ThreadView, new_view: ThreadView, current: i64,
    stored: i64, event: UpdateData, position: int,
)
    requires
        producer_state(tails, tail, epochs, epoch, head, window, old_view),
        after_tails.valid(after),
        update_success(tail, after, old_view, new_view, current, stored, Ordering::AcqRel, event),
        tails.tip() == event.load_timestamp, after_tails.tip() == event.load_timestamp + 1,
        after_tails.positions() == tails.positions().insert(event.load_timestamp + 1, position),
        stored & RESIZING != 0, current & RESIZING == 0,
    ensures
        producer_state(after_tails, after, epochs, epoch, head, window, new_view),
        epochs.sees_install(epoch, new_view),
{
    update_sees_install(
        tails, tail, after, epochs, epoch, window, old_view, new_view, current, stored, event,
    );
    assert(tail.hist().value(tails.tip()) == current);
    assert(tail.hist().thread_view(tails.tip()) == event.load_message_view);
    frozen_append_keeps(
        tails, tail, epochs, epoch, window, after_tails, after, stored, event.load_timestamp + 1,
        event.store_message_view, position,
    );
    head_covered_after_tail_write(
        tails, tail, after_tails, after, head, stored, event.load_timestamp + 1,
        event.store_message_view, position,
    );
    tail_no_wrap_at_tip(after_tails, after, new_view, event.load_timestamp + 1);
    ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(new_view, event.intermediate_thread_view, old_view);
    epoch_no_wrap_later(epochs, epoch, old_view, new_view);
    head_no_wrap_later(epochs, head, old_view, new_view);
}

} // verus!
