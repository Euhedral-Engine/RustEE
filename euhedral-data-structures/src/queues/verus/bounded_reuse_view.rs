// verus: proven
//! A bounded slot may be reused once the producer has acquired its retired head.

use crate::queues::sp_access::verus::{HeadFloor, HeadRight};
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_insert_history,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) ghost struct SlotRetirement {
    pub loc: CellId,
    pub ticket: int,
    pub clear: nat,
    pub seen: ThreadView,
}

/// Every head release past this ticket carries the view of the exact EMPTY store.
pub(in crate::queues) open spec fn head_carries(head: HeadRight, retirement: SlotRetirement) -> bool {
    forall |stamp: nat| #[trigger] head.positions().contains_key(stamp)
        && 2 * retirement.ticket < head.positions()[stamp]
        ==> head.word().hist().thread_view(stamp).contains(retirement.seen)
}

pub(in crate::queues) proof fn clear_before_head_commit(head: HeadRight, retirement: SlotRetirement)
    requires
        head.valid(),
        head.positions()[head.tip()] <= 2 * retirement.ticket,
    ensures head_carries(head, retirement),
{
    assert forall |stamp: nat| #[trigger] head.positions().contains_key(stamp)
        implies head.positions()[stamp] <= 2 * retirement.ticket by {
        assert(head.word().hist().contains_timestamp(stamp));
        assert(stamp <= head.tip());
        assert(head.positions()[stamp] <= head.positions()[head.tip()]);
    };
}

/// Appends a real head Release, covering every retirement it advances past.
pub(in crate::queues) proof fn carry_after_head_release(
    before: HeadRight, after: HeadRight, value: i64, position: int, write: StoreData,
    retirement: SlotRetirement,
)
    requires
        before.valid(), after.valid(), head_carries(before, retirement),
        write.order == Ordering::Release,
        after.positions() == before.positions().insert(write.timestamp, position),
        store_insert_history(before.word(), after.word(), value, write.timestamp, write.message_view),
        2 * retirement.ticket < position ==> write.message_view.contains(retirement.seen),
    ensures head_carries(after, retirement),
{
    assert forall |stamp: nat| #[trigger] after.positions().contains_key(stamp)
        && 2 * retirement.ticket < after.positions()[stamp]
        implies after.word().hist().thread_view(stamp).contains(retirement.seen) by {
        if stamp == write.timestamp {
            assert(after.positions()[stamp] == position);
            assert(after.word().hist().get(stamp) == Some((value, write.message_view)));
        } else {
            assert(before.positions().contains_key(stamp));
            assert(before.positions()[stamp] == after.positions()[stamp]);
            assert(after.word().hist().thread_view(stamp) == before.word().hist().thread_view(stamp));
        }
    };
}

pub(in crate::queues) open spec fn covers_head_message(head: HeadRight, floor: HeadFloor) -> bool {
    &&& floor.matches(head)
    &&& floor.seen.contains(head.word().hist().thread_view(floor.stamp))
}

/// A later head Release leaves an already acquired message and its view intact.
pub(in crate::queues) proof fn retain_acquired_head(
    before: HeadRight, after: HeadRight, floor: HeadFloor, wire: i64, position: int, write: StoreData,
)
    requires
        covers_head_message(before, floor),
        before.valid(),
        after.positions() == before.positions().insert(write.timestamp, position),
        store_insert_history(before.word(), after.word(), wire, write.timestamp, write.message_view),
    ensures covers_head_message(after, floor),
{
    assert(before.word().hist().contains_timestamp(floor.stamp));
    assert(floor.stamp != write.timestamp);
    assert(after.positions()[floor.stamp] == before.positions()[floor.stamp]);
    assert(after.word().hist().thread_view(floor.stamp) == before.word().hist().thread_view(floor.stamp));
    before.word().get_timestamp_loc(after.word(), floor.seen);
}

/// Records the exact message observed by the existing head Acquire.
pub(in crate::queues) proof fn after_head_acquire(
    head: HeadRight, floor: HeadFloor, before: ThreadView, actual: i64, read: LoadData,
)
    requires
        head.valid(), floor.matches(head), floor.stamp == read.timestamp,
        read.order == Ordering::Acquire,
        load_acquire(head.word(), before, floor.seen, actual, read.timestamp, read.message_view),
    ensures covers_head_message(head, floor),
{
    assert(head.word().hist().thread_view(floor.stamp) == read.message_view);
}

pub(in crate::queues) proof fn acquire_covers_clear<V>(
    head: HeadRight, floor: HeadFloor, slot: AtomicPointsTo<V>, retirement: SlotRetirement,
    producer: ThreadView,
)
    requires
        head_carries(head, retirement), covers_head_message(head, floor),
        2 * retirement.ticket < floor.position,
        producer.contains(floor.seen),
        slot.loc() == retirement.loc, sees_latest(slot, retirement.seen, retirement.clear),
    ensures sees_latest(slot, producer, retirement.clear), producer.contains(retirement.seen),
{
    assert(head.word().hist().thread_view(floor.stamp).contains(retirement.seen));
    assert(floor.seen.contains(retirement.seen));
    assert(producer.contains(retirement.seen));
    slot.get_timestamp_monotonic(producer, retirement.seen);
}

/// Seeing EMPTY cannot grant capacity while the observed head still includes this item.
pub(in crate::queues) proof fn delayed_head_prevents_reuse(
    ticket: int, slots: nat, capacity: nat, floor: HeadFloor, epoch: int,
)
    requires
        0 < capacity < slots,
        floor.position <= 2 * ticket,
        epoch == floor.position + 2 * capacity,
    ensures epoch < 2 * (ticket + slots),
{
}

} // verus!
