// verus: proven
//! Gate transitions and actual increments made by reader acquisitions.

use crate::pool::banked_lifo::trusted::slot_actors::{
    GateGrant, SlotActorCatalog, TransferCounts, passage_limit,
};
use crate::pool::banked_lifo::word::CLOSED;
use crate::pool::trusted::history::contiguous;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
    update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) open spec fn budget(supply: Option<GateGrant>) -> nat {
    if supply.is_some() { supply.unwrap().count() } else { 0 }
}

/// Hold the payment through closure and every reader departure. It
/// remains in the same counter across all later generations.
pub(in crate::pool::banked_lifo) proof fn collect(
    tracked held: Option<GateGrant>, tracked next: GateGrant,
) -> (tracked result: Option<GateGrant>)
    requires held.is_some() ==> held.unwrap().instance_id() == next.instance_id(), next.count() == 1,
    ensures result.is_some(), result.unwrap().instance_id() == next.instance_id(),
        budget(result) == budget(held) + 1,
{
    if held.is_some() {
        let tracked mut grant = held.tracked_unwrap();
        grant.join(next);
        Some(grant)
    } else {
        Some(next)
    }
}

/// A lost comparison may read an older count. The entire physical
/// prefix is bounded at the later catalog read under that gate.
pub(in crate::pool::banked_lifo) proof fn account(
    tracked catalog: &SlotActorCatalog, tracked held: &Option<GateGrant>,
    first: nat, last: nat, at: nat,
) -> (counts: TransferCounts)
    requires
        held.is_some() ==> held.unwrap().instance_id() == catalog.id(),
        at <= last, last <= first + 1 + 2 * budget(*held),
    ensures
        counts.bounded(), at <= first + TransferCounts::gate_bound(catalog.capacity(), counts.entered),
{
    if held.is_some() {
        let counts = catalog.gate_payment(held.tracked_borrow());
        let n = counts.entered;
        let visits = passage_limit(catalog.capacity(), n);
        assert(2 * (2 * (n * visits)) == 4 * n * visits) by(nonlinear_arith);
        counts
    } else {
        catalog.census()
    }
}

pub(in crate::pool::banked_lifo) type Entry = (
    AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, ThreadView, ThreadView,
);

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn entered(entry: Entry, loc: CellId) -> bool {
    let (before, after, update, invoked, returned) = entry;
    let at = update.load_timestamp;
    let count = before.hist().value(at);
    &&& before.loc() == loc && after.loc() == loc
    &&& before.hist().is_max_timestamp(at) && after.hist().is_max_timestamp(at + 1)
    &&& count + 1 < CLOSED
    &&& update.success_order == Ordering::AcqRel && update.failure_order == Some(Ordering::Acquire)
    &&& update.weak == Some(false)
    &&& update_success(before, after, invoked, returned, count, (count + 1) as u64, Ordering::AcqRel, update)
}

pub(in crate::pool::banked_lifo) open spec fn adjacent(a: u64, b: u64) -> bool {
    if a >= CLOSED {
        if b >= CLOSED { b + 1 == a } else { a == CLOSED && b == 0 }
    } else {
        if b >= CLOSED { b == a + CLOSED } else { a + 1 == b || b + 1 == a }
    }
}

pub(in crate::pool::banked_lifo) open spec fn physical(
    h: AtomicHistory<u64>, first: nat, last: nat,
) -> bool {
    &&& contiguous(h, first, last)
    &&& forall|i: nat| first < i <= last ==> adjacent(h.value((i-1) as nat), #[trigger] h.value(i))
}

pub(in crate::pool::banked_lifo) proof fn append(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, first: nat, last: nat, step: UpdateData,
)
    requires
        physical(before.hist(), first, last),
        store_insert_history(before, after, after.hist().value(last + 1), last + 1, step.store_message_view),
        contiguous(after.hist(), first, last + 1),
        adjacent(before.hist().value(last), after.hist().value(last + 1)),
    ensures physical(after.hist(), first, last + 1),
{
    assert forall|i: nat| first < i <= last + 1 implies
        adjacent(after.hist().value((i-1) as nat), #[trigger] after.hist().value(i)) by {
        assert(before.hist().contains_timestamp((i-1) as nat));
        assert(after.hist().value((i-1) as nat) == before.hist().value((i-1) as nat));
        if i <= last {
            assert(before.hist().contains_timestamp(i));
            assert(after.hist().value(i) == before.hist().value(i));
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn rises(
    h: AtomicHistory<u64>, opened: nat, end: nat,
) -> Set<nat> {
    Set::<nat>::range(opened + 1, end + 1).filter(|at: nat| h.value((at-1) as nat) + 1 == h.value(at))
}

/// In one continuous opening, departures spend preceding entries.
/// A stalled reader stays in the remaining count.
pub(in crate::pool::banked_lifo) proof fn balance(
    h: AtomicHistory<u64>, first: nat, last: nat, opened: nat, end: nat,
)
    requires
        physical(h, first, last), first <= opened <= end <= last, h.value(opened) == 0,
        forall|at: nat| opened <= at <= end ==> #[trigger] h.value(at) < CLOSED,
    ensures end + h.value(end) == opened + 2 * rises(h, opened, end).len(),
    decreases end,
{
    let now = rises(h, opened, end);
    if end == opened {
        assert(now =~= Set::empty());
    } else {
        let prev = (end-1) as nat;
        balance(h, first, last, opened, prev);
        let earlier = rises(h, opened, prev);
        vstd::set_lib::range_set_properties(opened + 1, prev + 1);
        assert(adjacent(h.value(prev), h.value(end)));
        if h.value(prev) + 1 == h.value(end) {
            assert(!earlier.contains(end));
            assert(now =~= earlier.insert(end));
        } else {
            assert(now =~= earlier);
        }
    }
}

/// A selector read can still point at a retired bank. Until a real
/// reopen, only readers already holding a guard can change its count.
pub(in crate::pool::banked_lifo) proof fn retiring(
    h: AtomicHistory<u64>, first: nat, last: nat, closed: nat, end: nat,
)
    requires physical(h, first, last), first <= closed <= end <= last, h.value(closed) >= CLOSED,
    ensures
        (h.value(end) >= CLOSED && end + h.value(end) == closed + h.value(closed))
        || exists|at: nat| closed < at <= end && #[trigger] h.value(at) == 0 && h.value((at-1) as nat) == CLOSED,
    decreases end,
{
    if end > closed {
        let prev = (end - 1) as nat;
        retiring(h, first, last, closed, prev);
        assert(adjacent(h.value(prev), h.value(end)));
    }
}

} // verus!
