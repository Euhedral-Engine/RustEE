// verus: proven
//! Per-call progress measured in admitted pushes and physical slot edits.

use super::super::model::{Availability, Receipt};
use crate::pool::banked_lifo::dispatch::progress::{
    TransferCounts, count_entries, distinct_entries, outstanding, slots,
};
use vstd::prelude::*;

verus! {

/// A live push can be between its credit comparison and publication.
/// The entry keeps its execution slot through the public return.
pub(in crate::pool::size_class_pool) type Entries = Seq<Option<Availability::events>>;

pub(in crate::pool::size_class_pool) open spec fn supplied(
    entries: Entries, hosts: Seq<nat>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> bool {
    &&& entries.len() == hosts.len() && outstanding(owners, returned, width)
    &&& distinct_entries(hosts, owners.len())
    &&& forall|i: int| 0 <= i < hosts.len() && returned.dom().contains(#[trigger] hosts[i])
        ==> entries[i].is_some()
}

pub(in crate::pool::size_class_pool) open spec fn matches(
    observation: Availability::snapshots, entries: Entries, event: Receipt, i: nat,
) -> bool {
    let entry = entries[i as int];
    &&& i < entries.len() && entry.is_some()
    &&& entry.unwrap().instance_id() == observation.instance_id()
    &&& entry.unwrap().element() == event
}

pub(in crate::pool::size_class_pool) open spec fn missing(
    observation: Availability::snapshots, entries: Entries, event: Receipt,
) -> bool {
    &&& observation.element().admissions.contains(event)
    &&& forall|i: nat| !(#[trigger] matches(observation, entries, event, i))
}

/// Each physical event has its own slot in the receipt list, even
/// when several outstanding callers lose to the same comparison.
pub(in crate::pool::size_class_pool) proof fn count(
    observation: Availability::snapshots, entries: Entries, hosts: Seq<nat>,
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> (outside: Option<Receipt>)
    requires supplied(entries, hosts, owners, returned, width),
    ensures
        outside.is_some() == (exists|e: Receipt| #[trigger] missing(observation, entries, e)),
        outside.is_some() ==> missing(observation, entries, outside.unwrap()),
        outside.is_none() ==> observation.element().admissions.len() <= width + returned.len(),
{
    if exists|e: Receipt| #[trigger] missing(observation, entries, e) {
        return Some(choose|e: Receipt| #[trigger] missing(observation, entries, e));
    }
    let events = observation.element().admissions;
    let owner = Map::new(events, |e: Receipt| choose|i: nat| #[trigger] matches(observation, entries, e, i));
    assert forall|e: Receipt| #[trigger] events.contains(e) implies
        matches(observation, entries, e, owner[e]) by {
        assert(!missing(observation, entries, e));
        assert(exists|i: nat| #[trigger] matches(observation, entries, e, i));
    }
    assert forall|a: Receipt, b: Receipt| #[trigger] events.contains(a) && #[trigger] events.contains(b)
        && owner[a] == owner[b] implies a == b by {
        assert(matches(observation, entries, a, owner[a]));
        assert(matches(observation, entries, b, owner[b]));
    }
    slots(events, owner, entries.len());
    count_entries(hosts, owners, returned, width);
    None
}

#[verifier::opaque]
pub(in crate::pool::size_class_pool) open spec fn bounded(observed: Availability::snapshots, used: nat) -> bool {
    forall|entries: Entries, hosts: Seq<nat>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] supplied(entries, hosts, owners, returned, width) ==> used <= 2 * (width + returned.len())
            || exists|e: Receipt| #[trigger] missing(observed, entries, e)
}

pub(in crate::pool::size_class_pool) open spec fn limit(width: nat, completed: nat) -> nat {
    2 * (width + completed)
}

/// The bound applies to one pending comparison sequence or sweep loop.
/// A stalled caller need not publish or return to provide its receipt.
pub(in crate::pool::size_class_pool) proof fn pending(observed: Availability::snapshots, used: nat)
    requires observed.element().accounted(), used <= 2 * observed.element().admissions.len(),
    ensures
        bounded(observed, used),
        used <= 2 * (observed.element().pending + observed.element().responses),
        forall|width: nat, completed: nat|
            observed.element().pending <= width && used > #[trigger] limit(width, completed)
                ==> observed.element().responses > completed,
{
    reveal(bounded);
    assert forall|capacity: u32, width: nat, answers: nat|
        observed.element().pending + observed.element().responses <= width + answers
        implies #[trigger] TransferCounts::advances(capacity, width, answers, used) by {
        assert(used <= 2 * (width + answers));
    }
    assert forall|entries: Entries, hosts: Seq<nat>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] supplied(entries, hosts, owners, returned, width) implies used <= 2 * (width + returned.len())
            || exists|e: Receipt| #[trigger] missing(observed, entries, e) by {
        count(observed, entries, hosts, owners, returned, width);
    }
}

/// One entry holds its slot, then returns it. In either prefix the
/// only physical admission is represented by the actual receipt.
pub(in crate::pool::size_class_pool) proof fn single(observed: Availability::snapshots, event: Availability::events)
    requires
        observed.instance_id() == event.instance_id(),
        observed.element().admissions.contains(event.element()),
        observed.element().admissions.len() == 1,
    ensures
        !exists|e: Receipt| #[trigger] missing(observed, seq![Some(event)], e),
{
    let rows = seq![Some(event)];
    let all = observed.element().admissions;
    assert(all.remove(event.element()).len() == 0);
    assert forall|e: Receipt| !(#[trigger] missing(observed, rows, e)) by {
        if all.contains(e) {
            assert(e == event.element());
            assert(matches(observed, rows, e, 0));
        }
    }
    let active = seq![0nat];
    let pending = Map::<nat, nat>::empty();
    let returned = pending.insert(0, 1);
    assert(supplied(rows, active, active, pending, 1));
    assert(supplied(rows, active, active, returned, 1));
    let held = count(observed, rows, active, active, pending, 1);
    let completed = count(observed, rows, active, active, returned, 1);
    assert(held.is_none() && completed.is_none());
}

/// The caller has restored this slot but still owns its execution
/// slot. A callback can enter on a second slot before the first returns.
pub(in crate::pool::size_class_pool) proof fn before_delivery(released: Availability::events)
    requires released.element().2.returned_slot.is_some(),
    ensures
        outstanding(seq![0nat], Map::empty(), 2),
        supplied(seq![None], seq![1nat], seq![0nat, 1nat], Map::empty(), 2),
        !outstanding(seq![0nat, 0nat], Map::empty(), 2),
{
    let open = Map::<nat, nat>::empty();
    assert(outstanding(seq![0nat], open, 2));
    assert(outstanding(seq![0nat, 1nat], open, 2));
    assert(distinct_entries(seq![1nat], 2));
}

/// The same ordered pair of physical receipts is possible after a
/// completed drain. Only the supplied execution specifies that the
/// caller is still in the callback at the nested return.
pub(in crate::pool::size_class_pool) proof fn nested(
    released: Availability::events, entry: Availability::events,
)
    requires
        released.instance_id() == entry.instance_id(),
        released.element().2.returned_slot.is_some(),
        entry.element().2.returned_slot.is_none(),
        released.element().1 < entry.element().1,
        entry.element().2.completed_returns.contains(released.element().1),
    ensures
        supplied(seq![Some(entry)], seq![1nat], seq![0nat, 1nat], Map::empty(), 2),
        supplied(seq![Some(entry)], seq![1nat], seq![0nat, 1nat], Map::<nat, nat>::empty().insert(1, 2), 2),
{
    before_delivery(released);
    let owners = seq![0nat, 1nat];
    let returned = Map::<nat, nat>::empty().insert(1, 2);
    let hosts = seq![1nat];
    assert(outstanding(owners, returned, 2));
    assert(!returned.dom().contains(0));
    count_entries(hosts, owners, returned, 2);
}

} // verus!
