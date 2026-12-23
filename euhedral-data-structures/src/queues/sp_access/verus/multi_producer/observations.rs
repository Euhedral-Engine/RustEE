// verus: proven
//! Each producer keeps a receipt for its own Acquire. A later tail write preserves that evidence.

use crate::queues::sp_access::verus::{MpTailHistory, TicketEvidence};
use crate::queues::verus::growing_physical::tickets::{Ticket, TicketInstance, TicketNext};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Entry = (TicketEvidence, int);
type Stored = (Ticket, GhostVarAuth<Entry>);
pub(in crate::queues) type ReadLog = (TicketNext, Map<int, Stored>);
pub(in crate::queues) type TailRead = (Ticket, GhostVar<Entry>);

pub(in crate::queues) open spec fn issued(receipt: TailRead, log: TicketInstance) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn stored_at(
    value: Stored, index: int, log: TicketInstance, tail: AtomicPointsTo<i64>, positions: MpTailHistory,
) -> bool {
    let (read, position) = value.1@;
    let stamp = read.observation().stamp;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& read.recorded(tail, read.observation().seen)
    &&& positions.positions().contains_key(stamp)
    &&& positions.positions()[stamp] == position
}

pub(in crate::queues) open spec fn recorded(
    entries: ReadLog, log: TicketInstance, tail: AtomicPointsTo<i64>, positions: MpTailHistory,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && stored_at(entries.1[i], i, log, tail, positions)
}

pub(in crate::queues) proof fn register(
    tracked entries: &mut ReadLog, tracked log: &TicketInstance,
    tail: AtomicPointsTo<i64>, positions: MpTailHistory, read: TicketEvidence,
) -> (tracked out: TailRead)
    requires
        recorded(*old(entries), *log, tail, positions),
        read.recorded(tail, read.observation().seen),
        positions.positions().contains_key(read.observation().stamp),
    ensures
        recorded(*final(entries), *log, tail, positions),
        issued(out, *log), out.1@ == (read, positions.positions()[read.observation().stamp]),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((read, positions.positions()[read.observation().stamp]));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && stored_at(entries.1[j], j, *log, tail, positions) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate(
    tracked entries: &mut ReadLog, tracked log: &TicketInstance, tracked receipt: &TailRead,
    tail: AtomicPointsTo<i64>, positions: MpTailHistory, seen: ThreadView,
)
    requires
        recorded(*old(entries), *log, tail, positions), issued(*receipt, *log),
        seen.contains(receipt.1@.0.observation().seen),
    ensures
        recorded(*final(entries), *log, tail, positions),
        receipt.1@.0.recorded(tail, seen),
        positions.positions().contains_key(receipt.1@.0.observation().stamp),
        positions.positions()[receipt.1@.0.observation().stamp] == receipt.1@.1,
{
    let index = receipt.0.element().0;
    log.observe(receipt.0.element(), &mut entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
    tail.get_timestamp_monotonic(seen, receipt.1@.0.observation().seen);
}

pub(in crate::queues) proof fn preserve(
    entries: ReadLog, log: TicketInstance, before: AtomicPointsTo<i64>, prior: MpTailHistory,
    after: AtomicPointsTo<i64>, current: MpTailHistory, view: ThreadView, seen: ThreadView,
    ticket: i64, next: i64, operation: UpdateData, position: int,
)
    requires
        recorded(entries, log, before, prior), prior.valid(before),
        prior.tip() == operation.load_timestamp,
        current.positions() == prior.positions().insert(operation.load_timestamp + 1, position),
        update_success(before, after, view, seen, ticket, next, Ordering::AcqRel, operation),
    ensures recorded(entries, log, after, current),
{
    prior.positions_cover(before);
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && stored_at(entries.1[i], i, log, after, current) by {
        assert(entries.1.contains_key(i));
        let (sample, _) = entries.1[i].1@;
        let read = sample.observation();
        assert(before.hist().contains_timestamp(read.stamp));
        assert(read.stamp <= prior.tip());
        assert(before.hist().get(read.stamp) == after.hist().get(read.stamp));
        assert(sample.recorded(after, read.seen));
    };
}

} // verus!
