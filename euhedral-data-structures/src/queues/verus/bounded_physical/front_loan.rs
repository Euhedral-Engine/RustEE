// verus: proven
//! The claimed front's word permission can be lent without lending the producer's cells.

pub(in crate::queues) mod shared;

use super::live::{LiveInterval, LiveParts, claimed_front, live_parts_valid};
use super::{CellHistory, PhysicalKey, PhysicalReader, distinct_slots, physical_parts_valid};
use crate::queues::consumer_reader::FrontClaim;
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::Objective;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

pub(in crate::queues) tracked struct FrontWordLoan<V> {
    cell: CellHistory<V>,
    ghost reader: Loc,
    ghost ticket: int,
    ghost claim: FrontClaim,
    ghost message: FrontMessage<V>,
}

impl<V> FrontWordLoan<V> {
    pub(in crate::queues) closed spec fn cell(self) -> CellHistory<V> { self.cell }
    pub(in crate::queues) closed spec fn message(self) -> FrontMessage<V> { self.message }

    pub(in crate::queues) closed spec fn matches(self, reader: PhysicalReader) -> bool {
        &&& self.reader == reader.id()
        &&& self.ticket + 1 == reader@.ticket
        &&& reader@.claim == Some(self.claim)
        &&& self.claim.slot == self.cell.0.loc()
        &&& self.claim.stamp == self.message.stamp
    }

    pub(in crate::queues) proof fn borrow_point<'a>(tracked &'a self) -> (tracked point: &'a AtomicPointsTo<V>)
        ensures *point == self.cell().0,
    {
        &self.cell.0
    }

    pub(in crate::queues) proof fn into_cell(tracked self) -> (tracked cell: CellHistory<V>)
        ensures cell == self.cell(),
    {
        self.cell
    }
}

pub(in crate::queues) open spec fn with_front<R, E, V>(
    rest: LiveParts<R, E, V>, index: usize, cell: CellHistory<V>,
) -> LiveParts<R, E, V> {
    ((rest.0.0, (rest.0.1.0.insert(index, cell), rest.0.1.1)), rest.1)
}

pub(in crate::queues) proof fn withdraw<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked reader: &PhysicalReader,
) -> (tracked out: (LiveParts<R, E, V>, FrontWordLoan<V>))
    requires LiveInterval::inv(key, live), reader.id() == key.reader, reader@.claimed(),
    ensures
        out.1.matches(*reader), live.0.1.1.1.0@ == reader@,
        ({
            let ticket = reader@.ticket - 1;
            let index = key.index(ticket);
            let window = Window::from_parts(live.0.0);
            let cell = out.1.cell();
            let full = out.1.message();
            &&& out.0 == ((live.0.0, (live.0.1.0.remove(index), live.0.1.1)), live.1)
            &&& !out.0.0.1.0.contains_key(index)
            &&& with_front(out.0, index, cell) == live
            &&& cell == live.0.1.0[index]
            &&& cell.0.loc() == key.window.cells[index as int]
            &&& reader@.claim.unwrap().stamp == full.stamp
            &&& reader@.claim.unwrap().history == (key.claim_history)(cell.0)
            &&& cell.0.hist().is_max_timestamp(full.stamp)
            &&& cell.0.hist().get(full.stamp) == Some((full.word, full.message))
            &&& forall |rear: int| window.first() <= rear <= window.end()
                ==> #[trigger] key.index(rear) != index
        }),
{
    let ghost before = live;
    let full = claimed_front(key, &live, reader);
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let ghost window = Window::from_parts(live.0.0);
    let ghost ticket = reader@.ticket - 1;
    let ghost index = key.index(ticket);
    assert(window.claim.is_some());
    assert(window.first() == reader@.ticket);
    assert(ticket == window.head_ticket() + window.cleared);
    assert forall |rear: int| window.first() <= rear <= window.end()
        implies #[trigger] key.index(rear) != index by {
        distinct_slots(key, ticket, rear);
    }
    let tracked ((positions, (mut cells, publication)), actors) = live;
    let tracked cell = cells.tracked_remove(index);
    assert(cells.insert(index, cell) =~= before.0.1.0);
    (((positions, (cells, publication)), actors), FrontWordLoan {
        cell, reader: reader.id(), ticket, claim: reader@.claim.unwrap(), message: full,
    })
}

pub(in crate::queues) proof fn restore<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked rest: LiveParts<R, E, V>,
    tracked reader: &PhysicalReader, tracked loan: FrontWordLoan<V>,
) -> (tracked live: LiveParts<R, E, V>)
    requires
        reader.id() == key.reader, loan.matches(*reader),
        !rest.0.1.0.contains_key(key.index(reader@.ticket - 1)),
        LiveInterval::inv(key, with_front(rest, key.index(reader@.ticket - 1), loan.cell())),
    ensures
        live == with_front(rest, key.index(reader@.ticket - 1), loan.cell()),
        LiveInterval::inv(key, live),
{
    let tracked ((positions, (mut cells, publication)), actors) = rest;
    cells.tracked_insert(key.index(reader@.ticket - 1), loan.cell);
    ((positions, (cells, publication)), actors)
}

} // verus!
