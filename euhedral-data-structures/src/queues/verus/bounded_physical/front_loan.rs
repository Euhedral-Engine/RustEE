// verus: proven
//! The claimed front's word permission can be lent without lending the producer's cells.

pub(in crate::queues) mod shared;

use super::live::{LiveInterval, LiveParts, assemble, claimed_front, live_parts_valid};
use super::{
    CellHistory, PhysicalInvariant, PhysicalKey, PhysicalReader, distinct_slots,
    physical_parts_valid, validate_physical_parts,
};
use crate::queues::consumer_reader::FrontClaim;
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::Objective;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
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

    /// A loan follows the reader's identity and progress, not the identity of its value.
    pub(in crate::queues) proof fn matches_same_progress(self, before: PhysicalReader, after: PhysicalReader)
        requires self.matches(before), before.id() == after.id(), before@ == after@,
        ensures self.matches(after),
    {}

    pub(in crate::queues) proof fn borrow_point<'a>(tracked &'a self) -> (tracked point: &'a AtomicPointsTo<V>)
        ensures *point == self.cell().0,
    {
        &self.cell.0
    }
}

pub(in crate::queues) proof fn withdraw<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked reader: &mut PhysicalReader,
) -> (tracked out: (LiveParts<R, E, V>, FrontWordLoan<V>))
    requires
        LiveInterval::inv(key, live), old(reader).id() == key.reader,
        old(reader)@.claimed(), !old(reader)@.loaned(),
    ensures
        LiveInterval::inv(key, out.0), out.1.matches(*final(reader)),
        out.0.0.0 == live.0.0, out.0.0.1.1.0 == live.0.1.1.0,
        out.0.0.1.1.1.1 == live.0.1.1.1.1, out.0.1 == live.1,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { loan_floor: Some(out.1.cell().1@), ..old(reader)@ }),
        ({
            let ticket = old(reader)@.ticket - 1;
            let index = key.index(ticket);
            let window = Window::from_parts(live.0.0);
            let cell = out.1.cell();
            let full = out.1.message();
            &&& live.0.1.0.contains_key(index)
            &&& out.0.0.1.0 == live.0.1.0.remove(index)
            &&& forall |rear: int| window.first() <= rear <= window.end()
                ==> #[trigger] key.index(rear) != index
            &&& out.0.0.1.1.1.0.1@ == Some((index, cell))
            &&& cell == live.0.1.0[index]
            &&& cell.0.loc() == key.window.cells[index as int]
            &&& old(reader)@.claim.unwrap().stamp == full.stamp
            &&& old(reader)@.claim.unwrap().history == (key.claim_history)(cell.0)
            &&& cell.0.hist().is_max_timestamp(full.stamp)
            &&& cell.0.hist().get(full.stamp) == Some((full.word, full.message))
        }),
{
    let full = claimed_front(key, &live, reader);
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let ghost window = Window::from_parts(live.0.0);
    let ghost ticket = reader@.ticket - 1;
    let ghost index = key.index(ticket);
    let tracked ((positions, (mut cells, (publication, ((mut authority, _), vacant)))), (writer, (parked, journal))) = live;
    authority.agree(reader);
    let tracked cell = cells.tracked_remove(index);
    assert(cells.insert(index, cell) =~= live.0.1.0);
    let ghost previous = reader@;
    authority.update(reader, super::ReaderProgress { loan_floor: Some(cell.1@), ..previous });
    assert(window.first() == reader@.ticket);
    assert(ticket == window.head_ticket() + window.cleared);
    assert forall |rear: int| window.first() <= rear <= window.end()
        implies #[trigger] key.index(rear) != index by {
        distinct_slots(key, ticket, rear);
    }
    let tracked parts = (positions, (cells, (publication, ((authority, Ghost(Some((index, cell)))), vacant))));
    validate_physical_parts(key, parts);
    let tracked rest = assemble(key, parts, writer, parked, journal);
    (rest, FrontWordLoan {
        cell, reader: reader.id(), ticket, claim: reader@.claim.unwrap(), message: full,
    })
}

pub(in crate::queues) proof fn restore<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked rest: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked loan: FrontWordLoan<V>,
) -> (tracked live: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, rest),
        old(reader).id() == key.reader, old(reader)@.loaned(), loan.matches(*old(reader)),
        rest.0.1.1.1.0.1@ == Some((key.index(old(reader)@.ticket - 1), loan.cell())),
    ensures
        LiveInterval::inv(key, live), live.0.1.1.1.0.1@.is_none(),
        live.0.0 == rest.0.0, live.0.1.1.0 == rest.0.1.1.0,
        live.0.1.1.1.1 == rest.0.1.1.1.1, live.1 == rest.1,
        live.0.1.1.1.0.0@ == final(reader)@,
        live.0.1.0 == rest.0.1.0.insert(key.index(old(reader)@.ticket - 1), loan.cell()),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { loan_floor: None, ..old(reader)@ }),
{
    live_parts_valid(key, rest);
    physical_parts_valid(key, rest.0);
    let tracked ((positions, (mut cells, (publication, ((mut authority, _), vacant)))), (writer, (parked, journal))) = rest;
    authority.agree(reader);
    cells.tracked_insert(key.index(reader@.ticket - 1), loan.cell);
    let ghost previous = reader@;
    authority.update(reader, super::ReaderProgress { loan_floor: None, ..previous });
    let tracked parts = (positions, (cells, (publication, ((authority, Ghost(None)), vacant))));
    validate_physical_parts(key, parts);
    assemble(key, parts, writer, parked, journal)
}

/// Borrows the current word from the same invariant that owns producer custody.
pub(in crate::queues) proof fn withdraw_current<R: Objective, E: Objective, V>(
    tracked shared: &PhysicalInvariant<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &mut PhysicalReader,
) -> (tracked loan: FrontWordLoan<V>)
    requires
        shared.is_bounded(),
        old(reader).id() == shared.constant().reader, old(reader)@.claimed(), !old(reader)@.loaned(),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { loan_floor: Some(loan.cell().1@), ..old(reader)@ }),
        loan.matches(*final(reader)),
        loan.cell().0.loc() == old(reader)@.claim.unwrap().slot,
        old(reader)@.claim.unwrap().history == (shared.constant().claim_history)(loan.cell().0),
        loan.cell().0.hist().is_max_timestamp(loan.message().stamp),
        loan.cell().0.hist().get(loan.message().stamp) == Some((loan.message().word, loan.message().message)),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant();
    let ghost skey = shared.spsc_key();
    let tracked loan;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => state => {
        let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(state, skey);
        let tracked (rest, front) = withdraw(key, live, reader);
        state = crate::queues::verus::growing_spsc::spsc_bounded(key, rest);
        loan = front;
    });
    loan
}


/// Restores the original permission before the consumer can mutate or park the front.
pub(in crate::queues) proof fn restore_current<R: Objective, E: Objective, V>(
    tracked shared: &PhysicalInvariant<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &mut PhysicalReader, tracked loan: FrontWordLoan<V>,
)
    requires
        shared.is_bounded(),
        old(reader).id() == shared.constant().reader, old(reader)@.claimed(), loan.matches(*old(reader)),
        old(reader)@.loan_floor == Some(loan.cell().1@),
        forall |word: AtomicPointsTo<V>| #[trigger] (shared.constant().claim_history)(word)
            == old(reader)@.claim.unwrap().history ==> word == loan.cell().0,
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { loan_floor: None, ..old(reader)@ }),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant();
    let ghost skey = shared.spsc_key();
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => state => {
        let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(state, skey);
        live_parts_valid(key, live);
        physical_parts_valid(key, live.0);
        live.0.1.1.1.0.0.agree(reader);
        let (index, entry) = live.0.1.1.1.0.1@.unwrap();
        let window = Window::from_parts(live.0.0);
        assert(window.first() == reader@.ticket);
        assert(index == key.index(reader@.ticket - 1));
        assert((key.claim_history)(entry.0) == reader@.claim.unwrap().history);
        assert(entry.0 == loan.cell().0);
        assert(entry.1@ == loan.cell().1@);
        assert(entry.1 == loan.cell().1);
        state = crate::queues::verus::growing_spsc::spsc_bounded(key, restore(key, live, reader, loan));
    });
}

} // verus!
