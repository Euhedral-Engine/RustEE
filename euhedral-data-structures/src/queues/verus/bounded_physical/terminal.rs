// verus: proven
//! Consume the physical slot rights for exclusive cleanup.

use super::{
    CellHistory, PhysicalInterval, PhysicalKey, PhysicalParts, PhysicalReader, Publications,
    agrees_with_window, cell_valid, current, physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::Window;
use vstd::invariant::InvariantPredicate;

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type TerminalParts<R, E, V> = (
    Map<usize, CellHistory<V>>, Map<int, (R, Ghost<nat>)>, Map<usize, E>,
    Ghost<(Publications<V>, spec_fn(usize) -> ThreadView)>,
);

/// Every cell of the terminal state holds its word permission and its payload or vacancy right. The ticket
/// `held` is the one exception: the reader claimed it, and its right is not among the window's rights, so
/// only the word facts are stated for its cell.
pub(in crate::queues) open spec fn terminal_valid<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView, held: Option<int>,
) -> bool {
    scannable(key, state, seen, held, |_: V| false)
}

/// A final scan also accepts a visible link marker with the original vacant
/// payload right. No marker can stand in for a pending item.
pub(in crate::queues) open spec fn scannable<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView, held: Option<int>,
    link: spec_fn(V) -> bool,
) -> bool {
    forall |index: usize| #![trigger state.0[index]] state.0.contains_key(index) ==>
        scannable_cell(key, state, seen, held, link, index)
}

pub(in crate::queues) open spec fn scannable_cell<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView, held: Option<int>,
    link: spec_fn(V) -> bool, index: usize,
) -> bool {
    let (publication, vacancy_floor) = state.3@;
    let (point, empty) = state.0[index];
    &&& index < key.window.cells.len()
    &&& point.loc() == key.window.cells[index as int]
    &&& if publication.contains_key(index) {
        let (ticket, full) = publication[index];
        &&& key.index(ticket) == index
        &&& point.hist().is_max_timestamp(full.stamp)
        &&& point.hist().get(full.stamp) == Some((full.word, full.message))
        &&& (key.payload)(full.word)
        &&& full.word != key.vacancy
        &&& seen.contains(full.message)
        &&& held != Some(ticket) ==> {
            &&& state.1.contains_key(ticket)
            &&& state.1[ticket].1@ == full.stamp
            &&& (key.records)(index, state.1[ticket].0, point, full)
        }
    } else {
        &&& point.hist().is_max_timestamp(empty@.0)
        &&& point.hist().get_value(empty@.0) matches Some(word) && (
            word == key.vacancy ||
            (link(word) && !(key.payload)(word) && seen.contains(point.hist().thread_view(empty@.0)))
        )
        &&& state.2.contains_key(index)
        &&& (key.vacant)(index, state.2[index], vacancy_floor(index))
        &&& seen.contains(vacancy_floor(index))
    }
}

/// A bounded scan has no markers and satisfies the same scanner contract.
pub(in crate::queues) proof fn scan_bounded<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView, held: Option<int>,
    link: spec_fn(V) -> bool,
)
    requires terminal_valid(key, state, seen, held),
    ensures scannable(key, state, seen, held, link),
{
}

/// The cell of the held ticket is among the terminal cells, and the reader's claim records exactly its word.
pub(in crate::queues) open spec fn held_cell<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, ticket: int,
) -> bool {
    let index = key.index(ticket);
    &&& state.0.contains_key(index)
    &&& state.3@.0.contains_key(index)
    &&& state.3@.0[index].0 == ticket
}

/// Prepares the owned contents of cells and rights, with the claimed ticket of a claiming reader as the exception.
proof fn prepare_cells<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0).reservation().is_none(),
        reader.id() == key.reader, !reader@.taken, !reader@.front_parked, reader@.claimed() ==> !reader@.loaned(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen, if reader@.claimed() { Some(reader@.ticket - 1) } else { None }),
        state.0 == parts.1.0,
        state.1 == Window::from_parts(parts.0).rights,
        state.2 == parts.1.1.1.1,
        state.3@.0 == parts.1.1.0@,
        reader@.claimed() ==> {
            &&& held_cell(key, state, reader@.ticket - 1)
            &&& reader@.claim.unwrap().history == (key.claim_history)(state.0[key.index(reader@.ticket - 1)].0)
        },
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publication), ((authority, _), empty)))) = parts;
    authority.agree(&reader);
    let tracked window = Window::unpack(words, key.window);
    let ghost prior = window;
    let ghost held = if reader@.claimed() { Some(reader@.ticket - 1) } else { None };
    let ghost vacancy_floor = |i: usize| if prior.retired.contains_key(i as int) {
        cells[i].1@.1
    } else {
        key.initial
    };
    let tracked state = (cells, window.rights, empty, Ghost((publication, vacancy_floor)));
    assert forall |i: usize| state.0.contains_key(i) implies {
        let (point, vacant) = #[trigger] state.0[i];
        &&& i < key.window.cells.len()
        &&& point.loc() == key.window.cells[i as int]
        &&& if publication.contains_key(i) {
            let (ticket, full) = publication[i];
            &&& key.index(ticket) == i
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& (key.payload)(full.word)
            &&& full.word != key.vacancy
            &&& seen.contains(full.message)
            &&& held != Some(ticket) ==> {
                &&& state.1.contains_key(ticket)
                &&& state.1[ticket].1@ == full.stamp
                &&& (key.records)(i, state.1[ticket].0, point, full)
            }
        } else {
            &&& point.hist().is_max_timestamp(vacant@.0)
            &&& point.hist().get_value(vacant@.0) == Some(key.vacancy)
            &&& state.2.contains_key(i)
            &&& (key.vacant)(i, state.2[i], vacancy_floor(i))
            &&& seen.contains(vacancy_floor(i))
        }
    } by {
        assert(cell_valid(key, i, cells[i], current(publication, i), reader@.seen));
        if publication.contains_key(i) {
            assert(agrees_with_window(key, prior, cells, publication, i));
            if held != Some(publication[i].0) {
                assert(prior.first() <= publication[i].0 < prior.end());
                assert(prior.rights.contains_key(publication[i].0));
            }
        } else {
            assert(empty.contains_key(i));
        }
    };
    state
}

/// Prepares the owned contents from an exclusively consumed invariant whose reader holds no claim.
pub(in crate::queues) proof fn prepare_terminal<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0).reservation().is_none(),
        reader.id() == key.reader, !reader@.claimed(), !reader@.taken, !reader@.front_parked,
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen, None), state.0 == parts.1.0,
        state.1 == Window::from_parts(parts.0).rights,
        state.2 == parts.1.1.1.1,
        state.3@.0 == parts.1.1.0@,
{
    prepare_cells(key, parts, reader, seen)
}

/// Prepares the owned contents when the reader still holds its claim on the ticket before its first, with no
/// loan out. That ticket's payload right is held outside the window, so the state names it as the exception
/// and holds only its word permission.
pub(in crate::queues) proof fn prepare_terminal_claimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0).reservation().is_none(),
        reader.id() == key.reader, reader@.claimed(), !reader@.taken, !reader@.front_parked, !reader@.loaned(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen, Some(reader@.ticket - 1)), state.0 == parts.1.0,
        state.1 == Window::from_parts(parts.0).rights,
        state.2 == parts.1.1.1.1,
        state.3@.0 == parts.1.1.0@,
        held_cell(key, state, reader@.ticket - 1),
        reader@.claim.unwrap().history == (key.claim_history)(state.0[key.index(reader@.ticket - 1)].0),
{
    prepare_cells(key, parts, reader, seen)
}

/// Takes one original word permission together with its only payload or vacancy right. The cell is not the
/// held ticket's.
pub(in crate::queues) proof fn take_terminal<R, E, V>(
    key: PhysicalKey<R, E, V>, tracked state: TerminalParts<R, E, V>, index: usize, seen: ThreadView,
    held: Option<int>, link: spec_fn(V) -> bool,
) -> (tracked out: (TerminalParts<R, E, V>, AtomicPointsTo<V>, Ghost<nat>, Result<R, E>))
    requires
        scannable(key, state, seen, held, link), state.0.contains_key(index),
        state.3@.0.contains_key(index) ==> held != Some(state.3@.0[index].0),
    ensures
        scannable(key, out.0, seen, held, link), out.0.0 == state.0.remove(index),
        out.0.3 == state.3, out.1 == state.0[index].0,
        out.1.hist().is_max_timestamp(out.2@),
        out.3 matches Ok(full) ==> {
            let receipt = state.3@.0[index].1;
            &&& state.3@.0.contains_key(index)
            &&& out.2@ == receipt.stamp
            &&& full == state.1[state.3@.0[index].0].0
            &&& out.0.1 == state.1.remove(state.3@.0[index].0)
            &&& out.0.2 == state.2
            &&& (key.records)(index, full, out.1, receipt)
            &&& seen.contains(receipt.message)
        },
        out.3 matches Err(empty) ==> {
            &&& !state.3@.0.contains_key(index)
            &&& out.2@ == state.0[index].1@.0
            &&& empty == state.2[index]
            &&& out.1.hist().get_value(out.2@) matches Some(word) && (
                word == key.vacancy ||
                (link(word) && !(key.payload)(word) && seen.contains(out.1.hist().thread_view(out.2@)))
            )
            &&& out.0.1 == state.1
            &&& out.0.2 == state.2.remove(index)
            &&& (key.vacant)(index, empty, (state.3@.1)(index))
            &&& seen.contains((state.3@.1)(index))
        },
{
    let tracked (mut cells, mut full, mut empty, metadata) = state;
    let ghost publication = metadata@.0;
    let tracked (point, stamp) = cells.tracked_remove(index);
    let tracked result;
    let ghost tip;
    if publication.contains_key(index) {
        let ghost (ticket, receipt) = publication[index];
        let tracked (right, _) = full.tracked_remove(ticket);
        result = Ok(right);
        tip = receipt.stamp;
        assert forall |i: usize| cells.contains_key(i) && #[trigger] publication.contains_key(i)
            && held != Some(publication[i].0) implies
            full.contains_key(publication[i].0) && full[publication[i].0] == state.1[publication[i].0] by {
            assert(i != index);
            assert(state.0.contains_key(i));
            let ghost cell = state.0[i];
            assert(cell.0.loc() == key.window.cells[i as int]);
            assert(key.index(publication[i].0) == i);
            assert(state.1.contains_key(publication[i].0));
            assert(key.index(ticket) == index);
            assert(publication[i].0 != ticket);
        };
    } else {
        let tracked right = empty.tracked_remove(index);
        result = Err(right);
        tip = stamp@.0;
    }
    ((cells, full, empty, metadata), point, Ghost(tip), result)
}

/// Takes the word permission of the held ticket's cell, whose payload right is held outside the state. The rest
/// has no exception left.
pub(in crate::queues) proof fn take_held<R, E, V>(
    key: PhysicalKey<R, E, V>, tracked state: TerminalParts<R, E, V>, index: usize, seen: ThreadView,
    held: int, link: spec_fn(V) -> bool,
) -> (tracked out: (TerminalParts<R, E, V>, AtomicPointsTo<V>, Ghost<nat>))
    requires
        scannable(key, state, seen, Some(held), link), state.0.contains_key(index),
        state.3@.0.contains_key(index), state.3@.0[index].0 == held,
        !state.1.contains_key(held),
    ensures
        scannable(key, out.0, seen, None, link), out.0.0 == state.0.remove(index),
        out.0.1 == state.1, out.0.2 == state.2, out.0.3 == state.3,
        out.1 == state.0[index].0,
        ({
            let receipt = state.3@.0[index].1;
            &&& out.2@ == receipt.stamp
            &&& out.1.hist().is_max_timestamp(out.2@)
            &&& out.1.hist().get(out.2@) == Some((receipt.word, receipt.message))
            &&& (key.payload)(receipt.word)
            &&& seen.contains(receipt.message)
        }),
{
    let tracked (mut cells, full, empty, metadata) = state;
    let ghost publication = metadata@.0;
    let tracked (point, _) = cells.tracked_remove(index);
    assert forall |i: usize| cells.contains_key(i) && #[trigger] publication.contains_key(i)
        implies key.index(publication[i].0) == i by {
        assert(state.0.contains_key(i));
        let ghost point = state.0[i].0;
        assert(point.hist().is_max_timestamp(publication[i].1.stamp));
    };
    assert forall |i: usize| cells.contains_key(i) && #[trigger] publication.contains_key(i)
        implies publication[i].0 != held by {
        assert(state.0.contains_key(i));
        assert(key.index(publication[i].0) == i);
        assert(key.index(held) == index);
    };
    ((cells, full, empty, metadata), point, Ghost(publication[index].1.stamp))
}

} // verus!
