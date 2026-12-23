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

pub(in crate::queues) open spec fn terminal_valid<R, E, V>(
    key: PhysicalKey<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView,
) -> bool {
    let (publication, vacancy_floor) = state.3@;
    forall |index: usize| state.0.contains_key(index) ==> {
        let (point, empty) = #[trigger] state.0[index];
        &&& index < key.window.cells.len()
        &&& point.loc() == key.window.cells[index as int]
        &&& if publication.contains_key(index) {
            let (ticket, full) = publication[index];
            &&& key.index(ticket) == index
            &&& state.1.contains_key(ticket)
            &&& state.1[ticket].1@ == full.stamp
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& (key.payload)(full.word)
            &&& full.word != key.vacancy
            &&& (key.records)(index, state.1[ticket].0, point, full)
            &&& seen.contains(full.message)
        } else {
            &&& point.hist().is_max_timestamp(empty@.0)
            &&& point.hist().get_value(empty@.0) == Some(key.vacancy)
            &&& state.2.contains_key(index)
            &&& (key.vacant)(index, state.2[index], vacancy_floor(index))
            &&& seen.contains(vacancy_floor(index))
        }
    }
}

/// Prepares the owned contents from an exclusively consumed invariant.
pub(in crate::queues) proof fn prepare_terminal<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0).reservation().is_none(),
        reader.id() == key.reader, !reader@.claimed(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen), state.0 == parts.1.0,
        state.1 == Window::from_parts(parts.0).rights,
        state.2 == parts.1.1.1.1,
        state.3@.0 == parts.1.1.0@,
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publication), ((authority, _), empty)))) = parts;
    authority.agree(&reader);
    let tracked window = Window::unpack(words, key.window);
    let ghost prior = window;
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
            &&& state.1.contains_key(ticket)
            &&& state.1[ticket].1@ == full.stamp
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& (key.payload)(full.word)
            &&& full.word != key.vacancy
            &&& (key.records)(i, state.1[ticket].0, point, full)
            &&& seen.contains(full.message)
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
            assert(prior.first() <= publication[i].0 < prior.end());
            assert(prior.rights.contains_key(publication[i].0));
        } else {
            assert(empty.contains_key(i));
        }
    };
    state
}

/// Prepares the owned contents when the reader still holds its claim on the ticket before its first, given back
/// to the shared custody with no loan out. The claimed ticket's payload right is held outside the window, so
/// the caller supplies it, together with the fact that it is the right the cell's publication records.
pub(in crate::queues) proof fn prepare_terminal_claimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: PhysicalReader, seen: ThreadView, tracked right: R,
) -> (tracked state: TerminalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0).reservation().is_none(),
        reader.id() == key.reader, reader@.claimed(), !reader@.loaned(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
        ({
            let index = key.index(reader@.ticket - 1);
            (key.records)(index, right, parts.1.0[index].0, parts.1.1.0@[index].1)
        }),
    ensures
        terminal_valid(key, state, seen), state.0 == parts.1.0,
        state.1 == Window::from_parts(parts.0).rights.insert(
            reader@.ticket - 1, (right, Ghost(parts.1.1.0@[key.index(reader@.ticket - 1)].1.stamp))),
        state.2 == parts.1.1.1.1,
        state.3@.0 == parts.1.1.0@,
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publication), ((authority, loan), empty)))) = parts;
    authority.agree(&reader);
    let tracked window = Window::unpack(words, key.window);
    let ghost prior = window;
    let ghost claimed = reader@.ticket - 1;
    let ghost claimed_index = key.index(claimed);
    let ghost vacancy_floor = |i: usize| if prior.retired.contains_key(i as int) {
        cells[i].1@.1
    } else {
        key.initial
    };
    let ghost stamp = publication[claimed_index].1.stamp;
    let tracked mut rights = window.rights;
    rights.tracked_insert(claimed, (right, Ghost(stamp)));
    let tracked state = (cells, rights, empty, Ghost((publication, vacancy_floor)));
    assert forall |i: usize| state.0.contains_key(i) implies {
        let (point, vacant) = #[trigger] state.0[i];
        &&& i < key.window.cells.len()
        &&& point.loc() == key.window.cells[i as int]
        &&& if publication.contains_key(i) {
            let (ticket, full) = publication[i];
            &&& key.index(ticket) == i
            &&& state.1.contains_key(ticket)
            &&& state.1[ticket].1@ == full.stamp
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& (key.payload)(full.word)
            &&& full.word != key.vacancy
            &&& (key.records)(i, state.1[ticket].0, point, full)
            &&& seen.contains(full.message)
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
            if publication[i].0 != claimed {
                assert(prior.first() <= publication[i].0 < prior.end());
                assert(prior.rights.contains_key(publication[i].0));
            } else {
                assert(i == claimed_index);
            }
        } else {
            assert(empty.contains_key(i));
        }
    };
    state
}

/// Takes one original word permission together with its only payload or vacancy right.
pub(in crate::queues) proof fn take_terminal<R, E, V>(
    key: PhysicalKey<R, E, V>, tracked state: TerminalParts<R, E, V>, index: usize, seen: ThreadView,
) -> (tracked out: (TerminalParts<R, E, V>, AtomicPointsTo<V>, Ghost<nat>, Result<R, E>))
    requires terminal_valid(key, state, seen), state.0.contains_key(index),
    ensures
        terminal_valid(key, out.0, seen), out.0.0 == state.0.remove(index),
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
            &&& out.1.hist().get_value(out.2@) == Some(key.vacancy)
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
        assert forall |i: usize| cells.contains_key(i) && #[trigger] publication.contains_key(i) implies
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

} // verus!
