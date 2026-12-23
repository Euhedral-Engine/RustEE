// verus: proven
//! Supplies the original permissions for precisely the unvisited suffix.

use crate::queues::chunk::compact_allocation::compact_payload_word;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::tagged_allocation::tagged_vacancy;
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{CompactPointer, EMPTY, FULL, PointerSlot, TaggedSlot};
use crate::queues::core::assembly::activation::physical::physical_cells;
use crate::queues::verus::bounded_physical::terminal::{
    TerminalParts, prepare_terminal, prepare_terminal_claimed, terminal_valid,
};
use crate::queues::verus::bounded_physical::{
    PhysicalInterval, PhysicalKey, PhysicalParts, PhysicalReader, agrees_with_window,
    physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
use std::ptr;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

pub(in crate::queues::chunk) type TaggedParts<T> = TerminalParts<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8>;
pub(in crate::queues::chunk) type TaggedKey<T> = PhysicalKey<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8>;
pub(in crate::queues::chunk) type CompactParts<T> = TerminalParts<compact::PublicationParts<T>, (), *mut u8>;
pub(in crate::queues::chunk) type CompactKey<T> = PhysicalKey<compact::PublicationParts<T>, (), *mut u8>;

#[allow(dead_code, reason = "the terminal permissions are erased")]
#[verifier::reject_recursive_types(T)]
pub tracked struct TaggedTerminal<T> {
    pub(super) ghost key: TaggedKey<T>,
    pub(super) tracked state: TaggedParts<T>,
}

#[allow(dead_code, reason = "the terminal permissions are erased")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactTerminal<T> {
    pub(super) ghost key: CompactKey<T>,
    pub(super) tracked state: CompactParts<T>,
}

pub(in crate::queues::chunk) open spec fn tagged_key<T>(slots: Seq<TaggedSlot<T>>, key: TaggedKey<T>) -> bool {
    &&& key.window.cells == physical_cells(slots, |slot: TaggedSlot<T>| slot.bounded_word())
    &&& key.vacancy == EMPTY
    &&& key.payload == (|word: u8| word == FULL)
    &&& key.records == (|i: usize, part: tagged::PublicationParts<T>, point: AtomicPointsTo<u8>, receipt: FrontMessage<u8>|
        tagged::records(slots, i, part, point, receipt))
    &&& key.vacant == (|i: usize, right: tagged::Vacancy<T>, view: ThreadView| tagged_vacancy(slots, i, right, view))
}

pub(in crate::queues::chunk) open spec fn compact_key<T: CompactPointer>(slots: Seq<PointerSlot<T>>, key: CompactKey<T>) -> bool {
    &&& key.window.cells == physical_cells(slots, |slot: PointerSlot<T>| slot.bounded_word())
    &&& key.vacancy == ptr::null_mut::<u8>()
    &&& key.payload == compact_payload_word()
    &&& key.records == (|i: usize, part: compact::PublicationParts<T>, point: AtomicPointsTo<*mut u8>, receipt: FrontMessage<*mut u8>|
        compact::records(slots, i, part, point, receipt))
}


/// Every unvisited cell has one word right and one publication or vacancy.
pub(in crate::queues::chunk) open spec fn remaining_from<R, E, V>(key: PhysicalKey<R,E,V>, state: TerminalParts<R,E,V>, first: int) -> bool {
    let publication = state.3@.0;
    &&& 0 <= first <= key.window.cells.len() <= usize::MAX
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> first <= i < key.window.cells.len()
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==> state.0.contains_key(i) && !publication.contains_key(i)
    &&& forall |ticket: int| #[trigger] state.1.contains_key(ticket) <==> {
        let index = key.index(ticket);
        state.0.contains_key(index) && publication.contains_key(index) && publication[index].0 == ticket
    }
}

pub(in crate::queues::chunk) proof fn advance_scan<R,E,V>(
    key: PhysicalKey<R,E,V>, before: TerminalParts<R,E,V>, after: TerminalParts<R,E,V>,
    index: usize, seen: ThreadView,
)
    requires
        remaining_from(key, before, index as int), index < key.window.cells.len(),
        terminal_valid(key, before, seen),
        after.0 == before.0.remove(index), after.3 == before.3,
        if before.3@.0.contains_key(index) {
            &&& after.1 == before.1.remove(before.3@.0[index].0)
            &&& after.2 == before.2
        } else {
            &&& after.1 == before.1
            &&& after.2 == before.2.remove(index)
        },
    ensures remaining_from(key, after, index + 1),
{
    let publication = before.3@.0;
    assert forall |ticket: int| #[trigger] after.1.contains_key(ticket) <==> {
        let cell = key.index(ticket);
        after.0.contains_key(cell) && publication.contains_key(cell) && publication[cell].0 == ticket
    } by {
        let cell = key.index(ticket);
        if publication.contains_key(index) {
            let removed = publication[index].0;
            assert(before.0.contains_key(index));
            let point = before.0[index].0;
            assert(point.hist().is_max_timestamp(publication[index].1.stamp));
            assert(key.index(removed) == index);
            if ticket != removed && cell == index {
                assert(publication[cell].0 != ticket);
            }
        } else if cell == index {
            assert(!publication.contains_key(cell));
        }
    };
}
pub(in crate::queues::chunk) proof fn prepare_complete<R: Objective, E: Objective, V>(
    key: PhysicalKey<R,E,V>, tracked parts: PhysicalParts<R,E,V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R,E,V>)
    requires
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed(),
        Window::from_parts(parts.0).reservation().is_none(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen), remaining_from(key, state, 0),
        state.1 == Window::from_parts(parts.0).rights,
{
    physical_parts_valid(key, parts);
    parts.1.1.1.0.0.agree(&reader);
    let ghost prior = Window::from_parts(parts.0);
    let ghost publication = parts.1.1.0@;
    let tracked state = prepare_terminal(key, parts, reader, seen);
    assert forall |ticket: int| #[trigger] state.1.contains_key(ticket) <==> {
        let index = key.index(ticket);
        state.0.contains_key(index) && publication.contains_key(index) && publication[index].0 == ticket
    } by {
        let index = key.index(ticket);
        if publication.contains_key(index) {
            assert(agrees_with_window(key, prior, state.0, publication, index));
            assert(prior.claim.is_none());
            assert(prior.first() <= publication[index].0 < prior.end());
        }
    };
    state
}

/// `prepare_complete` for a reader that still holds its claim: the claimed ticket's right is supplied.
pub(in crate::queues::chunk) proof fn prepare_complete_claimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R,E,V>, tracked parts: PhysicalParts<R,E,V>,
    tracked reader: PhysicalReader, seen: ThreadView, tracked right: R,
) -> (tracked state: TerminalParts<R,E,V>)
    requires
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, reader@.claimed(), !reader@.loaned(),
        Window::from_parts(parts.0).reservation().is_none(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
        ({
            let index = key.index(reader@.ticket - 1);
            (key.records)(index, right, parts.1.0[index].0, parts.1.1.0@[index].1)
        }),
    ensures
        terminal_valid(key, state, seen), remaining_from(key, state, 0),
        state.1 == Window::from_parts(parts.0).rights.insert(
            reader@.ticket - 1, (right, Ghost(parts.1.1.0@[key.index(reader@.ticket - 1)].1.stamp))),
{
    physical_parts_valid(key, parts);
    parts.1.1.1.0.0.agree(&reader);
    let ghost prior = Window::from_parts(parts.0);
    let ghost publication = parts.1.1.0@;
    let ghost claimed = reader@.ticket - 1;
    let tracked state = prepare_terminal_claimed(key, parts, reader, seen, right);
    assert forall |ticket: int| #[trigger] state.1.contains_key(ticket) <==> {
        let index = key.index(ticket);
        state.0.contains_key(index) && publication.contains_key(index) && publication[index].0 == ticket
    } by {
        let index = key.index(ticket);
        if publication.contains_key(index) {
            assert(agrees_with_window(key, prior, state.0, publication, index));
            if publication[index].0 != claimed {
                assert(prior.first() <= publication[index].0 < prior.end());
            }
        }
        if ticket == claimed {
            assert(publication.contains_key(key.index(claimed)));
        }
    };
    state
}

} // verus!
