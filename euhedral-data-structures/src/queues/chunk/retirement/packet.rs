// verus: proven
//! Supplies the original permissions for precisely the unvisited suffix.

use crate::queues::chunk::compact_allocation::compact_payload_word;
use crate::queues::chunk::compact_payload::CompactRead;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::tagged_allocation::tagged_vacancy;
use crate::queues::chunk::tagged_payload::ReadableValue;
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{CompactPointer, EMPTY, FULL, PointerSlot, TaggedSlot};
use crate::queues::core::assembly::activation::physical::physical_cells;
use crate::queues::verus::bounded_physical::terminal::{
    TerminalParts, held_cell, prepare_terminal, prepare_terminal_claimed, scannable, terminal_valid,
};
use crate::queues::verus::bounded_physical::{
    PhysicalInterval, PhysicalKey, PhysicalParts, PhysicalReader, agrees_with_window,
    physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{Objective, ThreadView, ViewAt};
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
    pub(super) tracked held: Option<TaggedHeld<T>>,
}

pub(in crate::queues::chunk) type TaggedHeld<T> = (Ghost<int>, ViewAt<ReadableValue<T>>);

pub(in crate::queues::chunk) open spec fn tagged_ticket<T>(held: Option<TaggedHeld<T>>) -> Option<int> {
    match held {
        Some((ticket, _)) => Some(ticket@),
        None => None,
    }
}

/// A peek keeps the only right to read this ticket's initialized cell.
pub(in crate::queues::chunk) open spec fn tagged_held_matches<T>(
    slots: Seq<TaggedSlot<T>>, key: TaggedKey<T>, state: TaggedParts<T>, held: Option<TaggedHeld<T>>, seen: ThreadView,
) -> bool {
    match held {
        None => true,
        Some((ticket, read)) => {
            let i = key.index(ticket@);
            &&& held_cell(key, state, ticket@)
            &&& seen.contains(read.thread_view())
            &&& i < slots.len()
            &&& read.value().matches(&slots[i as int], state.0[i].0)
            &&& read.value().receipt().timestamp == state.3@.0[i].1.stamp
            &&& read.value().receipt().message_view == state.3@.0[i].1.message
        },
    }
}


/// The readable value of the ticket a reader claimed and did not take, with that ticket.
#[allow(dead_code, reason = "the terminal permissions are erased")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactHeld<T: CompactPointer> {
    pub(in crate::queues::chunk) ghost ticket: int,
    pub(in crate::queues::chunk) tracked read: ViewAt<CompactRead<T>>,
}

#[allow(dead_code, reason = "the terminal permissions are erased")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactTerminal<T: CompactPointer> {
    pub(super) ghost key: CompactKey<T>,
    pub(super) tracked state: CompactParts<T>,
    pub(super) tracked held: Option<CompactHeld<T>>,
}

pub(in crate::queues::chunk) open spec fn held_ticket<T: CompactPointer>(held: Option<CompactHeld<T>>) -> Option<int> {
    match held {
        Some(h) => Some(h.ticket),
        None => None,
    }
}

/// The held readable value belongs to the word its ticket's cell holds: it is the lease of that publication.
pub(in crate::queues::chunk) open spec fn held_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, key: CompactKey<T>, state: CompactParts<T>, held: Option<CompactHeld<T>>, seen: ThreadView,
) -> bool {
    match held {
        None => true,
        Some(h) => {
            let index = key.index(h.ticket);
            &&& held_cell(key, state, h.ticket)
            &&& seen.contains(h.read.thread_view())
            &&& index < slots.len()
            &&& h.read.value().matches(&slots[index as int], state.0[index].0)
            &&& h.read.value().raw() == state.3@.0[index].1.word
            &&& h.read.value().stamp() == state.3@.0[index].1.stamp
            &&& h.read.value().required_view() == state.3@.0[index].1.message
        },
    }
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


/// Every unvisited cell has one word right and one publication or vacancy. The held ticket's payload is not
/// among the rights.
pub(in crate::queues::chunk) open spec fn remaining_from<R, E, V>(
    key: PhysicalKey<R,E,V>, state: TerminalParts<R,E,V>, first: int, held: Option<int>,
) -> bool {
    let publication = state.3@.0;
    &&& 0 <= first <= key.window.cells.len() <= usize::MAX
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> first <= i < key.window.cells.len()
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==> state.0.contains_key(i) && !publication.contains_key(i)
    &&& forall |ticket: int| #[trigger] state.1.contains_key(ticket) <==> {
        let index = key.index(ticket);
        state.0.contains_key(index) && publication.contains_key(index) && publication[index].0 == ticket
            && held != Some(ticket)
    }
}

/// One scanned cell leaves the remaining cells, and with it its right or vacancy.
pub(in crate::queues::chunk) proof fn advance_scan<R,E,V>(
    key: PhysicalKey<R,E,V>, before: TerminalParts<R,E,V>, after: TerminalParts<R,E,V>,
    index: usize, seen: ThreadView, held: Option<int>, link: spec_fn(V) -> bool,
)
    requires
        remaining_from(key, before, index as int, held), index < key.window.cells.len(),
        scannable(key, before, seen, held, link),
        after.0 == before.0.remove(index), after.3 == before.3,
        before.3@.0.contains_key(index) ==> held != Some(before.3@.0[index].0),
        if before.3@.0.contains_key(index) {
            &&& after.1 == before.1.remove(before.3@.0[index].0)
            &&& after.2 == before.2
        } else {
            &&& after.1 == before.1
            &&& after.2 == before.2.remove(index)
        },
    ensures remaining_from(key, after, index + 1, held),
{
    let publication = before.3@.0;
    assert forall |ticket: int| #[trigger] after.1.contains_key(ticket) <==> {
        let cell = key.index(ticket);
        after.0.contains_key(cell) && publication.contains_key(cell) && publication[cell].0 == ticket
            && held != Some(ticket)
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

/// The held ticket's cell leaves the remaining cells; its right was never among them.
pub(in crate::queues::chunk) proof fn advance_held<R,E,V>(
    key: PhysicalKey<R,E,V>, before: TerminalParts<R,E,V>, after: TerminalParts<R,E,V>,
    index: usize, seen: ThreadView, held: int, link: spec_fn(V) -> bool,
)
    requires
        remaining_from(key, before, index as int, Some(held)), index < key.window.cells.len(),
        scannable(key, before, seen, Some(held), link),
        before.3@.0.contains_key(index), before.3@.0[index].0 == held,
        after.0 == before.0.remove(index), after.1 == before.1, after.2 == before.2, after.3 == before.3,
    ensures remaining_from(key, after, index + 1, None),
{
    let publication = before.3@.0;
    assert(before.0.contains_key(index));
    let point = before.0[index].0;
    assert(point.hist().is_max_timestamp(publication[index].1.stamp));
    assert(key.index(held) == index);
    assert forall |ticket: int| #[trigger] after.1.contains_key(ticket) <==> {
        let cell = key.index(ticket);
        after.0.contains_key(cell) && publication.contains_key(cell) && publication[cell].0 == ticket
    } by {
        let cell = key.index(ticket);
        if after.1.contains_key(ticket) {
            assert(before.1.contains_key(ticket));
        }
        if after.0.contains_key(cell) && publication.contains_key(cell) && publication[cell].0 == ticket {
            assert(before.0.contains_key(cell));
            assert(key.index(publication[cell].0) == cell);
            assert(cell != index);
            assert(ticket != held);
        }
    };
}

pub(in crate::queues::chunk) proof fn prepare_complete<R: Objective, E: Objective, V>(
    key: PhysicalKey<R,E,V>, tracked parts: PhysicalParts<R,E,V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R,E,V>)
    requires
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed(), !reader@.taken, !reader@.front_parked,
        Window::from_parts(parts.0).reservation().is_none(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen, None), remaining_from(key, state, 0, None),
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

/// `prepare_complete` for a reader that still holds its claim: the claimed ticket is the exception.
pub(in crate::queues::chunk) proof fn prepare_complete_claimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R,E,V>, tracked parts: PhysicalParts<R,E,V>,
    tracked reader: PhysicalReader, seen: ThreadView,
) -> (tracked state: TerminalParts<R,E,V>)
    requires
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, reader@.claimed(), !reader@.loaned(),
        Window::from_parts(parts.0).reservation().is_none(),
        seen.contains(key.initial), seen.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> seen.contains(parts.1.1.0@[i].1.message),
    ensures
        terminal_valid(key, state, seen, Some(reader@.ticket - 1)),
        remaining_from(key, state, 0, Some(reader@.ticket - 1)),
        state.1 == Window::from_parts(parts.0).rights,
        state.3@.0 == parts.1.1.0@,
        held_cell(key, state, reader@.ticket - 1),
        reader@.claim.unwrap().history == (key.claim_history)(state.0[key.index(reader@.ticket - 1)].0),
{
    physical_parts_valid(key, parts);
    parts.1.1.1.0.0.agree(&reader);
    let ghost prior = Window::from_parts(parts.0);
    let ghost publication = parts.1.1.0@;
    let ghost claimed = reader@.ticket - 1;
    let tracked state = prepare_terminal_claimed(key, parts, reader, seen);
    assert forall |ticket: int| #[trigger] state.1.contains_key(ticket) <==> {
        let index = key.index(ticket);
        state.0.contains_key(index) && publication.contains_key(index) && publication[index].0 == ticket
            && Some(claimed) != Some(ticket)
    } by {
        let index = key.index(ticket);
        if publication.contains_key(index) {
            assert(agrees_with_window(key, prior, state.0, publication, index));
            if publication[index].0 != claimed {
                assert(prior.first() <= publication[index].0 < prior.end());
            }
        }
    };
    state
}

} // verus!
