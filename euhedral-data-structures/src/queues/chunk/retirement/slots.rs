// verus: proven
//! Applies each exact terminal permission to its native slot destructor.

#[cfg(verus_keep_ghost)]
use super::packet::{
    CompactHeld, CompactKey, CompactParts, TaggedHeld, TaggedKey, TaggedParts, advance_held,
    advance_scan, compact_key, held_matches, held_ticket, remaining_from, tagged_held_matches,
    tagged_key, tagged_ticket,
};
use super::sealed::{CleanupKey, SlotDrop, SlotRetirement};
use crate::cleanup::Dropped;
use crate::queues::chunk::boxed_storage::{CompactTerminal, TaggedTerminal};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::CompactPublication;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::physical::packed_item;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::trusted_drop::{slice_iter_mut, slice_iter_mut_next};
use crate::queues::chunk::{CompactPointer, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL, LINK, LINK_ADDRESS};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::terminal::{
    scan_bounded, scannable, take_held, take_terminal, terminal_valid,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(in crate::queues::chunk) proof fn pack_tagged<T>(
    slots: Seq<TaggedSlot<T>>, key: TaggedKey<T>, tracked state: TaggedParts<T>, seen: ThreadView,
) -> (tracked packet: TaggedTerminal<T>)
    requires tagged_key(slots, key), terminal_valid(key, state, seen, None), remaining_from(key, state, 0, None),
    ensures
        TaggedSlot::<T>::suffix(slots, packet, 0, seen),
        TaggedSlot::<T>::items(packet).dom() == state.1.dom(),
        forall |t: int| #[trigger] state.1.contains_key(t)
            ==> TaggedSlot::<T>::items(packet)[t] == state.1[t].0.0.value().value(),
{
    scan_bounded(key, state, seen, None, |word: u8| word == LINK);
    let tracked packet = pack_tagged_scan(slots, key, state, seen, None);
    assert(TaggedSlot::<T>::items(packet).dom() =~= state.1.dom());
    packet
}

pub(in crate::queues::chunk) proof fn pack_tagged_scan<T>(
    slots: Seq<TaggedSlot<T>>, key: TaggedKey<T>, tracked state: TaggedParts<T>, seen: ThreadView,
    tracked held: Option<TaggedHeld<T>>,
) -> (tracked packet: TaggedTerminal<T>)
    requires
        tagged_key(slots, key), scannable(key, state, seen, tagged_ticket(held), |word: u8| word == LINK),
        remaining_from(key, state, 0, tagged_ticket(held)), tagged_held_matches(slots, key, state, held, seen),
    ensures
        TaggedSlot::<T>::suffix(slots, packet, 0, seen),
        forall |t: int| #[trigger] TaggedSlot::<T>::items(packet).contains_key(t)
            <==> state.1.contains_key(t) || tagged_ticket(held) == Some(t),
        forall |t: int| #[trigger] state.1.contains_key(t) && tagged_ticket(held) != Some(t)
            ==> TaggedSlot::<T>::items(packet)[t] == state.1[t].0.0.value().value(),
        held matches Some(h) ==> TaggedSlot::<T>::items(packet)[h.0@] == h.1.value().item(),
{
    TaggedTerminal { key, state, held }
}

impl<T> SlotRetirement for TaggedSlot<T> {
    type Terminal = TaggedTerminal<T>;
    type Item = T;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        let held = tagged_ticket(terminal.held);
        &&& tagged_key(original, key)
        &&& scannable(key, terminal.state, seen, held, |word: u8| word == LINK)
        &&& remaining_from(key, terminal.state, first, held)
        &&& tagged_held_matches(original, key, terminal.state, terminal.held, seen)
    }

    closed spec fn drained(terminal: Self::Terminal) -> bool {
        let state = terminal.state;
        state.0.dom().is_empty() && state.1.dom().is_empty() && state.2.dom().is_empty()
            && terminal.held is None
    }

    closed spec fn items(terminal: Self::Terminal) -> Map<int, Self::Item> {
        let tickets = terminal.state.1;
        let kept = Map::new(tickets.dom(), |ticket: int| tickets[ticket].0.0.value().value());
        match terminal.held {
            Some(h) => kept.insert(h.0@, h.1.value().item()),
            None => kept,
        }
    }

    closed spec fn slot_ticket(terminal: Self::Terminal, index: int) -> Option<int> {
        let publication = terminal.state.3@.0;
        if 0 <= index && publication.contains_key(index as usize) { Some(publication[index as usize].0) } else { None }
    }

    proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView) {
        assert(Self::items(terminal).dom() =~= Set::<int>::empty());
    }
}

} // verus!

#[verus_verify]
impl<T> SlotDrop for TaggedSlot<T> {
    #[inline(always)]
    fn drop_terminal_slice(
        slots: &mut [Self],
        _permit: CleanupKey,
        _state: Tracked<Self::Terminal>,
        _view: Tracked<ViewSeen>,
    ) -> Tracked<Map<int, Dropped<Self::Item>>> {
        proof_decl! {
            let tracked state = _state.get();
            let tracked view = _view.get();
            let tracked dropped;
        }
        {
            proof_with! { Tracked(state), Tracked(view) => Tracked(dropped) }
            drop_tagged_slice(slots);
        }
        verus_exec_expr! { Tracked(dropped) }
    }
}

#[verus_verify]
#[inline(always)]
#[verus_spec(
    with Tracked(state): Tracked<TaggedTerminal<T>>,
        Tracked(view): Tracked<ViewSeen>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(slots)@.len() <= usize::MAX,
        TaggedSlot::<T>::suffix(old(slots)@, state, 0, view@),
    ensures
        dropped@.dom() == TaggedSlot::<T>::items(state).dom(),
        forall |ticket: int| #[trigger] dropped@.contains_key(ticket)
            ==> dropped@[ticket].value() == TaggedSlot::<T>::items(state)[ticket],
    opens_invariants any
    no_unwind
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns a proof receipt alongside this unit"
)]
#[allow(
    clippy::while_let_loop,
    reason = "Verus captures the pre-step iterator remainder before advancing"
)]
fn drop_tagged_slice<T>(slots: &mut [TaggedSlot<T>]) {
    proof_decl! {
        let ghost original = slots@;
        let ghost all = TaggedSlot::<T>::items(state);
        let tracked mut acc = Map::<int, Dropped<T>>::tracked_empty();
        let tracked mut pending = state;
        let ghost mut index = 0int;
        assert(acc.dom().union(TaggedSlot::<T>::items(pending).dom()) =~= all.dom());
    }
    let mut iter = slice_iter_mut(slots);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            0 <= index <= original.len() <= usize::MAX,
            IteratorSpec::remaining(&iter).len() == original.len() - index,
            forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                ==> *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[index + k],
            TaggedSlot::<T>::suffix(original, pending, index, view@),
            acc.dom().disjoint(TaggedSlot::<T>::items(pending).dom()),
            acc.dom().union(TaggedSlot::<T>::items(pending).dom()) == all.dom(),
            forall |t: int| #[trigger] acc.contains_key(t) ==> acc[t].value() == all[t],
            forall |t: int| #[trigger] TaggedSlot::<T>::items(pending).contains_key(t)
                ==> TaggedSlot::<T>::items(pending)[t] == all[t],
        ensures
            index == original.len(),
        decreases original.len() - index
    ))]
    loop {
        proof_decl! {
            let ghost prior_rem = IteratorSpec::remaining(&iter);
        }
        let Some(slot) = slice_iter_mut_next(&mut iter) else {
            break;
        };
        proof_decl! {
            assert(0 <= index < original.len() <= usize::MAX);
            assert((index as usize) as int == index);
            assert(slot == prior_rem[0]);
            assert(*slot == original[(index as usize) as int]);
            let ghost before = pending;
            let tracked next_pending;
            let tracked item;
        }
        {
            proof_with! {
                Ghost(original), Ghost(index as usize), Tracked(pending), Tracked(view)
                    => (Tracked(next_pending), Tracked(item))
            }
            drop_tagged_terminal(slot);
        }
        proof! {
            pending = next_pending;
            if let Some(ticket) = TaggedSlot::<T>::slot_ticket(before, index) {
                acc.tracked_insert(ticket, item.tracked_unwrap());
            }
            assert(acc.dom().union(TaggedSlot::<T>::items(pending).dom()) =~= all.dom());
            assert forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                implies *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[(index + 1) + k] by {
                assert(IteratorSpec::remaining(&iter)[k] == prior_rem[k + 1]);
            };
            index = index + 1;
        }
    }
    proof! {
        TaggedSlot::<T>::finish(original, pending, view@);
        assert(acc.dom() =~= all.dom());
    }
    proof_with! { |= Tracked(acc) }
    ()
}

#[verus_verify]
#[inline(always)]
#[verus_spec(
    with Ghost(slots): Ghost<Seq<TaggedSlot<T>>>,
        Ghost(index): Ghost<usize>,
        Tracked(terminal): Tracked<TaggedTerminal<T>>,
        Tracked(view): Tracked<ViewSeen>
        -> out: (Tracked<TaggedTerminal<T>>, Tracked<Option<Dropped<T>>>)
    requires
        index < slots.len(), *old(slot) == slots[index as int],
        TaggedSlot::<T>::suffix(slots, terminal, index as int, view@),
    ensures
        TaggedSlot::<T>::suffix(slots, out.0@, index + 1, view@),
        match TaggedSlot::<T>::slot_ticket(terminal, index as int) {
            Some(ticket) => {
                &&& TaggedSlot::<T>::items(terminal).contains_key(ticket)
                &&& out.1@ matches Some(item) && item.value() == TaggedSlot::<T>::items(terminal)[ticket]
                &&& TaggedSlot::<T>::items(out.0@) == TaggedSlot::<T>::items(terminal).remove(ticket)
            },
            None => out.1@.is_none() && TaggedSlot::<T>::items(out.0@) == TaggedSlot::<T>::items(terminal),
        },
    opens_invariants any
    no_unwind
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns the updated terminal state and drop receipt alongside this unit"
)]
fn drop_tagged_terminal<T>(slot: &mut TaggedSlot<T>) {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let tracked TaggedTerminal { key, state, held } = terminal;
        let ghost link = |word: u8| word == LINK;
        let ghost publication = state.3@.0;
        let ghost held_at = publication.contains_key(index)
            && Some(publication[index].0) == tagged_ticket(held);
        let tracked rest;
        let tracked point;
        let ghost tip_stamp;
        let tracked readable;
        let tracked rest_held;
        if held_at {
            let tracked (left, word, stamp) = take_held(key, state, index, view@, publication[index].0, link);
            advance_held(key, state, left, index, view@, publication[index].0, link);
            rest = left;
            point = word;
            tip_stamp = stamp@;
            let tracked (_ticket, read) = held.tracked_unwrap();
            readable = Some(read.into_inner(view));
            rest_held = None;
        } else {
            let tracked (left, word, stamp, result) = take_terminal(key, state, index, view@, tagged_ticket(held), link);
            advance_scan(key, state, left, index, view@, tagged_ticket(held), link);
            rest = left;
            point = word;
            tip_stamp = stamp@;
            rest_held = held;
            readable = if result is Ok {
                let tracked full = result.tracked_unwrap();
                let ghost receipt = state.3@.0[index].1;
                let tracked published = PublishedValue::unpack_recorded(slots, index, full, point, receipt);
                assert(receipt.word == FULL);
                assert(point.hist().get(tip_stamp) == Some((FULL, receipt.message)));
                Some(published.access(&*slot, point, view))
            } else {
                let tracked empty = result.tracked_unwrap_err();
                let tracked _vacant = take_tagged_vacancy(slots, index, empty, (state.3@.1)(index), view);
                assert(point.hist().value(tip_stamp) == EMPTY || point.hist().value(tip_stamp) == LINK);
                None
            };
        }
        assert(state.0[index].0.loc() == key.window.cells[index as int]);
        assert(point.loc() == slots[index as int].bounded_word());
        slot.bounded_word_is_tag();
        let ghost before = TaggedTerminal { key, state, held };
        let ghost after = TaggedTerminal { key, state: rest, held: rest_held };
        if publication.contains_key(index) {
            let ghost ticket = publication[index].0;
            assert(TaggedSlot::<T>::slot_ticket(before, index as int) == Some(ticket));
            assert(TaggedSlot::<T>::items(before).contains_key(ticket));
            assert(TaggedSlot::<T>::items(after) =~= TaggedSlot::<T>::items(before).remove(ticket));
            assert(readable matches Some(read) && read.item() == TaggedSlot::<T>::items(before)[ticket]);
        } else {
            assert(TaggedSlot::<T>::slot_ticket(before, index as int) is None);
            assert(TaggedSlot::<T>::items(after) =~= TaggedSlot::<T>::items(before));
        }
    }

    proof_decl! { let tracked dropped; }
    proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip_stamp) => Tracked(dropped) }
    slot.drop_payload_if_full();
    proof_with! { |= (Tracked(TaggedTerminal { key, state: rest, held: rest_held }), Tracked(dropped)) }
    ()
}

verus! {

pub(in crate::queues::chunk) proof fn pack_compact<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, key: CompactKey<T>, tracked state: CompactParts<T>, seen: ThreadView,
    tracked held: Option<CompactHeld<T>>,
) -> (tracked packet: CompactTerminal<T>)
    requires
        compact_key(slots, key), terminal_valid(key, state, seen, held_ticket(held)),
        remaining_from(key, state, 0, held_ticket(held)), held_matches(slots, key, state, held, seen),
    ensures
        PointerSlot::<T>::suffix(slots, packet, 0, seen),
        forall |t: int| #[trigger] PointerSlot::<T>::items(packet).contains_key(t)
            <==> state.1.contains_key(t) || held_ticket(held) == Some(t),
        forall |t: int| #[trigger] state.1.contains_key(t) && held_ticket(held) != Some(t)
            ==> PointerSlot::<T>::items(packet)[t] == packed_item(state.1[t].0),
        held matches Some(h) ==> PointerSlot::<T>::items(packet)[h.ticket] == h.read.value().item(),
{
    scan_bounded(key, state, seen, held_ticket(held), |word: *mut u8| word.addr() == LINK_ADDRESS);
    pack_compact_scan(slots, key, state, seen, held)
}

pub(in crate::queues::chunk) proof fn pack_compact_scan<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, key: CompactKey<T>, tracked state: CompactParts<T>, seen: ThreadView,
    tracked held: Option<CompactHeld<T>>,
) -> (tracked packet: CompactTerminal<T>)
    requires
        compact_key(slots, key), scannable(key, state, seen, held_ticket(held), |word: *mut u8| word.addr() == LINK_ADDRESS),
        remaining_from(key, state, 0, held_ticket(held)), held_matches(slots, key, state, held, seen),
    ensures
        PointerSlot::<T>::suffix(slots, packet, 0, seen),
        forall |t: int| #[trigger] PointerSlot::<T>::items(packet).contains_key(t)
            <==> state.1.contains_key(t) || held_ticket(held) == Some(t),
        forall |t: int| #[trigger] state.1.contains_key(t) && held_ticket(held) != Some(t)
            ==> PointerSlot::<T>::items(packet)[t] == packed_item(state.1[t].0),
        held matches Some(h) ==> PointerSlot::<T>::items(packet)[h.ticket] == h.read.value().item(),
{
    CompactTerminal { key, state, held }
}

impl<T: CompactPointer> SlotRetirement for PointerSlot<T> {
    type Terminal = CompactTerminal<T>;
    type Item = T;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        let held = held_ticket(terminal.held);
        &&& compact_key(original, key)
        &&& scannable(key, terminal.state, seen, held, |word: *mut u8| word.addr() == LINK_ADDRESS)
        &&& remaining_from(key, terminal.state, first, held)
        &&& held_matches(original, key, terminal.state, terminal.held, seen)
    }

    closed spec fn drained(terminal: Self::Terminal) -> bool {
        let state = terminal.state;
        state.0.dom().is_empty() && state.1.dom().is_empty() && state.2.dom().is_empty()
            && terminal.held is None
    }

    closed spec fn items(terminal: Self::Terminal) -> Map<int, Self::Item> {
        let tickets = terminal.state.1;
        let kept = Map::new(tickets.dom(), |ticket: int| packed_item(tickets[ticket].0));
        match terminal.held {
            Some(h) => kept.insert(h.ticket, h.read.value().item()),
            None => kept,
        }
    }

    closed spec fn slot_ticket(terminal: Self::Terminal, index: int) -> Option<int> {
        let publication = terminal.state.3@.0;
        if 0 <= index && publication.contains_key(index as usize) { Some(publication[index as usize].0) } else { None }
    }

    proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView) {
        assert(Self::items(terminal).dom() =~= Set::<int>::empty());
    }
}

} // verus!

#[verus_verify]
impl<T: CompactPointer> SlotDrop for PointerSlot<T> {
    #[inline(always)]
    fn drop_terminal_slice(
        slots: &mut [Self],
        _permit: CleanupKey,
        _state: Tracked<Self::Terminal>,
        _view: Tracked<ViewSeen>,
    ) -> Tracked<Map<int, Dropped<Self::Item>>> {
        proof_decl! {
            let tracked state = _state.get();
            let tracked view = _view.get();
            let tracked dropped;
        }
        {
            proof_with! { Tracked(state), Tracked(view) => Tracked(dropped) }
            drop_compact_slice(slots);
        }
        verus_exec_expr! { Tracked(dropped) }
    }
}

#[verus_verify]
#[inline(always)]
#[verus_spec(
    with Tracked(state): Tracked<CompactTerminal<T>>,
        Tracked(view): Tracked<ViewSeen>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(slots)@.len() <= usize::MAX,
        PointerSlot::<T>::suffix(old(slots)@, state, 0, view@),
    ensures
        dropped@.dom() == PointerSlot::<T>::items(state).dom(),
        forall |ticket: int| #[trigger] dropped@.contains_key(ticket)
            ==> dropped@[ticket].value() == PointerSlot::<T>::items(state)[ticket],
    opens_invariants any
    no_unwind
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns a proof receipt alongside this unit"
)]
#[allow(
    clippy::while_let_loop,
    reason = "Verus captures the pre-step iterator remainder before advancing"
)]
fn drop_compact_slice<T: CompactPointer>(slots: &mut [PointerSlot<T>]) {
    proof_decl! {
        let ghost original = slots@;
        let ghost all = PointerSlot::<T>::items(state);
        let tracked mut acc = Map::<int, Dropped<T>>::tracked_empty();
        let tracked mut pending = state;
        let ghost mut index = 0int;
        assert(acc.dom().union(PointerSlot::<T>::items(pending).dom()) =~= all.dom());
    }
    let mut iter = slice_iter_mut(slots);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            0 <= index <= original.len() <= usize::MAX,
            IteratorSpec::remaining(&iter).len() == original.len() - index,
            forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                ==> *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[index + k],
            PointerSlot::<T>::suffix(original, pending, index, view@),
            acc.dom().disjoint(PointerSlot::<T>::items(pending).dom()),
            acc.dom().union(PointerSlot::<T>::items(pending).dom()) == all.dom(),
            forall |t: int| #[trigger] acc.contains_key(t) ==> acc[t].value() == all[t],
            forall |t: int| #[trigger] PointerSlot::<T>::items(pending).contains_key(t)
                ==> PointerSlot::<T>::items(pending)[t] == all[t],
        ensures
            index == original.len(),
        decreases original.len() - index
    ))]
    loop {
        proof_decl! {
            let ghost prior_rem = IteratorSpec::remaining(&iter);
        }
        let Some(slot) = slice_iter_mut_next(&mut iter) else {
            break;
        };
        proof_decl! {
            assert(0 <= index < original.len() <= usize::MAX);
            assert((index as usize) as int == index);
            assert(slot == prior_rem[0]);
            assert(*slot == original[(index as usize) as int]);
            let ghost before = pending;
            let tracked next_pending;
            let tracked item;
        }
        {
            proof_with! {
                Ghost(original), Ghost(index as usize), Tracked(pending), Tracked(view)
                    => (Tracked(next_pending), Tracked(item))
            }
            drop_compact_terminal(slot);
        }
        proof! {
            pending = next_pending;
            if let Some(ticket) = PointerSlot::<T>::slot_ticket(before, index) {
                acc.tracked_insert(ticket, item.tracked_unwrap());
            }
            assert(acc.dom().union(PointerSlot::<T>::items(pending).dom()) =~= all.dom());
            assert forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                implies *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[(index + 1) + k] by {
                assert(IteratorSpec::remaining(&iter)[k] == prior_rem[k + 1]);
            };
            index = index + 1;
        }
    }
    proof! {
        PointerSlot::<T>::finish(original, pending, view@);
        assert(acc.dom() =~= all.dom());
    }
    proof_with! { |= Tracked(acc) }
    ()
}

#[verus_verify]
#[inline(always)]
#[verus_spec(
    with Ghost(slots): Ghost<Seq<PointerSlot<T>>>,
        Ghost(index): Ghost<usize>,
        Tracked(terminal): Tracked<CompactTerminal<T>>,
        Tracked(view): Tracked<ViewSeen>
        -> out: (Tracked<CompactTerminal<T>>, Tracked<Option<Dropped<T>>>)
    requires
        index < slots.len(), *old(slot) == slots[index as int],
        PointerSlot::<T>::suffix(slots, terminal, index as int, view@),
    ensures
        PointerSlot::<T>::suffix(slots, out.0@, index + 1, view@),
        match PointerSlot::<T>::slot_ticket(terminal, index as int) {
            Some(ticket) => {
                &&& PointerSlot::<T>::items(terminal).contains_key(ticket)
                &&& out.1@ matches Some(item) && item.value() == PointerSlot::<T>::items(terminal)[ticket]
                &&& PointerSlot::<T>::items(out.0@) == PointerSlot::<T>::items(terminal).remove(ticket)
            },
            None => out.1@.is_none() && PointerSlot::<T>::items(out.0@) == PointerSlot::<T>::items(terminal),
        },
    opens_invariants any
    no_unwind
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns the updated terminal state and drop receipt alongside this unit"
)]
fn drop_compact_terminal<T: CompactPointer>(slot: &mut PointerSlot<T>) {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let tracked CompactTerminal { key, state, held } = terminal;
        let ghost link = |word: *mut u8| word.addr() == LINK_ADDRESS;
        let ghost publication = state.3@.0;
        let ghost held_at = publication.contains_key(index)
            && Some(publication[index].0) == held_ticket(held);
        let tracked rest;
        let tracked point;
        let ghost tip_stamp;
        let tracked readable;
        let tracked rest_held;
        if held_at {
            let tracked (left, word, stamp) = take_held(key, state, index, view@, publication[index].0, link);
            advance_held(key, state, left, index, view@, publication[index].0, link);
            rest = left;
            point = word;
            tip_stamp = stamp@;
            let tracked CompactHeld { ticket: _ticket, read } = held.tracked_unwrap();
            readable = Some(read.into_inner(view));
            rest_held = None;
        } else {
            let tracked (left, word, stamp, result) = take_terminal(key, state, index, view@, held_ticket(held), link);
            advance_scan(key, state, left, index, view@, held_ticket(held), link);
            rest = left;
            point = word;
            tip_stamp = stamp@;
            rest_held = held;
            readable = if result is Ok {
                let tracked full = result.tracked_unwrap();
                let ghost receipt = state.3@.0[index].1;
                let ghost parts = full;
                assert(parts == state.1[state.3@.0[index].0].0);
                let tracked published = CompactPublication::unpack_recorded(slots, index, full, point, receipt);
                assert(published.item() == packed_item(parts));
                published.recorded_message(&*slot, point);
                assert(receipt.word.addr() != 0 && receipt.word.addr() != LINK_ADDRESS);
                let tracked access = published.access(&*slot, point, view);
                assert(access.item() == packed_item(parts));
                Some(access)
            } else {
                result.tracked_unwrap_err();
                let ghost address = point.hist().value(tip_stamp).addr();
                assert(address == 0 || address == LINK_ADDRESS);
                None
            };
        }
        assert(state.0[index].0.loc() == key.window.cells[index as int]);
        assert(point.loc() == slots[index as int].bounded_word());
        slot.bounded_word_is_tag();
        let ghost before = CompactTerminal { key, state, held };
        let ghost after = CompactTerminal { key, state: rest, held: rest_held };
        if publication.contains_key(index) {
            let ghost ticket = publication[index].0;
            assert(PointerSlot::<T>::slot_ticket(before, index as int) == Some(ticket));
            assert(PointerSlot::<T>::items(before).contains_key(ticket));
            assert(PointerSlot::<T>::items(after) =~= PointerSlot::<T>::items(before).remove(ticket));
            assert(readable matches Some(read) && read.item() == PointerSlot::<T>::items(before)[ticket]);
        } else {
            assert(PointerSlot::<T>::slot_ticket(before, index as int) is None);
            assert(PointerSlot::<T>::items(after) =~= PointerSlot::<T>::items(before));
        }
    }

    proof_decl! { let tracked dropped; }
    proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip_stamp) => Tracked(dropped) }
    slot.drop_payload_if_full();
    proof_with! { |= (Tracked(CompactTerminal { key, state: rest, held: rest_held }), Tracked(dropped)) }
    ()
}
