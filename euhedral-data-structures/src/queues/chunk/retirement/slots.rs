// verus: proven
//! Applies each exact terminal permission to its native slot destructor.

#[cfg(verus_keep_ghost)]
use super::packet::{
    CompactHeld, CompactKey, CompactParts, TaggedKey, TaggedParts, advance_held, advance_scan,
    compact_key, held_matches, held_ticket, remaining_from, tagged_key,
};
use super::sealed::{CleanupKey, SlotRetirement};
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
use crate::queues::chunk::{CompactPointer, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL, LINK_ADDRESS};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::terminal::{take_held, take_terminal, terminal_valid};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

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
    TaggedTerminal { key, state }
}

impl<T> SlotRetirement for TaggedSlot<T> {
    type Terminal = TaggedTerminal<T>;
    type Item = T;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        &&& tagged_key(original, key)
        &&& terminal_valid(key, terminal.state, seen, None)
        &&& remaining_from(key, terminal.state, first, None)
    }

    closed spec fn drained(terminal: Self::Terminal) -> bool {
        let state = terminal.state;
        state.0.dom().is_empty() && state.1.dom().is_empty() && state.2.dom().is_empty()
    }

    closed spec fn items(terminal: Self::Terminal) -> Map<int, Self::Item> {
        let tickets = terminal.state.1;
        Map::new(tickets.dom(), |ticket: int| tickets[ticket].0.0.value().value())
    }

    closed spec fn slot_ticket(terminal: Self::Terminal, index: int) -> Option<int> {
        let publication = terminal.state.3@.0;
        if 0 <= index && publication.contains_key(index as usize) { Some(publication[index as usize].0) } else { None }
    }

    proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView) {
        assert(Self::items(terminal).dom() =~= Set::<int>::empty());
    }

    #[inline(always)]
    fn drop_terminal(&mut self, _permit: CleanupKey, _slots: Ghost<Seq<Self>>, _index: Ghost<usize>,
        _state: Tracked<Self::Terminal>, _view: Tracked<ViewSeen>,
    ) -> (Tracked<Self::Terminal>, Tracked<Option<Dropped<Self::Item>>>) {
        drop_tagged_terminal(self, _slots, _index, _state, _view)
    }
}

} // verus!

#[verus_verify]
#[inline(always)]
#[verus_spec(out =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        TaggedSlot::<T>::suffix(_slots@, _state@, _index@ as int, _view@@),
    ensures
        TaggedSlot::<T>::suffix(_slots@, out.0@, _index@ + 1, _view@@),
        match TaggedSlot::<T>::slot_ticket(_state@, _index@ as int) {
            Some(ticket) => {
                &&& TaggedSlot::<T>::items(_state@).contains_key(ticket)
                &&& out.1@ matches Some(item) && item.value() == TaggedSlot::<T>::items(_state@)[ticket]
                &&& TaggedSlot::<T>::items(out.0@) == TaggedSlot::<T>::items(_state@).remove(ticket)
            },
            None => out.1@.is_none() && TaggedSlot::<T>::items(out.0@) == TaggedSlot::<T>::items(_state@),
        },
    opens_invariants any
    no_unwind
)]
fn drop_tagged_terminal<T>(
    slot: &mut TaggedSlot<T>,
    _slots: Ghost<Seq<TaggedSlot<T>>>,
    _index: Ghost<usize>,
    _state: Tracked<TaggedTerminal<T>>,
    _view: Tracked<ViewSeen>,
) -> (Tracked<TaggedTerminal<T>>, Tracked<Option<Dropped<T>>>) {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost index = _index@;
        let tracked TaggedTerminal { key, state } = _state.get();
        let tracked view = _view.get();
        let tracked (rest, point, tip, result) = take_terminal(key, state, index, view@, None);
        advance_scan(key, state, rest, index, view@, None);
        let tracked readable = if result is Ok {
            let tracked full = result.tracked_unwrap();
            let ghost receipt = state.3@.0[index].1;
            let tracked published = PublishedValue::unpack_recorded(slots, index, full, point, receipt);
            assert(receipt.word == FULL);
            assert(point.hist().get(tip@) == Some((FULL, receipt.message)));
            Some(published.access(&*slot, point, view))
        } else {
            let tracked empty = result.tracked_unwrap_err();
            let tracked _vacant = take_tagged_vacancy(slots, index, empty, (state.3@.1)(index), view);
            assert(point.hist().value(tip@) == EMPTY);
            None
        };
        assert(state.0[index].0.loc() == key.window.cells[index as int]);
        assert(point.loc() == slots[index as int].bounded_word());
        slot.bounded_word_is_tag();
    }

    proof_decl! { let tracked dropped; }
    proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip@) => Tracked(dropped) }
    slot.drop_payload_if_full();
    verus_exec_expr! { (Tracked(TaggedTerminal { key, state: rest }), Tracked(dropped)) }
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
    CompactTerminal { key, state, held }
}

impl<T: CompactPointer> SlotRetirement for PointerSlot<T> {
    type Terminal = CompactTerminal<T>;
    type Item = T;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        let held = held_ticket(terminal.held);
        &&& compact_key(original, key)
        &&& terminal_valid(key, terminal.state, seen, held)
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

    #[inline(always)]
    fn drop_terminal(&mut self, _permit: CleanupKey, _slots: Ghost<Seq<Self>>, _index: Ghost<usize>,
        _state: Tracked<Self::Terminal>, _view: Tracked<ViewSeen>,
    ) -> (Tracked<Self::Terminal>, Tracked<Option<Dropped<Self::Item>>>) {
        drop_compact_terminal(self, _slots, _index, _state, _view)
    }
}

} // verus!

#[verus_verify]
#[inline(always)]
#[verus_spec(out =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        PointerSlot::<T>::suffix(_slots@, _state@, _index@ as int, _view@@),
    ensures
        PointerSlot::<T>::suffix(_slots@, out.0@, _index@ + 1, _view@@),
        match PointerSlot::<T>::slot_ticket(_state@, _index@ as int) {
            Some(ticket) => {
                &&& PointerSlot::<T>::items(_state@).contains_key(ticket)
                &&& out.1@ matches Some(item) && item.value() == PointerSlot::<T>::items(_state@)[ticket]
                &&& PointerSlot::<T>::items(out.0@) == PointerSlot::<T>::items(_state@).remove(ticket)
            },
            None => out.1@.is_none() && PointerSlot::<T>::items(out.0@) == PointerSlot::<T>::items(_state@),
        },
    opens_invariants any
    no_unwind
)]
fn drop_compact_terminal<T: CompactPointer>(
    slot: &mut PointerSlot<T>,
    _slots: Ghost<Seq<PointerSlot<T>>>,
    _index: Ghost<usize>,
    _state: Tracked<CompactTerminal<T>>,
    _view: Tracked<ViewSeen>,
) -> (Tracked<CompactTerminal<T>>, Tracked<Option<Dropped<T>>>) {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost index = _index@;
        let tracked CompactTerminal { key, state, held } = _state.get();
        let tracked view = _view.get();
        let ghost publication = state.3@.0;
        let ghost held_at = publication.contains_key(index)
            && Some(publication[index].0) == held_ticket(held);
        let tracked rest;
        let tracked point;
        let ghost tip_stamp;
        let tracked readable;
        let tracked rest_held;
        if held_at {
            let tracked (left, word, stamp) = take_held(key, state, index, view@, publication[index].0);
            advance_held(key, state, left, index, view@, publication[index].0);
            rest = left;
            point = word;
            tip_stamp = stamp@;
            let tracked CompactHeld { ticket: _ticket, read } = held.tracked_unwrap();
            readable = Some(read.into_inner(view));
            rest_held = None;
        } else {
            let tracked (left, word, stamp, result) = take_terminal(key, state, index, view@, held_ticket(held));
            advance_scan(key, state, left, index, view@, held_ticket(held));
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
                assert(point.hist().value(tip_stamp).addr() == 0);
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
    verus_exec_expr! { (Tracked(CompactTerminal { key, state: rest, held: rest_held }), Tracked(dropped)) }
}
