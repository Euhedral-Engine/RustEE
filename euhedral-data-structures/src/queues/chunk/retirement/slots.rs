// verus: proven
//! Applies each exact terminal permission to its native slot destructor.

#[cfg(verus_keep_ghost)]
use super::packet::{
    CompactKey, CompactParts, TaggedKey, TaggedParts, advance_scan, compact_key, remaining_from,
    tagged_key,
};
use super::sealed::{CleanupKey, SlotRetirement};
use crate::queues::chunk::boxed_storage::{CompactTerminal, TaggedTerminal};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::CompactPublication;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::{CompactPointer, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL, LINK_ADDRESS};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::terminal::{take_terminal, terminal_valid};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub(in crate::queues::chunk) proof fn pack_tagged<T>(
    slots: Seq<TaggedSlot<T>>, key: TaggedKey<T>, tracked state: TaggedParts<T>, seen: ThreadView,
) -> (tracked packet: TaggedTerminal<T>)
    requires tagged_key(slots, key), terminal_valid(key, state, seen), remaining_from(key, state, 0),
    ensures TaggedSlot::<T>::suffix(slots, packet, 0, seen),
{
    TaggedTerminal { key, state }
}

impl<T> SlotRetirement for TaggedSlot<T> {
    type Terminal = TaggedTerminal<T>;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        &&& tagged_key(original, key)
        &&& terminal_valid(key, terminal.state, seen)
        &&& remaining_from(key, terminal.state, first)
    }

    closed spec fn drained(terminal: Self::Terminal) -> bool {
        let state = terminal.state;
        state.0.dom().is_empty() && state.1.dom().is_empty() && state.2.dom().is_empty()
    }

    proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView) {
    }

    #[inline(always)]
    fn drop_terminal(&mut self, _permit: CleanupKey, _slots: Ghost<Seq<Self>>, _index: Ghost<usize>,
        _state: Tracked<Self::Terminal>, _view: Tracked<ViewSeen>,
    ) -> Tracked<Self::Terminal> {
        drop_tagged_terminal(self, _slots, _index, _state, _view)
    }
}

} // verus!

#[verus_verify]
#[inline(always)]
#[verus_spec(rest =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        TaggedSlot::<T>::suffix(_slots@, _state@, _index@ as int, _view@@),
    ensures TaggedSlot::<T>::suffix(_slots@, rest@, _index@ + 1, _view@@),
    opens_invariants any
    no_unwind
)]
fn drop_tagged_terminal<T>(
    slot: &mut TaggedSlot<T>,
    _slots: Ghost<Seq<TaggedSlot<T>>>,
    _index: Ghost<usize>,
    _state: Tracked<TaggedTerminal<T>>,
    _view: Tracked<ViewSeen>,
) -> Tracked<TaggedTerminal<T>> {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost index = _index@;
        let tracked TaggedTerminal { key, state } = _state.get();
        let tracked view = _view.get();
        let tracked (rest, point, tip, result) = take_terminal(key, state, index, view@);
        advance_scan(key, state, rest, index, view@);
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

    proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip@) }
    slot.drop_payload_if_full();
    verus_exec_expr! { Tracked(TaggedTerminal { key, state: rest }) }
}

verus! {

pub(in crate::queues::chunk) proof fn pack_compact<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, key: CompactKey<T>, tracked state: CompactParts<T>, seen: ThreadView,
) -> (tracked packet: CompactTerminal<T>)
    requires compact_key(slots, key), terminal_valid(key, state, seen), remaining_from(key, state, 0),
    ensures PointerSlot::<T>::suffix(slots, packet, 0, seen),
{
    CompactTerminal { key, state }
}

impl<T: CompactPointer> SlotRetirement for PointerSlot<T> {
    type Terminal = CompactTerminal<T>;

    closed spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool {
        let key = terminal.key;
        &&& compact_key(original, key)
        &&& terminal_valid(key, terminal.state, seen)
        &&& remaining_from(key, terminal.state, first)
    }

    closed spec fn drained(terminal: Self::Terminal) -> bool {
        let state = terminal.state;
        state.0.dom().is_empty() && state.1.dom().is_empty() && state.2.dom().is_empty()
    }

    proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView) {
    }

    #[inline(always)]
    fn drop_terminal(&mut self, _permit: CleanupKey, _slots: Ghost<Seq<Self>>, _index: Ghost<usize>,
        _state: Tracked<Self::Terminal>, _view: Tracked<ViewSeen>,
    ) -> Tracked<Self::Terminal> {
        drop_compact_terminal(self, _slots, _index, _state, _view)
    }
}

} // verus!

#[verus_verify]
#[inline(always)]
#[verus_spec(rest =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        PointerSlot::<T>::suffix(_slots@, _state@, _index@ as int, _view@@),
    ensures PointerSlot::<T>::suffix(_slots@, rest@, _index@ + 1, _view@@),
    opens_invariants any
    no_unwind
)]
fn drop_compact_terminal<T: CompactPointer>(
    slot: &mut PointerSlot<T>,
    _slots: Ghost<Seq<PointerSlot<T>>>,
    _index: Ghost<usize>,
    _state: Tracked<CompactTerminal<T>>,
    _view: Tracked<ViewSeen>,
) -> Tracked<CompactTerminal<T>> {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost index = _index@;
        let tracked CompactTerminal { key, state } = _state.get();
        let tracked view = _view.get();
        let tracked (rest, point, tip, result) = take_terminal(key, state, index, view@);
        advance_scan(key, state, rest, index, view@);
        let tracked readable = if result is Ok {
            let tracked full = result.tracked_unwrap();
            let ghost receipt = state.3@.0[index].1;
            let tracked published = CompactPublication::unpack_recorded(slots, index, full, point, receipt);
            published.recorded_message(&*slot, point);
            assert(receipt.word.addr() != 0 && receipt.word.addr() != LINK_ADDRESS);
            Some(published.access(&*slot, point, view))
        } else {
            result.tracked_unwrap_err();
            assert(point.hist().value(tip@).addr() == 0);
            None
        };
        assert(state.0[index].0.loc() == key.window.cells[index as int]);
        assert(point.loc() == slots[index as int].bounded_word());
        slot.bounded_word_is_tag();
    }

    proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip@) }
    slot.drop_payload_if_full();
    verus_exec_expr! { Tracked(CompactTerminal { key, state: rest }) }
}
