// verus: proven
//! Applies each exact terminal permission to its native slot destructor.

use super::packet::{
    CompactKey, CompactParts, TaggedKey, TaggedParts, advance_scan, compact_key, remaining_from,
    tagged_key,
};
use crate::queues::chunk::compact_payload::CompactPublication;
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::{CompactPointer, EMPTY, FULL, LINK_ADDRESS, PointerSlot, TaggedSlot};
use crate::queues::verus::bounded_physical::terminal::{take_terminal, terminal_valid};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(rest =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        tagged_key(_slots@, _key@),
        terminal_valid(_key@, _state@, _view@@),
        remaining_from(_key@, _state@, _index@ as int),
    ensures
        terminal_valid(_key@, rest@, _view@@),
        remaining_from(_key@, rest@, _index@ + 1),
    opens_invariants any
    no_unwind
)]
pub(super) fn drop_tagged_slot<T>(
    slot: &mut TaggedSlot<T>,
    _slots: Ghost<Seq<TaggedSlot<T>>>,
    _key: Ghost<TaggedKey<T>>,
    _index: Ghost<usize>,
    _state: Tracked<TaggedParts<T>>,
    _view: Tracked<ViewSeen>,
) -> Tracked<TaggedParts<T>> {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost key = _key@;
        let ghost index = _index@;
        let tracked state = _state.get();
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
    verus_exec_expr! { Tracked(rest) }
}

#[verus_verify]
#[verus_spec(rest =>
    requires
        _index@ < _slots@.len(), *old(slot) == _slots@[_index@ as int],
        compact_key(_slots@, _key@),
        terminal_valid(_key@, _state@, _view@@),
        remaining_from(_key@, _state@, _index@ as int),
    ensures
        terminal_valid(_key@, rest@, _view@@),
        remaining_from(_key@, rest@, _index@ + 1),
    opens_invariants any
    no_unwind
)]
pub(super) fn drop_compact_slot<T: CompactPointer>(
    slot: &mut PointerSlot<T>,
    _slots: Ghost<Seq<PointerSlot<T>>>,
    _key: Ghost<CompactKey<T>>,
    _index: Ghost<usize>,
    _state: Tracked<CompactParts<T>>,
    _view: Tracked<ViewSeen>,
) -> Tracked<CompactParts<T>> {
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let ghost slots = _slots@;
        let ghost key = _key@;
        let ghost index = _index@;
        let tracked state = _state.get();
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
    verus_exec_expr! { Tracked(rest) }
}
