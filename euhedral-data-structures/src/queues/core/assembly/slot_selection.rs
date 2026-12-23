// verus: proven
//! Selects the actual front slot from the consumer's current chunk.

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::front_selection::{
    self, PriorFront, RetainedPoint, SelectionInvariant, SlotObservation,
};
use crate::queues::chunk::raw_owner::borrow_raw;
use crate::queues::chunk::{Chunk, FULL, LINK};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use super::activation::physical::physical_cells;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::front_selection::{
    front_repeat_ready, selection_completed, selection_key_matches, selection_ready,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};

verus! {

pub(in crate::queues::core) open spec fn lookup_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, head: i64, binding: FirstChunkBinding<T, S>, shared: &SelectionInvariant<S>,
    role: &RoleRight, reader: PhysicalReader, view: ThreadView,
    retained: RetainedPoint<'_, S>, previous: PriorFront<S>,
) -> bool {
    &&& shared.constant().window.matches_core(core)
    &&& core.retains_first_chunk(binding.pointer(), binding.slot_values())
    &&& binding.slot_values().len() == core.ring_layout().slots()
    &&& role.matches(&core.role_fields().consumer_flag())
    &&& view.contains(role.required_view())
    &&& core.initial_allocation_view() matches Some(initial) && view.contains(initial)
    &&& shared.constant().window.cells == physical_cells(binding.slot_values(), |slot: S| slot.link_location())
    &&& selection_key_matches::<S>(shared)
    &&& reader.id() == shared.constant().reader
    &&& !reader@.parked &&& view.contains(reader@.seen)
    &&& core.slot_index(head) == shared.constant().index(reader@.published)
    &&& 0 <= core.slot_index(head) < binding.slot_values().len()
    &&& front_repeat_ready::<S>(shared.constant(), shared.constant().window.cells[core.slot_index(head)],
        reader, view, retained, previous)
}

pub(in crate::queues) open spec fn state_for_result(found: bool) -> u8 {
    if found { FULL } else { crate::queues::queue_utils::EMPTY }
}

trait ObserveHeadSlot<T, S: SlotStorage<T>> {
    #[allow(clippy::too_many_arguments)]
    unsafe fn observe_head_slot<'a>(
        core: &'a Core<T, S>, head: i64, Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(retained): Tracked<RetainedPoint<'_, S>>, Ghost(previous): Ghost<PriorFront<S>>,
    ) -> (result: (*mut Chunk<T, S>, &'a S, u8, Tracked<SlotObservation<S>>))
        requires lookup_ready(core, head, binding, shared, role, *old(reader), old(view)@, retained, previous),
        ensures
            *result.1 == binding.slot_values()[core.slot_index(head)],
            result.0 == binding.pointer(),
            selection_completed::<S>(shared.constant().window.cells[core.slot_index(head)], shared, previous, old(reader)@, *final(reader),
                old(view)@, final(view)@, result.2, result.3@),
        opens_invariants any;
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn sc_slot_loop<'a>(
        &'a self, head: i64, Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(retained): Tracked<RetainedPoint<'_, S>>, Ghost(previous): Ghost<PriorFront<S>>,
        Ghost(prior): Ghost<PhysicalReader>, Ghost(start): Ghost<ThreadView>,
    ) -> (result: (Option<&'a S>, Tracked<SlotObservation<S>>))
        requires
            prior == *old(reader),
            start == old(view)@,
            lookup_ready(self, head, binding, shared, role, prior, start, retained, previous),
        ensures
            result.0 matches Some(slot) ==> *slot == binding.slot_values()[self.slot_index(head)],
            selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                previous, prior@, *final(reader), start, final(view)@,
                state_for_result(result.0.is_some()), result.1@),
        opens_invariants any
    {
        loop
            invariant *reader == prior, view@ == start,
                lookup_ready(self, head, binding, shared, role, prior, start, retained, previous),
            decreases 0nat,
        {
            // SAFETY: The caller owns the current consumer chunk through the slot observation.
            let (chunk_ptr, slot, state, receipt) = unsafe { Self::observe_head_slot(
                self, head, Ghost(binding), Tracked(shared), Tracked(role), Tracked(&mut *reader), Tracked(&mut *view),
                Tracked(retained), Ghost(previous),
            ) };
            proof {
                assert(selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                    previous, prior@, *reader, start, view@, state, receipt@));
                assert(state == FULL || state == crate::queues::queue_utils::EMPTY);
            }
            match state {
                FULL => {
                    proof { assert(state_for_result(true) == state); }
                    return (Some(slot), receipt);
                }
                LINK => {
                    proof { assert(false); }
                    // SAFETY: The growing caller follows the observed current head chunk's link.
                    unsafe { self.follow_selected_link(chunk_ptr, head) };
                }
                _ => {
                    proof { assert(state_for_result(false) == state); }
                    return (None, receipt);
                }
            }
        }
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Returns the first published slot, following LINK while growing.
    ///
    /// The proof covers bounded queues only, at the published head or at a kept compact front;
    /// LINK following is not proven.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer cursor and identifies the current absolute head.
    /// Its reference must end before another consumer operation can clear or recycle the slot.
    #[inline]
    #[verus_spec(result =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>, Tracked(shared): Tracked<&SelectionInvariant<S>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(retained): Tracked<RetainedPoint<'_, S>>,
            Ghost(previous): Ghost<PriorFront<S>> -> observed: Tracked<SlotObservation<S>>
        requires lookup_ready(self, head, binding, shared, role, *old(reader), old(view)@, retained, previous),
        ensures
            result matches Some(slot) ==> *slot == binding.slot_values()[self.slot_index(head)],
            selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                previous, old(reader)@, *final(reader), old(view)@, final(view)@,
                state_for_result(result.is_some()), observed@),
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_slot(&self, head: i64) -> Option<&S> {
        proof_decl! {
            let ghost prior = *reader;
            let ghost start = view@;
        }
        // SAFETY: The single consumer owns the current cursor for this entire selection.
        let (result, _observed) = verus_exec_expr! { unsafe { self.sc_slot_loop(
            head, Ghost(binding), Tracked(shared), Tracked(role), Tracked(reader), Tracked(view),
            Tracked(retained), Ghost(previous), Ghost(prior), Ghost(start),
        ) } };
        proof_with! { |= _observed }
        result
    }

    /// Samples the advertised head and selects the front through the actual consumer loop.
    ///
    /// A compact front the receiver keeps is observed again through the same Acquire and names
    /// the same slot; `repeat_compact_front` is that client. A tagged front is not kept.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer cursor of the original stationary allocation.
    /// No later consumer operation may run while the returned slot reference is live.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "bounded proof callers exercise the same native selection"
    )]
    #[verus_spec(result =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>, Tracked(shared): Tracked<&SelectionInvariant<S>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(retained): Tracked<RetainedPoint<'_, S>>,
            Ghost(previous): Ghost<PriorFront<S>>
            -> observed: (Tracked<HeadCursor>, Ghost<HeadSample>, Tracked<SlotObservation<S>>)
        requires
            shared.constant().window.matches_core(self),
            self.retains_first_chunk(binding.pointer(), binding.slot_values()),
            binding.slot_values().len() == self.ring_layout().slots(),
            role.matches(&self.role_fields().consumer_flag()), old(view)@.contains(role.required_view()),
            self.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            shared.constant().window.cells == physical_cells(binding.slot_values(), |slot: S| slot.link_location()),
            selection_key_matches::<S>(shared),
            old(reader).id() == shared.constant().reader,
            !old(reader)@.parked, old(view)@.contains(old(reader)@.seen),
            front_repeat_ready::<S>(shared.constant(),
                shared.constant().window.cells[shared.constant().index(old(reader)@.published) as int],
                *old(reader), old(view)@, retained, previous),
        ensures
            ({
                let index = shared.constant().index(old(reader)@.published);
                let read = observed.2@.1@;
                &&& index < binding.slot_values().len()
                &&& result.0 matches Some(slot) ==> *slot == binding.slot_values()[index as int]
                &&& result.1 == observed.1@.word
                &&& observed.0@.at(result.1)
                &&& observed.0@.position().word == self.head_counter().loc()
                &&& observed.0@.position().published_stamp == observed.1@.read.timestamp
                &&& observed.0@.position().completed == 0 && observed.0@.position().limit == 1
                &&& !observed.0@.position().pending
                &&& observed.0@.position().first == 2 * old(reader)@.published
                &&& observed.1@.at(self.head_counter().loc(), old(reader)@.published, old(view)@, read.before)
                &&& selection_completed::<S>(shared.constant().window.cells[index as int], shared, previous,
                    old(reader)@, *final(reader), read.before, final(view)@,
                    state_for_result(result.0.is_some()), observed.2@)
            }),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn select_bounded_front(&self) -> (Option<&S>, i64) {
        proof_decl! {
            let tracked cursor;
            let ghost head;
            let ghost start = view@;
        }
        let position = {
            proof_with! { Tracked(shared), Tracked(&*reader), Tracked(&mut *view) => (Tracked(cursor), Ghost(head)) }
            self.head_word()
                .sc_sample_bounded_head::<S::Record, S::Vacancy, S::MarkerWord>()
        };
        self.ring_config().slots_are_power_of_two();
        proof_decl! {
            self.index_in_ring(position, reader@.published);
            assert(shared.constant().window.cells.len() == binding.slot_values().len());
            assert(self.slot_index(position) == shared.constant().index(reader@.published) as int);
            if previous.is_some() {
                ThreadView::contains_trans(view@, start, previous.unwrap().after);
            }
            ThreadView::contains_trans(view@, start, role.required_view());
            ThreadView::contains_trans(view@, start, reader@.seen);
            ThreadView::contains_trans(view@, start, self.initial_allocation_view().unwrap());
            let tracked observation;
        }
        // SAFETY: The original stationary allocation belongs to this consumer's current cursor.
        let selected = unsafe {
            proof_with! {
                Ghost(binding), Tracked(shared), Tracked(role), Tracked(reader), Tracked(view),
                Tracked(retained), Ghost(previous) => Tracked(observation)
            }
            self.sc_slot(position)
        };
        proof_with! { |= (Tracked(cursor), Ghost(head), Tracked(observation)) }
        (selected, position)
    }

    /// Follows the observed LINK to the next chunk of a growing queue.
    ///
    /// Bounded only: LINK is not proven here. The contract is `requires false`, so a proven
    /// caller reaches this function only from code Verus shows dead, and the growing successor
    /// step is checked by the unverified native callers alone.
    #[cold]
    #[inline(always)]
    #[verus_spec(requires false, opens_invariants any)]
    unsafe fn follow_selected_link(&self, chunk_ptr: *mut Chunk<T, S>, head: i64) {
        proof_decl! {
            // A bounded caller proves that its actual selection cannot enter this branch.
            let tracked predecessor = None.tracked_unwrap();
            let tracked tag = None.tracked_unwrap();
            let tracked next = None.tracked_unwrap();
            let tracked rest = None.tracked_unwrap();
            let tracked cell = None.tracked_unwrap();
            let tracked own_entry = None.tracked_unwrap();
            let tracked staged = None.tracked_unwrap();
            let tracked link = None.tracked_unwrap();
            let tracked publication = None.tracked_unwrap();
            let tracked pointer = None.tracked_unwrap();
            let tracked right = None.tracked_unwrap();
            let tracked cursor = None.tracked_unwrap();
            let tracked entry = None.tracked_unwrap();
            let tracked view = None.tracked_unwrap();
            let tracked ring = None.tracked_unwrap();
            let tracked returned = None.tracked_unwrap();
        }
        // SAFETY: Native growing callers observed LINK at their owned consumer cursor.
        unsafe {
            proof_with! {
                Tracked(predecessor), Tracked(tag), Tracked(next), Tracked(rest), Tracked(cell),
                Tracked(own_entry), Tracked(staged), Tracked(link),
                Tracked(publication), Tracked(pointer), Tracked(right), Tracked(cursor),
                Tracked(entry), Tracked(view), Tracked(ring), Tracked(returned) => (_, _, _, _)
            }
            self.sc_advance_chunk(chunk_ptr, head);
        }
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ObserveHeadSlot<T, S> for Core<T, S> {
    #[inline(always)]
    unsafe fn observe_head_slot<'a>(
        core: &'a Core<T, S>,
        head: i64,
        _binding: Ghost<FirstChunkBinding<T, S>>,
        _shared: Tracked<&SelectionInvariant<S>>,
        _role: Tracked<&RoleRight>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _retained: Tracked<RetainedPoint<'_, S>>,
        _previous: Ghost<PriorFront<S>>,
    ) -> (*mut Chunk<T, S>, &'a S, u8, Tracked<SlotObservation<S>>) {
        proof_decl! {
            let ghost binding = _binding@;
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked retained = _retained.get();
            let ghost previous = _previous@;
            let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
            let tracked (lease, pointer_right) = initial.head_loan(
                core.head_chunk_id(), core.tail_chunk_loc(), binding.pointer(), binding.slot_values());
            assert(core.initial_allocation_view() == Some(initial.seen()));
            ThreadView::contains_trans(view@, initial.seen(), lease.initialized_at());
        }
        // SAFETY: The sole consumer owns this cursor and its allocation remains live.
        let chunk_ptr = unsafe {
            proof_with! { Tracked(pointer_right) }
            padded_get(&core.consumer).read_chunk()
        };
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease), Tracked(&*view)) } };
        // SAFETY: The slot index comes from the original allocation's ring.
        let slot = unsafe { core.slot_at(chunk, head) };
        proof_decl! {
            assert(selection_ready(slot, shared, *reader, view@, retained, previous));
            let tracked receipt;
        }
        let state = {
            proof_with! {
                Tracked(shared), Tracked(reader), Tracked(view), Tracked(retained), Ghost(previous)
                    => Tracked(receipt)
            }
            front_selection::observe(slot)
        };
        verus_exec_expr! { (chunk_ptr, slot, state, Tracked(receipt)) }
    }
}
