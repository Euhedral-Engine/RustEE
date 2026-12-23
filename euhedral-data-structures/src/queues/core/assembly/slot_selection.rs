// verus: proven
//! Selects the actual front slot from the consumer's current chunk.

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::front_selection::{self, SelectionInvariant, SlotObservation};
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
    selection_completed, selection_key_matches, selection_ready,
};

verus! {

pub(in crate::queues::core) open spec fn lookup_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>, head: i64, binding: FirstChunkBinding<T, S>, shared: &SelectionInvariant<S>,
    role: &RoleRight, reader: PhysicalReader, view: ThreadView,
) -> bool {
    &&& shared.constant().window.matches_core(core)
    &&& core.retains_first_chunk(binding.pointer(), binding.slot_values())
    &&& binding.slot_values().len() == core.ring_layout().slots()
    &&& role.matches(&core.role_fields().consumer_flag())
    &&& view.contains(role.required_view())
    &&& core.initial_allocation_view() matches Some(initial) && view.contains(initial)
    &&& shared.constant().window.cells == physical_cells(binding.slot_values(), |slot: S| slot.link_location())
    &&& selection_key_matches::<S>(shared)
    &&& reader.id() == shared.constant().reader &&& reader@.at_published_head()
    &&& !reader@.parked &&& view.contains(reader@.seen)
    &&& core.slot_index(head) == shared.constant().index(reader@.ticket)
    &&& 0 <= core.slot_index(head) < binding.slot_values().len()
}

pub(in crate::queues::core) open spec fn state_for_result(found: bool) -> u8 {
    if found { FULL } else { crate::queues::queue_utils::EMPTY }
}

trait ObserveHeadSlot<T, S: SlotStorage<T>> {
    unsafe fn observe_head_slot<'a>(
        core: &'a Core<T, S>, head: i64, Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (result: (*mut Chunk<T, S>, &'a S, u8, Tracked<SlotObservation<S>>))
        requires lookup_ready(core, head, binding, shared, role, *old(reader), old(view)@),
        ensures
            *result.1 == binding.slot_values()[core.slot_index(head)],
            result.0 == binding.pointer(),
            selection_completed::<S>(shared.constant().window.cells[core.slot_index(head)], shared, old(reader)@, *final(reader),
                old(view)@, final(view)@, result.2, result.3@),
        opens_invariants any;
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn sc_slot_loop(
        &self, head: i64, Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(prior): Ghost<PhysicalReader>, Ghost(start): Ghost<ThreadView>,
    ) -> (result: (Option<&S>, Tracked<SlotObservation<S>>))
        requires
            prior == *old(reader),
            start == old(view)@,
            lookup_ready(self, head, binding, shared, role, prior, start),
        ensures
            result.0 matches Some(slot) ==> *slot == binding.slot_values()[self.slot_index(head)],
            selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                prior@, *final(reader), start, final(view)@,
                state_for_result(result.0.is_some()), result.1@),
        opens_invariants any
    {
        loop
            invariant *reader == prior, view@ == start,
                lookup_ready(self, head, binding, shared, role, prior, start),
            decreases 0nat,
        {
            // SAFETY: The caller owns the current consumer chunk through the slot observation.
            let (chunk_ptr, slot, state, receipt) = unsafe { Self::observe_head_slot(
                self, head, Ghost(binding), Tracked(shared), Tracked(role), Tracked(&mut *reader), Tracked(&mut *view),
            ) };
            proof {
                assert(selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                    prior@, *reader, start, view@, state, receipt@));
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
    /// The proof covers bounded queues at the published head only; LINK following is not proven.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer cursor and identifies the current absolute head.
    /// Its reference must end before another consumer operation can clear or recycle the slot.
    #[inline]
    #[verus_spec(result =>
        with Ghost(binding): Ghost<FirstChunkBinding<T, S>>, Tracked(shared): Tracked<&SelectionInvariant<S>>,
            Tracked(role): Tracked<&RoleRight>, Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen> -> observed: Tracked<SlotObservation<S>>
        requires lookup_ready(self, head, binding, shared, role, *old(reader), old(view)@),
        ensures
            result matches Some(slot) ==> *slot == binding.slot_values()[self.slot_index(head)],
            selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                old(reader)@, *final(reader), old(view)@, final(view)@,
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
            Ghost(prior), Ghost(start),
        ) } };
        proof_with! { |= _observed }
        result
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
                Tracked(predecessor), Tracked(tag), Tracked(next), Tracked(staged), Tracked(link),
                Tracked(publication), Tracked(pointer), Tracked(right), Tracked(cursor),
                Tracked(entry), Tracked(view), Tracked(ring), Tracked(returned) => (_, _, _)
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
    ) -> (*mut Chunk<T, S>, &'a S, u8, Tracked<SlotObservation<S>>) {
        proof_decl! {
            let ghost binding = _binding@;
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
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
            assert(selection_ready(slot, shared, *reader, view@));
            let tracked receipt;
        }
        let state = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => Tracked(receipt) }
            front_selection::observe(slot)
        };
        verus_exec_expr! { (chunk_ptr, slot, state, Tracked(receipt)) }
    }
}
