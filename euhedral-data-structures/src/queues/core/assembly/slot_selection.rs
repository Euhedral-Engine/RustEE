// verus: proven
//! Selects the actual front slot from the consumer's current chunk (bounded and growing).

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::SpscEmptyObs;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::EMPTY;
use crate::queues::chunk::front_selection::{
    self, PriorFront, RetainedPoint, SelectionInvariant, SlotObservation,
};
use crate::queues::chunk::raw_owner::borrow_raw;
use crate::queues::chunk::spsc_ops_types::{
    SpscActiveFront as ErasedSpscActiveFront, SpscRegistry, SpscShared,
};
use crate::queues::chunk::{Chunk, FULL, LINK};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use super::activation::physical::physical_cells;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::front_selection::{
    expose_selection_key_bounded, front_repeat_ready, selection_completed, selection_key_matches,
    selection_ready,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::{SpscObserveOut, spsc_front_ticket};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{
    SpscConsumerCursor, SpscHeldFront, SpscReaderToken, SpscTicketInstance,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::growing_protocol::consumer_cursor::ConsumerCursor;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use crate::queues::core::assembly::growing_protocol::consumer_cursor::SpscActiveFront;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::EmptyObservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use group_thread_view_axioms;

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
    if found { FULL } else { EMPTY }
}

/// Active SPSC consumer cursor + optional held front state matching `core`.
pub(in crate::queues) open spec fn spsc_consumer_active<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    cursor: Option<SpscConsumerCursor<T, S>>,
    held: Option<SpscHeldFront<T, S>>,
    reader: PhysicalReader,
    view: ThreadView,
    need_loan: bool,
) -> bool {
    &&& core.spsc_attached()
    &&& reader.id() == core.spsc_reader_id()
    &&& !reader@.parked && !reader@.front_parked && !reader@.taken
    &&& 0 <= reader@.published <= spsc_front_ticket(reader)
    &&& (reader@.claimed() ==> !reader@.republished)
    &&& view.contains(reader@.seen)
    &&& held.is_some() == reader@.claimed()
    &&& if core.configuration().bounded_mode() {
        let meta = core.bounded_meta_opt().unwrap();
        &&& cursor.is_none()
        &&& core.initial_allocation_view() matches Some(alloc_seen) && view.contains(alloc_seen)
        &&& match held {
            Some(hf) => {
                &&& hf.front.ticket == reader@.ticket - 1
                &&& S::spsc_parked_front_valid(
                    meta.binding.slot_values(), core.spsc_registry_id(),
                    reader@.claim.unwrap(), view, hf.front,
                )
                &&& match hf.word_loan {
                    None => !reader@.loaned(),
                    Some(crate::queues::chunk::spsc_consumer::proof::SpscFrontWordLoan { bounded: Some(loan), growing: None }) => {
                        &&& loan.matches(reader)
                        &&& reader@.loan_floor == Some(loan.cell().1@)
                        &&& loan.cell().0 == hf.front.point
                    }
                    Some(_) => false,
                }
                &&& hf.word_loan.is_some() == need_loan
            }
            None => !reader@.loaned(),
        }
    } else {
        let proto = core.growing_protocol_opt().unwrap();
        &&& cursor matches Some(c) && {
            &&& c.valid_for(proto.consumer_park.constant(), view)
            &&& c.rmeta@.pending_handoff.is_none()
            &&& c.rmeta@.taken_vacancy.is_none()
            &&& match held {
                Some(hf) => hf.valid_for(
                    &proto.shared, proto.registry.id(),
                    c.share.resource().chunk_value().slot_values(),
                    reader, view, need_loan,
                ),
                None => reader@.loan_floor matches Some((tag, _)) && tag == 0,
            }
        }
    }
}

/// Current head chunk slot values for an active SPSC consumer (bounded or growing).
pub(in crate::queues) open spec fn spsc_active_slots<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    cursor: Option<SpscConsumerCursor<T, S>>,
) -> Seq<S> {
    if core.configuration().bounded_mode() {
        core.bounded_meta_opt().unwrap().binding.slot_values()
    } else {
        cursor.unwrap().share.resource().chunk_value().slot_values()
    }
}

/// Current head chunk pointer for an active SPSC consumer (bounded or growing).
pub(in crate::queues) open spec fn spsc_active_chunk_ptr<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    cursor: Option<SpscConsumerCursor<T, S>>,
) -> *mut Chunk<T, S> {
    if core.configuration().bounded_mode() {
        core.bounded_meta_opt().unwrap().binding.pointer()
    } else {
        cursor.unwrap().share.resource().pointer()
    }
}

/// Monotonicity of `spsc_consumer_active` under view extension.
pub(in crate::queues) proof fn spsc_consumer_active_later<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    cursor: Option<SpscConsumerCursor<T, S>>,
    held: Option<SpscHeldFront<T, S>>,
    reader: PhysicalReader,
    earlier: ThreadView,
    later: ThreadView,
    need_loan: bool,
)
    requires
        spsc_consumer_active(core, cursor, held, reader, earlier, need_loan),
        later.contains(earlier),
    ensures
        spsc_consumer_active(core, cursor, held, reader, later, need_loan),
{
    ThreadView::contains_trans(later, earlier, reader@.seen);
    if core.configuration().bounded_mode() {
        let meta = core.bounded_meta_opt().unwrap();
        ThreadView::contains_trans(later, earlier, core.initial_allocation_view().unwrap());
        if let Some(hf) = held {
            S::spsc_parked_front_valid_later(
                meta.binding.slot_values(), core.spsc_registry_id(),
                reader@.claim.unwrap(), earlier, later, hf.front,
            );
        }
    } else {
        let proto = core.growing_protocol_opt().unwrap();
        let c = cursor.unwrap();
        c.valid_later(proto.consumer_park.constant(), earlier, later);
        if let Some(hf) = held {
            hf.valid_later(
                &proto.shared, proto.registry.id(),
                c.share.resource().chunk_value().slot_values(),
                reader, earlier, later, need_loan,
            );
        }
    }
}

trait SpscSlotStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof witnesses vanish from native code"
    )]
    unsafe fn sc_slot_spsc_step(
        core: &Core<T, S>,
        head: i64,
        idx: usize,
        Tracked(shared): Tracked<&SpscShared<S>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(active): Tracked<&mut ErasedSpscActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(empty_out): Tracked<&mut Map<int, SpscEmptyObs>>,
        Ghost(for_peek): Ghost<bool>,
        Ghost(crossed): Ghost<bool>,
    ) -> (step: Option<Option<*mut Chunk<T, S>>>)
        requires
            (idx as int) == core.slot_index(head),
            0 <= core.slot_index(head) < core.ring_layout().slots(),
            core.slot_index(head) == spsc_front_ticket(*old(reader)) % (core.ring_layout().slots() as int),
            represents(head, 2 * spsc_front_ticket(*old(reader))),
            spsc_consumer_active(core, old(active).cursor, old(active).held, *old(reader), old(view)@, false),
            !old(empty_out).contains_key(0),
            shared.is_bounded() == core.configuration().bounded_mode(),
            shared.spsc_key().registry() == Some(registry.id()),
            shared.spsc_key().reader() == core.spsc_reader_id(),
            shared.spsc_key().slots() == core.ring_layout().slots() as int,
            registry.id() == core.spsc_registry_id(),
            core.configuration().bounded_mode() ==> {
                let meta = core.bounded_meta_opt().unwrap();
                &&& shared.constant().window == meta.key
                &&& shared.constant().initial == meta.initial
                &&& shared.constant().vacancy == S::link_vacancy()
                &&& shared.constant().payload == S::spsc_payload_word()
                &&& shared.constant().claim_history == S::spsc_claim_history()
                &&& shared.constant().same_item == S::spsc_same_item()
                &&& S::spsc_bounded_key_typed(shared.constant(), meta.binding.slot_values())
            },
            !core.configuration().bounded_mode() ==> {
                let proto = core.growing_protocol_opt().unwrap();
                &&& proto.matches_core(core)
                &&& *shared == proto.shared
                &&& *registry == proto.registry
            },
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& old(active).held.is_none()
                &&& old(active).cursor matches Some(c) && c.rmeta@.life_key.first == spsc_front_ticket(*old(reader))
            },
        ensures
            final(view)@.contains(old(view)@),
            old(reader)@.published <= final(reader)@.published,
            spsc_front_ticket(*final(reader)) == spsc_front_ticket(*old(reader)),
            crossed ==> step.is_some(),
            (old(active).held.is_some() || old(reader)@.republished) ==> step matches Some(Some(_)),
            match step {
                Some(Some(chunk_ptr)) => {
                    &&& !final(empty_out).contains_key(0)
                    &&& spsc_consumer_active(
                        core, final(active).cursor, final(active).held, *final(reader), final(view)@,
                        for_peek && S::spsc_needs_word_loan(),
                    )
                    &&& chunk_ptr == spsc_active_chunk_ptr(core, final(active).cursor)
                    &&& final(active).held matches Some(hf)
                    &&& hf.front.ticket == spsc_front_ticket(*old(reader))
                    &&& hf.front.index as int == core.slot_index(head)
                    &&& 0 <= core.slot_index(head) < spsc_active_slots(core, final(active).cursor).len()
                    &&& match old(active).held {
                        Some(prev) => {
                            &&& hf.front.claim == prev.front.claim
                            &&& S::spsc_readable_item(hf.front.readable) == S::spsc_readable_item(prev.front.readable)
                        }
                        None => true,
                    }
                }
                Some(None) => {
                    &&& old(active).held.is_none()
                    &&& !old(reader)@.republished
                    &&& spsc_consumer_active(
                        core, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
                    )
                    &&& final(active).held.is_none()
                    &&& final(reader)@.ticket == old(reader)@.ticket
                    &&& !final(reader)@.claimed()
                    &&& !final(reader)@.republished
                    &&& final(empty_out).contains_key(0)
                    &&& final(empty_out)[0].registry() == registry.id()
                    &&& final(empty_out)[0].ticket() == spsc_front_ticket(*old(reader))
                    &&& final(empty_out)[0].observed_from() == old(view)@
                }
                None => {
                    &&& !final(empty_out).contains_key(0)
                    &&& !core.configuration().bounded_mode()
                    &&& old(active).held.is_none()
                    &&& !old(reader)@.republished
                    &&& final(active).held.is_none()
                    &&& !final(reader)@.republished
                    &&& spsc_consumer_active(
                        core, final(active).cursor, final(active).held, *final(reader), final(view)@, false,
                    )
                    &&& final(active).cursor matches Some(c)
                        && c.rmeta@.life_key.first == spsc_front_ticket(*old(reader))
                }
            },
        opens_invariants any;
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
    /// Bounded-only front slot selection used by `select_bounded_front`.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn sc_slot_bounded<'a>(
        &'a self, head: i64, Ghost(binding): Ghost<FirstChunkBinding<T, S>>,
        Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(retained): Tracked<RetainedPoint<'_, S>>, Ghost(previous): Ghost<PriorFront<S>>,
    ) -> (result: (Option<&'a S>, Tracked<SlotObservation<S>>))
        requires
            lookup_ready(self, head, binding, shared, role, *old(reader), old(view)@, retained, previous),
        ensures
            result.0 matches Some(slot) ==> *slot == binding.slot_values()[self.slot_index(head)],
            selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                previous, old(reader)@, *final(reader), old(view)@, final(view)@,
                state_for_result(result.0.is_some()), result.1@),
        opens_invariants any
    {
        let ghost prior = *reader;
        let ghost start = view@;
        // SAFETY: The caller owns the bounded consumer cursor for this observation.
        let (_chunk_ptr, slot, state, receipt) = unsafe { Self::observe_head_slot(
            self, head, Ghost(binding), Tracked(shared), Tracked(role), Tracked(&mut *reader), Tracked(&mut *view),
            Tracked(retained), Ghost(previous),
        ) };
        proof {
            assert(selection_completed::<S>(shared.constant().window.cells[self.slot_index(head)], shared,
                previous, prior@, *reader, start, view@, state, receipt@));
            assert(state == FULL || state == EMPTY);
        }
        match state {
            FULL => {
                proof { assert(state_for_result(true) == state); }
                (Some(slot), receipt)
            }
            _ => {
                proof { assert(state_for_result(false) == state); }
                (None, receipt)
            }
        }
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Selects the current SPSC front slot's chunk pointer across bounded and growing queues,
    /// following at most one `LINK` transition when growing.
    ///
    /// # Safety
    ///
    /// The caller owns the sole SPSC consumer cursor and identifies the current absolute head.
    #[inline]
    #[allow(
        clippy::single_match,
        clippy::manual_map,
        reason = "proof branch erases from native Rust and Verus avoids Option::map closure"
    )]
    #[verus_spec(found =>
        with Tracked(active): Tracked<&mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(for_peek): Ghost<bool>
            -> empty: Tracked<Option<EmptyObservation>>
        requires
            spsc_consumer_active(self, old(active).cursor, old(active).held, *old(reader), old(view)@, false),
            represents(head, 2 * spsc_front_ticket(*old(reader))),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@,
                found.is_some() && for_peek && S::spsc_needs_word_loan(),
            ),
            old(reader)@.published <= final(reader)@.published,
            spsc_front_ticket(*final(reader)) == spsc_front_ticket(*old(reader)),
            (old(active).held.is_some() || old(reader)@.republished) ==> found.is_some(),
            found.is_some() == final(active).held.is_some(),
            found.is_none() == empty@.is_some(),
            found matches Some((chunk_ptr, idx)) ==> {
                &&& chunk_ptr == spsc_active_chunk_ptr(self, final(active).cursor)
                &&& idx as int == self.slot_index(head)
                &&& final(active).held matches Some(hf)
                &&& hf.front.ticket == spsc_front_ticket(*old(reader))
                &&& hf.front.index == idx
                &&& (idx as int) < spsc_active_slots(self, final(active).cursor).len()
                &&& match old(active).held {
                    Some(prev) => {
                        &&& hf.front.claim == prev.front.claim
                        &&& S::spsc_readable_item(hf.front.readable) == S::spsc_readable_item(prev.front.readable)
                    }
                    None => true,
                }
            },
            found.is_none() ==> {
                &&& final(active).held.is_none()
                &&& final(reader)@.ticket == old(reader)@.ticket
                &&& !final(reader)@.claimed()
                &&& !final(reader)@.republished
                &&& empty@ matches Some(e)
                    && e.registry() == self.spsc_registry_id()
                    && e.ticket() == spsc_front_ticket(*old(reader))
                    && e.observed_from().contains(old(view)@)
                    && final(view)@.contains(e.observed_from())
            },
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_slot_spsc(
        &self,
        head: i64,
    ) -> Option<(*mut Chunk<T, S>, usize)> {
        self.ring_config().slots_are_power_of_two();
        let idx = self.index(head);
        proof_decl! {
            let ghost orig_ticket = spsc_front_ticket(*reader);
            let ghost orig_pub = reader@.published;
            let ghost orig_view = view@;
            let ghost orig_held = active.held;
            let ghost orig_repub = reader@.republished;
            let ghost mut crossed = false;
            self.index_in_ring(head, orig_ticket);
            let ghost slot_idx = self.slot_index(head);
            let tracked (shared, registry) = self.borrow_spsc_invariant();
            let tracked mut out_empty: Option<EmptyObservation> = None;
            let tracked mut empty_map = Map::<int, EmptyObservation>::tracked_empty();
        }
        let mut _result: Option<(*mut Chunk<T, S>, usize)> = None;
        verus_exec_expr! {
            loop
                invariant_except_break
                    spsc_consumer_active(self, active.cursor, active.held, *reader, view@, false),
                    active.held == orig_held,
                    !crossed ==> reader@.republished == orig_repub,
                    crossed ==> !orig_repub,
                    out_empty.is_none(),
                    !empty_map.contains_key(0),
                    crossed ==> {
                        &&& !self.configuration().bounded_mode()
                        &&& active.held.is_none()
                        &&& active.cursor matches Some(c) && c.rmeta@.life_key.first == orig_ticket
                    },
                invariant
                    idx as int == slot_idx,
                    self.slot_index(head) == slot_idx,
                    0 <= slot_idx < self.ring_layout().slots(),
                    slot_idx == orig_ticket % (self.ring_layout().slots() as int),
                    represents(head, 2 * orig_ticket),
                    view@.contains(orig_view),
                    orig_pub <= reader@.published <= orig_ticket,
                    spsc_front_ticket(*reader) == orig_ticket,
                    shared.is_bounded() == self.configuration().bounded_mode(),
                    shared.spsc_key().registry() == Some(registry.id()),
                    shared.spsc_key().reader() == self.spsc_reader_id(),
                    shared.spsc_key().slots() == self.ring_layout().slots() as int,
                    registry.id() == self.spsc_registry_id(),
                    self.configuration().bounded_mode() ==> {
                        let meta = self.bounded_meta_opt().unwrap();
                        &&& shared.constant().window == meta.key
                        &&& shared.constant().initial == meta.initial
                        &&& shared.constant().vacancy == S::link_vacancy()
                        &&& shared.constant().payload == S::spsc_payload_word()
                        &&& shared.constant().claim_history == S::spsc_claim_history()
                        &&& shared.constant().same_item == S::spsc_same_item()
                        &&& S::spsc_bounded_key_typed(shared.constant(), meta.binding.slot_values())
                    },
                    !self.configuration().bounded_mode() ==> {
                        let proto = self.growing_protocol_opt().unwrap();
                        &&& proto.matches_core(self)
                        &&& *shared == proto.shared
                        &&& *registry == proto.registry
                    },
                ensures
                    view@.contains(orig_view),
                    orig_pub <= reader@.published <= orig_ticket,
                    spsc_consumer_active(
                        self, active.cursor, active.held, *reader, view@,
                        _result.is_some() && for_peek && S::spsc_needs_word_loan(),
                    ),
                    spsc_front_ticket(*reader) == orig_ticket,
                    (orig_held.is_some() || orig_repub) ==> _result.is_some(),
                    _result.is_some() == active.held.is_some(),
                    _result.is_none() == out_empty.is_some(),
                    _result matches Some((chunk_ptr, out_idx)) ==> {
                        &&& chunk_ptr == spsc_active_chunk_ptr(self, active.cursor)
                        &&& out_idx as int == self.slot_index(head)
                        &&& active.held matches Some(hf)
                        &&& hf.front.ticket == orig_ticket
                        &&& hf.front.index == out_idx
                        &&& (out_idx as int) < spsc_active_slots(self, active.cursor).len()
                        &&& match orig_held {
                            Some(prev) => {
                                &&& hf.front.claim == prev.front.claim
                                &&& S::spsc_readable_item(hf.front.readable) == S::spsc_readable_item(prev.front.readable)
                            }
                            None => true,
                        }
                    },
                    _result.is_none() ==> {
                        &&& active.held.is_none()
                        &&& reader@.ticket == orig_ticket
                        &&& !reader@.claimed()
                        &&& !reader@.republished
                        &&& out_empty matches Some(e)
                            && e.registry() == self.spsc_registry_id()
                            && e.ticket() == orig_ticket
                            && e.observed_from().contains(orig_view)
                            && view@.contains(e.observed_from())
                    },
                decreases if crossed { 0nat } else { 1nat },
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns its active SPSC cursor at `head`.
                let step = unsafe {
                    Self::sc_slot_spsc_step(
                        self, head, idx, Tracked(shared), Tracked(registry),
                        Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut empty_map), Ghost(for_peek), Ghost(crossed),
                    )
                };
                proof { ThreadView::contains_trans(view@, iter_view, orig_view); }
                match step {
                    Some(found) => {
                        _result = match found {
                            Some(chunk_ptr) => Some((chunk_ptr, idx)),
                            None => {
                                proof { out_empty = Some(empty_map.tracked_remove(0)); }
                                None
                            }
                        };
                        break;
                    }
                    None => {
                        proof { crossed = true; }
                    }
                }
            }
        }
        proof_with! { |= Tracked(out_empty) }
        _result
    }

    /// Borrows the slot at `idx` from an already-selected head chunk pointer without borrowing
    /// `ConsumerCursor::rmeta` (allowing disjoint mutation of `rmeta` during `take`/`republish`).
    ///
    /// # Safety
    ///
    /// `chunk_ptr` must be the live current head chunk matched by `share` (growing) or `bounded_chunk` (bounded),
    /// and `idx` must lie within this queue's ring layout.
    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked proof arguments share the borrow lifetime"
    )]
    #[verus_spec(slot =>
        with Tracked(share): Tracked<Option<&'a Frac<ChunkLease<T, S>>>>,
            Tracked(view): Tracked<&ViewSeen>
        requires
            self.spsc_attached(),
            (idx as int) < self.ring_layout().slots(),
            if self.configuration().bounded_mode() {
                let meta = self.bounded_meta_opt().unwrap();
                &&& chunk_ptr == meta.binding.pointer()
                &&& self.initial_allocation_view() matches Some(alloc_seen) && view@.contains(alloc_seen)
            } else {
                &&& share matches Some(sh)
                &&& sh.resource().binds(chunk_ptr)
                &&& sh.resource().chunk_value().slot_values().len() == self.ring_layout().slots()
                &&& view@.contains(sh.resource().initialized_at())
            },
        ensures
            if self.configuration().bounded_mode() {
                *slot == self.bounded_meta_opt().unwrap().binding.slot_values()[idx as int]
            } else {
                *slot == share.unwrap().resource().chunk_value().slot_values()[idx as int]
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn borrow_spsc_slot<'a>(
        &'a self,
        chunk_ptr: *mut Chunk<T, S>,
        idx: usize,
    ) -> &'a S {
        proof_decl! {
            let tracked lease: &'a ChunkLease<T, S> = if self.configuration().bounded_mode() {
                let ghost meta = self.bounded_meta_opt().unwrap();
                let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                let tracked (lease, _) = initial.head_loan(
                    self.head_chunk_id(), self.tail_chunk_loc(),
                    meta.binding.pointer(), meta.binding.slot_values(),
                );
                ThreadView::contains_trans(view@, initial.seen(), lease.initialized_at());
                lease
            } else {
                share.tracked_unwrap().borrow()
            };
        }
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease), Tracked(view)) } };
        // SAFETY: `idx` lies within the current head chunk's ring.
        unsafe { chunk.slot_by_index(idx) }
    }

    /// Returns the first published slot, following `LINK` while growing.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer cursor and identifies the current absolute head.
    /// Its reference must end before another consumer operation can clear or recycle the slot.
    #[inline]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        clippy::question_mark,
        reason = "sc_slot is retained for unit verification and Verus proof_with avoids ?"
    )]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&'a mut SpscActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(for_peek): Ghost<bool>
        requires
            spsc_consumer_active(self, old(active).cursor, old(active).held, *old(reader), old(view)@, false),
            represents(head, 2 * spsc_front_ticket(*old(reader))),
        ensures
            final(view)@.contains(old(view)@),
            spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), final(view)@,
                result.is_some() && for_peek && S::spsc_needs_word_loan(),
            ),
            spsc_front_ticket(*final(reader)) == spsc_front_ticket(*old(reader)),
            old(active).held.is_some() ==> result.is_some(),
            result.is_some() == final(active).held.is_some(),
            result matches Some(slot) ==> {
                &&& 0 <= self.slot_index(head) < spsc_active_slots(self, final(active).cursor).len()
                &&& *slot == spsc_active_slots(self, final(active).cursor)[self.slot_index(head)]
            },
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_slot<'a>(&'a self, head: i64) -> Option<&'a S> {
        proof_decl! { let tracked _empty; }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader),
                Tracked(&mut *view), Ghost(for_peek) => Tracked(_empty)
            }
            self.sc_slot_spsc(head)
        }) else {
            return None;
        };
        proof_decl! {
            let tracked share_ref: Option<&'a Frac<ChunkLease<T, S>>> =
                if self.configuration().bounded_mode() {
                    None
                } else {
                    let tracked c = active.cursor.tracked_borrow();
                    ThreadView::contains_trans(view@, c.seen, c.share.resource().initialized_at());
                    Some(&c.share)
                };
        }
        // SAFETY: `chunk_ptr` is the live current head chunk matched by `cursor` or `bounded_chunk`.
        let slot = unsafe {
            proof_with! { Tracked(share_ref), Tracked(&*view) }
            self.borrow_spsc_slot(chunk_ptr, idx)
        };
        Some(slot)
    }

    /// Samples the advertised head and selects the front through bounded selection.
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
            expose_selection_key_bounded::<S>(shared);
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
        let (selected, _obs) = verus_exec_expr! { unsafe {
            self.sc_slot_bounded(
                position, Ghost(binding), Tracked(shared), Tracked(role), Tracked(reader), Tracked(view),
                Tracked(retained), Ghost(previous),
            )
        } };
        proof_decl! { observation = _obs.get(); }
        proof_with! { |= (Tracked(cursor), Ghost(head), Tracked(observation)) }
        (selected, position)
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> SpscSlotStep<T, S> for Core<T, S> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof witnesses vanish from native code"
    )]
    unsafe fn sc_slot_spsc_step(
        core: &Core<T, S>,
        head: i64,
        idx: usize,
        _shared: Tracked<&SpscShared<S>>,
        _registry: Tracked<&SpscRegistry>,
        _active: Tracked<&mut ErasedSpscActiveFront<T, S>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _empty_out: Tracked<&mut Map<int, SpscEmptyObs>>,
        _for_peek: Ghost<bool>,
        _crossed: Ghost<bool>,
    ) -> Option<Option<*mut Chunk<T, S>>> {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked empty_out = _empty_out.get();
            let ghost for_peek = _for_peek@;
            let ghost crossed = _crossed@;
            let ghost orig_ticket = spsc_front_ticket(*reader);
            let ghost slot_idx = core.slot_index(head);
            let ghost iter_view = view@;
            let ghost iter_slots = spsc_active_slots(core, active.cursor);
            let tracked mut active_cursor: Option<(
                crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>,
                Frac<ChunkLease<T, S>>,
                vstd::shared::Shared<crate::queues::verus::entry_markers::MarkerInvariant>,
                crate::queues::verus::entry_markers::EntrySeen,
                SpscTicketInstance,
                crate::queues::verus::chunk_window::SideRight,
                Ghost<ThreadView>,
            )> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;
            if core.configuration().bounded_mode() {
                let ghost meta = core.bounded_meta_opt().unwrap();
                let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                let tracked pair = initial.head_loan(
                    core.head_chunk_id(), core.tail_chunk_loc(),
                    meta.binding.pointer(), meta.binding.slot_values(),
                );
                ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                bounded_pair = Some(pair);
            } else {
                let tracked ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                } = active.cursor.tracked_take();
                ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                inst_opt = Some(instance.clone());
                rmeta_opt = Some(rmeta);
                active_cursor = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
            }
            let tracked (lease_ref, head_chunk_ref) = if core.configuration().bounded_mode() {
                bounded_pair.tracked_unwrap()
            } else {
                let tracked ac = active_cursor.tracked_borrow();
                (ac.1.borrow(), &ac.0)
            };
            let tracked prior_held = if active.held.is_some() {
                Some(active.held.tracked_take())
            } else {
                None
            };
        }
        // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
        let chunk_ptr = unsafe {
            proof_with! { Tracked(head_chunk_ref) }
            padded_get(&core.consumer).read_chunk()
        };
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `idx` comes from the current chunk's power-of-two ring.
        let slot = unsafe { chunk.slot_by_index(idx) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if core.configuration().bounded_mode() {
                if let Some(hf) = &prior_held {
                    assert(hf.word_loan_matches(shared, *reader));
                    assert(hf.valid_for(shared, registry.id(), iter_slots, *reader, view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_spsc(
                Tracked(shared), Tracked(registry), Tracked(&mut *reader),
                Tracked(&mut rmeta_opt), Tracked(inst_opt), Tracked(prior_held),
                Tracked(&mut *view), Ghost(iter_slots), Ghost(for_peek),
            )
        } };
        proof_decl! {
            let tracked mut rebuilt_cursor: Option<ConsumerCursor<T, S>> = None;
            if !core.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    active_cursor.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                rebuilt_cursor = Some(ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                });
            }
        }
        match state {
            FULL => {
                proof_decl! {
                    let tracked hf = _obs.get().full.tracked_unwrap();
                    if !core.configuration().bounded_mode() {
                        let tracked c = rebuilt_cursor.tracked_unwrap();
                        let tracked proto = core.borrow_growing_protocol();
                        c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                        active.cursor = Some(c);
                    } else {
                        ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                        assert(hf.word_loan_matches(shared, *reader));
                    }
                    active.held = Some(hf);
                }
                Some(Some(chunk_ptr))
            }
            LINK => {
                proof_decl! {
                    assert(!core.configuration().bounded_mode());
                    assert(!crossed);
                    let tracked link_obs = _obs.get().link.tracked_unwrap();
                    let tracked proto = core.borrow_growing_protocol();
                    let tracked c = rebuilt_cursor.tracked_unwrap();
                    ThreadView::contains_trans(view@, iter_view, c.seen);
                    let tracked next_c;
                }
                // SAFETY: The growing consumer acquired LINK at `head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Tracked(proto), Tracked(&mut *reader), Tracked(c), Tracked(link_obs),
                        Tracked(&mut *view) => Tracked(next_c)
                    }
                    core.sc_advance_chunk_spsc(chunk_ptr, head);
                }
                proof_decl! {
                    active.cursor = Some(next_c);
                }
                None
            }
            _ => {
                proof_decl! {
                    let tracked empty_obs = _obs.get().empty.tracked_unwrap();
                    if !core.configuration().bounded_mode() {
                        let tracked c = rebuilt_cursor.tracked_unwrap();
                        let tracked proto = core.borrow_growing_protocol();
                        c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                        active.cursor = Some(c);
                    } else {
                        ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                    }
                    empty_out.tracked_insert(0, empty_obs);
                }
                Some(None)
            }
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
