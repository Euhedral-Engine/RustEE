// verus: proven
//! Selects the actual front slot from the consumer's current chunk (bounded and growing,
//! across SPSC, live multi-producer, and stationary bounded multi-producer protocols).

use super::{Core, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::SpscEmptyObs;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::EMPTY;
use crate::queues::chunk::front_selection::{
    self, PriorFront, RetainedPoint, SelectionInvariant, SlotObservation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::mp_consumer_window::{
    give_back_bmp_held, mp_cursor_borrowed_any_later, mp_held_entry_valid_later,
};
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{SpscRegistry, SpscShared};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::unified_consumer::{
    UnifiedBmpHeld, UnifiedConsumerOps, UnifiedConsumerWindow,
};
use crate::queues::chunk::{Chunk, FULL, LINK};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{
    Claim, ConsumerRight, belongs_to, close_mc_reader, open_mc_reader,
};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

use super::FirstChunkBinding;
#[cfg(verus_keep_ghost)]
use super::activation::physical::physical_cells;
#[cfg(verus_keep_ghost)]
use super::mp_protocol::{MpActiveFront, mp_consumer_active, mp_consumer_active_later};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::front_selection::{
    expose_selection_key_bounded, front_repeat_ready, selection_completed, selection_key_matches,
    selection_ready,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::live_window_types::ConsumerShare;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{
    SpscConsumerCursor, SpscHeldFront, SpscReaderToken, SpscTicketInstance,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::growing_protocol::consumer_cursor::ConsumerCursor;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use crate::queues::core::assembly::growing_protocol::consumer_cursor::SpscActiveFront;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor as MpConsumerCursor, ConsumerHeadState, mp_entry_right_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_consumer_transitions::MpCrossLinkRetirement;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Hold;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::remaining;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::ConsumerMode;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::EmptyObservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

pub(in crate::queues) use crate::queues::erased_queue_types::UnifiedActiveFront;

verus! {

broadcast use group_thread_view_axioms;

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// True when this `Core` carries any verified consumer protocol (SPSC, live MP, or bounded MP).
    pub(in crate::queues) open spec fn has_consumer_protocol(&self) -> bool {
        self.spsc_attached() || self.mp_attached() || self.bounded_mp_attached()
    }

    /// Selects the active consumer protocol mode attached to this `Core`.
    pub(in crate::queues) open spec fn consumer_mode(&self) -> ConsumerMode
        recommends self.has_consumer_protocol(),
    {
        if self.spsc_attached() {
            ConsumerMode::Spsc
        } else if self.mp_attached() {
            ConsumerMode::LiveMp
        } else {
            ConsumerMode::BoundedMp
        }
    }

    /// Proves that `spsc_attached`, `mp_attached`, and `bounded_mp_attached` are mutually exclusive.
    pub(in crate::queues) proof fn expose_consumer_mode(tracked &self)
        requires self.has_consumer_protocol(),
        ensures
            (self.consumer_mode() is Spsc) <==> self.spsc_attached(),
            (self.consumer_mode() is LiveMp) <==> self.mp_attached(),
            (self.consumer_mode() is BoundedMp) <==> self.bounded_mp_attached(),
    {
        let tracked _ = self.borrow_unified_invs();
    }
}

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

/// Unified active consumer state matching `core` across SPSC, live MP, and stationary bounded MP.
pub(in crate::queues) open spec fn unified_consumer_active<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
    reader: Option<PhysicalReader>,
    view: ThreadView,
    need_loan: bool,
) -> bool {
    &&& core.has_consumer_protocol()
    &&& match core.consumer_mode() {
        ConsumerMode::Spsc => {
            &&& core.spsc_attached()
            &&& active.spsc matches Some(sa)
            &&& active.mp.is_none()
            &&& active.bmp_held.is_none()
            &&& reader matches Some(r)
            &&& spsc_consumer_active(core, sa.cursor, sa.held, r, view, need_loan)
        }
        ConsumerMode::LiveMp => {
            &&& core.mp_attached()
            &&& active.spsc.is_none()
            &&& active.mp matches Some(ma)
            &&& active.bmp_held.is_none()
            &&& mp_consumer_active(
                core.mp_live_shared().constant(),
                core.head_chunk_id(),
                ma.cursor,
                ma.held,
                view,
                need_loan,
            )
        }
        ConsumerMode::BoundedMp => {
            let bmp = core.bounded_mp_protocol_opt().unwrap()@;
            &&& core.bounded_mp_attached()
            &&& active.spsc.is_none()
            &&& active.mp.is_none()
            &&& reader matches Some(r)
            &&& r.id() == bmp.consumer_id()
            &&& !r@.parked
            &&& !r@.claimed()
            &&& r@.published <= r@.ticket
            &&& view.contains(r@.seen)
            &&& active.bmp_held.is_some() == r@.loaned()
            &&& match active.bmp_held {
                None => !need_loan,
                Some(bh) => {
                    &&& 0 <= r@.published
                    &&& bh.meta.index < bmp.slots().len()
                    &&& <Chunk<T, S> as UnifiedConsumerWindow<T, S>>::bmp_held_valid(
                        Some(bmp.key()), &bmp, &bmp.slots()[bh.meta.index as int], bmp.slots(), r, bh, view,
                    )
                    &&& S::front_readable_valid(
                        &bmp.slots()[bh.meta.index as int], bh.readable, None, view,
                    )
                }
            }
        }
    }
}

/// Current unretired front position (ticket) across all three protocols.
pub(in crate::queues) open spec fn unified_front_ticket<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
    reader: Option<PhysicalReader>,
) -> int {
    match core.consumer_mode() {
        ConsumerMode::Spsc => spsc_front_ticket(reader.unwrap()),
        ConsumerMode::LiveMp => active.mp.unwrap().cursor.head_tok@.gen_consumed,
        ConsumerMode::BoundedMp => reader.unwrap()@.ticket,
    }
}

/// Current head chunk slot values across all three protocols.
pub(in crate::queues) open spec fn unified_active_slots<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
) -> Seq<S> {
    match core.consumer_mode() {
        ConsumerMode::Spsc => spsc_active_slots(core, active.spsc.unwrap().cursor),
        ConsumerMode::LiveMp =>
            active.mp.unwrap().cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values(),
        ConsumerMode::BoundedMp => core.bounded_mp_protocol_opt().unwrap()@.slots(),
    }
}

/// Current head chunk pointer across all three protocols.
pub(in crate::queues) open spec fn unified_active_chunk_ptr<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
) -> *mut Chunk<T, S> {
    match core.consumer_mode() {
        ConsumerMode::Spsc => spsc_active_chunk_ptr(core, active.spsc.unwrap().cursor),
        ConsumerMode::LiveMp => active.mp.unwrap().cursor.gen_receipt.1@.1.pointer,
        ConsumerMode::BoundedMp => core.bounded_mp_protocol_opt().unwrap()@.binding().pointer(),
    }
}

/// True when the active consumer currently holds a loaned/claimed front slot.
pub(in crate::queues) open spec fn unified_held_some<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
) -> bool {
    match core.consumer_mode() {
        ConsumerMode::Spsc => active.spsc.unwrap().held.is_some(),
        ConsumerMode::LiveMp => active.mp.unwrap().held.is_some(),
        ConsumerMode::BoundedMp => active.bmp_held.is_some(),
    }
}

/// True when the front slot is guaranteed already occupied (held or SPSC-republished).
pub(in crate::queues) open spec fn unified_front_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
    reader: Option<PhysicalReader>,
) -> bool {
    match core.consumer_mode() {
        ConsumerMode::Spsc => active.spsc.unwrap().held.is_some() || reader.unwrap()@.republished,
        ConsumerMode::LiveMp => active.mp.unwrap().held.is_some(),
        ConsumerMode::BoundedMp => active.bmp_held.is_some(),
    }
}

/// The logical item held in the current front slot across all three protocols.
pub(in crate::queues) open spec fn unified_held_item<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
) -> T {
    match core.consumer_mode() {
        ConsumerMode::Spsc =>
            S::item(active.spsc.unwrap().held.unwrap().front.claim.record().payload),
        ConsumerMode::LiveMp => active.mp.unwrap().held.unwrap().meta.item,
        ConsumerMode::BoundedMp => active.bmp_held.unwrap().meta.occ.value,
    }
}

/// Monotonicity of `unified_consumer_active` under view extension.
pub(in crate::queues) proof fn unified_consumer_active_later<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    active: UnifiedActiveFront<T, S>,
    reader: Option<PhysicalReader>,
    earlier: ThreadView,
    later: ThreadView,
    need_loan: bool,
)
    requires
        unified_consumer_active(core, active, reader, earlier, need_loan),
        later.contains(earlier),
    ensures
        unified_consumer_active(core, active, reader, later, need_loan),
{
    match core.consumer_mode() {
        ConsumerMode::Spsc => {
            let sa = active.spsc.unwrap();
            spsc_consumer_active_later(
                core, sa.cursor, sa.held, reader.unwrap(), earlier, later, need_loan,
            );
        }
        ConsumerMode::LiveMp => {
            let ma = active.mp.unwrap();
            mp_consumer_active_later(
                core.mp_live_shared().constant(),
                core.head_chunk_id(),
                ma.cursor,
                ma.held,
                earlier,
                later,
                need_loan,
            );
        }
        ConsumerMode::BoundedMp => {
            let r = reader.unwrap();
            ThreadView::contains_trans(later, earlier, r@.seen);
            if let Some(bh) = active.bmp_held {
                let bmp = core.bounded_mp_protocol_opt().unwrap()@;
                S::front_readable_valid_later(
                    &bmp.slots()[bh.meta.index as int], bh.readable, None, earlier, later,
                );
            }
        }
    }
}

/// Re-establishes `mp_consumer_active` after `sc_commit_head_unified` advances `head_tok` on a live-MP core.
pub(in crate::queues) proof fn mp_cursor_after_head_commit<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    old_cursor: MpConsumerCursor<T, S>,
    new_cursor: MpConsumerCursor<T, S>,
    held: Option<crate::queues::chunk::unified_consumer::UnifiedMpHeld<T, S, Chunk<T, S>>>,
    before: ThreadView,
    after: ThreadView,
    new_tip: nat,
    target: int,
)
    requires
        core.mp_attached(),
        after.contains(before),
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            old_cursor,
            held,
            before,
            false,
        ),
        old_cursor.head_tok@.head_pos <= 2 * target <= 2 * old_cursor.head_tok@.gen_consumed,
        new_cursor.head_tok.id() == old_cursor.head_tok.id(),
        new_cursor.head_tok@ == (ConsumerHeadState {
            head_tip: new_tip,
            head_pos: 2 * target,
            head_view: after,
            ..old_cursor.head_tok@
        }),
        new_cursor.share == old_cursor.share,
        new_cursor.reader == old_cursor.reader,
        new_cursor.entry == old_cursor.entry,
        new_cursor.give == old_cursor.give,
        new_cursor.head_chunk == old_cursor.head_chunk,
        new_cursor.gen_receipt == old_cursor.gen_receipt,
    ensures
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            new_cursor,
            held,
            after,
            false,
        ),
{
    let ghost key = core.mp_live_shared().constant();
    let ghost old_sh = old_cursor.share.unwrap();
    mp_cursor_borrowed_any_later(
        key,
        MpConsumerCursor { share: None, ..old_cursor },
        old_sh,
        held,
        before,
        after,
    );
    if let Some(h) = held {
        let ghost slots = old_cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values();
        mp_held_entry_valid_later(
            key,
            &slots[h.meta.index as int],
            slots,
            old_cursor,
            h,
            before,
            after,
            false,
        );
    }
    ThreadView::contains_refl(after);
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Restores any peek-time compact word loan (SPSC / live MP) and, when `give_back_bmp` is set,
    /// returns a stationary bounded-MP slot loan to `Published` with zero runtime instructions.
    pub(in crate::queues) proof fn release_unified_peek_loan(
        tracked &self,
        tracked active: &mut UnifiedActiveFront<T, S>,
        tracked reader: &mut Option<PhysicalReader>,
        tracked view: &mut ViewSeen,
        tracked credit: OpenInvariantCredit,
        give_back_bmp: bool,
    )
        requires
            unified_consumer_active(
                self,
                *old(active),
                *old(reader),
                old(view)@,
                unified_held_some(self, *old(active)) && S::spsc_needs_word_loan(),
            ),
            (self.consumer_mode() is BoundedMp && give_back_bmp && old(active).bmp_held.is_none())
                ==> old(reader).unwrap()@.at_published_head(),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            self.consumer_mode() is Spsc ==> {
                &&& *final(reader) matches Some(fr)
                &&& *old(reader) matches Some(or)
                &&& fr.id() == or.id()
                &&& fr@.ticket == or@.ticket
                &&& fr@.published == or@.published
                &&& fr@.claim == or@.claim
                &&& fr@.republished == or@.republished
                &&& final(active).spsc.unwrap().cursor == old(active).spsc.unwrap().cursor
                &&& final(active).spsc.unwrap().held.is_some() == old(active).spsc.unwrap().held.is_some()
                &&& (old(active).spsc.unwrap().held matches Some(oh) ==>
                    final(active).spsc.unwrap().held matches Some(nh) && nh.front == oh.front)
            },
            self.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& final(active).mp.unwrap().cursor.head_tok.id()
                    == old(active).mp.unwrap().cursor.head_tok.id()
                &&& final(active).mp.unwrap().cursor.head_tok@.gen_consumed
                    == old(active).mp.unwrap().cursor.head_tok@.gen_consumed
                &&& final(active).mp.unwrap().cursor.head_tok@.head_pos
                    == old(active).mp.unwrap().cursor.head_tok@.head_pos
                &&& final(active).mp.unwrap().cursor.head_tok@.gen_stamp
                    == old(active).mp.unwrap().cursor.head_tok@.gen_stamp
                &&& final(active).mp.unwrap().held.is_some() == old(active).mp.unwrap().held.is_some()
                &&& (old(active).mp.unwrap().held matches Some(oh) ==>
                    final(active).mp.unwrap().held matches Some(nh)
                        && nh.readable == oh.readable
                        && nh.meta == oh.meta
                        && nh.word_loan.is_none())
            },
            self.consumer_mode() is BoundedMp ==> {
                &&& *final(reader) matches Some(fr)
                &&& *old(reader) matches Some(or)
                &&& fr.id() == or.id()
                &&& fr@.ticket == or@.ticket
                &&& fr@.published == or@.published
                &&& if give_back_bmp {
                    &&& final(active).bmp_held.is_none()
                    &&& !fr@.parked
                    &&& !fr@.claimed()
                    &&& !fr@.loaned()
                    &&& !fr@.taken
                } else {
                    *final(active) == *old(active) && *final(reader) == *old(reader)
                }
            },
        opens_invariants any
    {
        self.expose_consumer_mode();
        match self.consumer_mode() {
            ConsumerMode::Spsc => {
                let tracked mut sa = active.spsc.tracked_take();
                let tracked r = reader.tracked_borrow_mut();
                self.restore_active_word_loan(&mut sa, r, view@, credit);
                active.spsc = Some(sa);
            }
            ConsumerMode::LiveMp => {
                let tracked mut ma = active.mp.tracked_take();
                self.restore_mp_word_loan_on_core(&mut ma, view@, credit);
                active.mp = Some(ma);
            }
            ConsumerMode::BoundedMp => {
                if give_back_bmp && active.bmp_held.is_some() {
                    let tracked bmp = self.borrow_bounded_mp_protocol();
                    let tracked bh = active.bmp_held.tracked_take();
                    let tracked r = reader.tracked_borrow_mut();
                    let ghost slots = bmp.slots();
                    let ghost idx = bh.meta.index;
                    give_back_bmp_held(bmp, r, bh, view, credit, &slots[idx as int], slots);
                }
            }
        }
    }

    /// Unparks an acquired multi-consumer claim right into a unified active consumer front across
    /// SPSC, live multi-producer, and stationary bounded multi-producer protocols.
    pub(in crate::queues) proof fn unpark_mc_active(
        tracked &self,
        tracked right: ConsumerRight,
        tracked c1: OpenInvariantCredit,
        tracked c2: OpenInvariantCredit,
        tracked c3: OpenInvariantCredit,
        tracked c4: OpenInvariantCredit,
    ) -> (tracked out: (
        Claim,
        ViewSeen,
        Ghost<CellId>,
        UnifiedActiveFront<T, S>,
        Option<PhysicalReader>,
    ))
        requires
            self.has_mc_consumer_protocol(),
            belongs_to(right, self.claim_flag()),
            forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> {
                &&& right.2 matches Some(lease)
                &&& lease.physical().id() == id
                &&& lease.head() == self.head_counter().loc()
            },
        ensures
            out.0 == right.0,
            out.1 == right.1,
            out.2@ == self.head_counter().loc(),
            out.0.id() == self.claim_flag() && out.0@.1 && out.0@.4.is_none(),
            out.1@.contains(out.0@.2),
            unified_consumer_active(self, out.3, out.4, out.1@, false),
            out.4 matches Some(r) && {
                &&& out.0@.3 == Some(r.id())
                &&& (out.0@.5 matches Some(prev) ==> prev <= unified_front_ticket(self, out.3, out.4))
                &&& (self.consumer_mode() is Spsc ==> {
                    &&& r.id() == self.spsc_reader_id()
                    &&& r@.published == spsc_front_ticket(r)
                    &&& right.2 matches Some(lease) && r@.published == lease.physical()@.published
                })
                &&& (self.consumer_mode() is LiveMp ==> {
                    &&& r.id() == self.mp_reader_id()
                    &&& r@.loaned()
                    &&& out.1@.contains(r@.seen)
                    &&& out.3.mp.unwrap().cursor.head_tok@.head_pos
                        == 2 * out.3.mp.unwrap().cursor.head_tok@.gen_consumed
                    &&& right.2 matches Some(lease)
                        && out.3.mp.unwrap().cursor.head_tok@.gen_consumed == lease.physical()@.published
                })
                &&& (self.consumer_mode() is BoundedMp ==> {
                    &&& r.id() == self.bmp_reader_id()
                    &&& r@.at_published_head()
                    &&& right.2 matches Some(lease) && r@.published == lease.physical()@.published
                })
            },
        opens_invariants any
    {
        self.expose_consumer_mode();
        match self.consumer_mode() {
            ConsumerMode::Spsc => {
                assert(self.mc_reader_enrolled(self.spsc_reader_id()));
                let tracked (claim, seen, mut phys, Ghost(head)) =
                    open_mc_reader(right, self.claim_flag());
                let tracked (sa, _none) =
                    self.unpark_spsc_consumer(&mut phys, None, seen, c1, c2, c3, c4);
                let tracked active = UnifiedActiveFront { spsc: Some(sa), mp: None, bmp_held: None };
                (claim, seen, Ghost(head), active, Some(phys))
            }
            ConsumerMode::LiveMp => {
                assert(self.mc_reader_enrolled(self.mp_reader_id()));
                let tracked (claim, seen, mut phys, Ghost(head)) =
                    open_mc_reader(right, self.claim_flag());
                let tracked ma = self.unpark_mp_active(&mut phys, seen, c1);
                let tracked active = UnifiedActiveFront { spsc: None, mp: Some(ma), bmp_held: None };
                (claim, seen, Ghost(head), active, Some(phys))
            }
            ConsumerMode::BoundedMp => {
                assert(self.mc_reader_enrolled(self.bmp_reader_id()));
                let tracked (claim, seen, phys, Ghost(head)) =
                    open_mc_reader(right, self.claim_flag());
                let tracked active = UnifiedActiveFront { spsc: None, mp: None, bmp_held: None };
                (claim, seen, Ghost(head), active, Some(phys))
            }
        }
    }

    /// Re-parks an active unified consumer front and restores its multi-consumer claim right.
    pub(in crate::queues) proof fn park_mc_active(
        tracked &self,
        tracked claim: Claim,
        head: CellId,
        tracked active: UnifiedActiveFront<T, S>,
        tracked reader: Option<PhysicalReader>,
        tracked view: &mut ViewSeen,
        tracked c1: OpenInvariantCredit,
        tracked c2: OpenInvariantCredit,
        tracked c3: OpenInvariantCredit,
    ) -> (tracked right: ConsumerRight)
        requires
            self.has_mc_consumer_protocol(),
            claim.id() == self.claim_flag() && claim@.1 && claim@.4.is_none(),
            head == self.head_counter().loc(),
            old(view)@.contains(claim@.2),
            unified_consumer_active(self, active, reader, old(view)@, false),
            reader matches Some(r) && {
                &&& claim@.3 == Some(r.id())
                &&& (claim@.5 matches Some(prev) ==> prev <= unified_front_ticket(self, active, reader))
                &&& (self.consumer_mode() is Spsc ==> r.id() == self.spsc_reader_id() && r@.published == spsc_front_ticket(r))
                &&& (self.consumer_mode() is LiveMp ==> {
                    &&& r.id() == self.mp_reader_id()
                    &&& r@.loaned()
                    &&& old(view)@.contains(r@.seen)
                    &&& active.mp.unwrap().cursor.head_tok@.head_pos
                        == 2 * active.mp.unwrap().cursor.head_tok@.gen_consumed
                })
                &&& (self.consumer_mode() is BoundedMp ==> r.id() == self.bmp_reader_id() && r@.at_published_head())
            },
        ensures
            final(view)@.contains(old(view)@),
            belongs_to(right, self.claim_flag()),
            right.0 == claim,
            right.1 == *final(view),
            right.2 matches Some(lease) && {
                &&& lease.head() == self.head_counter().loc()
                &&& lease.physical()@.published == unified_front_ticket(self, active, reader)
            },
            forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> {
                &&& right.2 matches Some(lease)
                &&& lease.physical().id() == id
                &&& lease.head() == self.head_counter().loc()
            },
        opens_invariants any
    {
        self.expose_consumer_mode();
        let ghost before = view@;
        let tracked mut phys = reader.tracked_unwrap();
        let tracked UnifiedActiveFront { spsc, mp, bmp_held: _ } = active;
        match self.consumer_mode() {
            ConsumerMode::Spsc => {
                let tracked sa = spsc.tracked_unwrap();
                self.park_spsc_consumer(sa, &mut phys, view, c1, c2, c3);
                ThreadView::contains_trans(view@, before, claim@.2);
                assert forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) implies id == phys.id() by {
                    self.mc_reader_enrollment_unique(id, self.spsc_reader_id());
                };
                close_mc_reader(claim, *view, phys, head, self.claim_flag())
            }
            ConsumerMode::LiveMp => {
                let tracked ma = mp.tracked_unwrap();
                self.park_mp_active(ma, &mut phys, view, c1, c2);
                ThreadView::contains_trans(view@, before, claim@.2);
                assert forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) implies id == phys.id() by {
                    self.mc_reader_enrollment_unique(id, self.mp_reader_id());
                };
                close_mc_reader(claim, *view, phys, head, self.claim_flag())
            }
            ConsumerMode::BoundedMp => {
                ThreadView::contains_refl(before);
                assert forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) implies id == phys.id() by {
                    self.mc_reader_enrollment_unique(id, self.bmp_reader_id());
                };
                close_mc_reader(claim, *view, phys, head, self.claim_flag())
            }
        }
    }
}

trait UnifiedSlotStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof witnesses vanish from native code"
    )]
    unsafe fn sc_slot_select_step(
        core: &Core<T, S>,
        head: i64,
        idx: usize,
        Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(empty_out): Tracked<&mut Map<int, SpscEmptyObs>>,
        Ghost(for_peek): Ghost<bool>,
        Ghost(crossed): Ghost<bool>,
    ) -> (step: Option<Option<*mut Chunk<T, S>>>)
        requires
            (idx as int) == core.slot_index(head),
            0 <= core.slot_index(head) < core.ring_layout().slots(),
            unified_consumer_active(core, *old(active), *old(reader), old(view)@, false),
            0 <= unified_front_ticket(core, *old(active), *old(reader)),
            core.slot_index(head)
                == unified_front_ticket(core, *old(active), *old(reader))
                    % (core.ring_layout().slots() as int),
            represents(head, 2 * unified_front_ticket(core, *old(active), *old(reader))),
            !old(empty_out).contains_key(0),
            core.consumer_mode() is BoundedMp ==> {
                &&& old(active).bmp_held.is_none()
                &&& 0 <= old(reader).unwrap()@.published
                &&& core.initial_allocation_view() matches Some(a) && old(view)@.contains(a)
            },
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_held_some(core, *old(active))
                &&& (core.consumer_mode() is Spsc ==> (
                    old(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == unified_front_ticket(core, *old(active), *old(reader))
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    old(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                        == unified_front_ticket(core, *old(active), *old(reader))
                ))
            },
        ensures
            core.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                core.mp_live_shared().constant(), old(view)@,
            ) ==> !(step matches Some(None)),
            core.consumer_mode() is LiveMp && (step matches Some(None)) ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(core.mp_live_shared().constant())
                &&& read.position() == old(active).mp.unwrap().cursor.head_tok@.gen_consumed
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            final(view)@.contains(old(view)@),
            unified_front_ticket(core, *final(active), *final(reader))
                == unified_front_ticket(core, *old(active), *old(reader)),
            core.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= final(reader).unwrap()@.published,
            core.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& old(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= final(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * unified_front_ticket(core, *old(active), *old(reader))
            },
            core.consumer_mode() is BoundedMp ==> {
                &&& final(reader).unwrap()@.published == old(reader).unwrap()@.published
                &&& final(reader).unwrap()@.ticket == old(reader).unwrap()@.ticket
                &&& step.is_some()
                &&& (step matches Some(None) ==> *final(reader) == *old(reader))
            },
            crossed ==> step.is_some(),
            unified_front_ready(core, *old(active), *old(reader)) ==> step matches Some(Some(_)),
            match step {
                Some(Some(chunk_ptr)) => {
                    &&& !final(empty_out).contains_key(0)
                    &&& unified_consumer_active(
                        core, *final(active), *final(reader), final(view)@,
                        for_peek && S::spsc_needs_word_loan(),
                    )
                    &&& unified_held_some(core, *final(active))
                    &&& chunk_ptr == unified_active_chunk_ptr(core, *final(active))
                    &&& 0 <= core.slot_index(head) < unified_active_slots(core, *final(active)).len()
                    &&& (core.consumer_mode() is Spsc ==> {
                        let hf = final(active).spsc.unwrap().held.unwrap();
                        &&& hf.front.ticket == unified_front_ticket(core, *old(active), *old(reader))
                        &&& hf.front.index as int == core.slot_index(head)
                        &&& match old(active).spsc.unwrap().held {
                            Some(prev) => {
                                &&& hf.front.claim == prev.front.claim
                                &&& S::spsc_readable_item(hf.front.readable)
                                    == S::spsc_readable_item(prev.front.readable)
                            }
                            None => true,
                        }
                    })
                    &&& (core.consumer_mode() is LiveMp ==> {
                        let h = final(active).mp.unwrap().held.unwrap();
                        &&& h.meta.pos == unified_front_ticket(core, *old(active), *old(reader))
                        &&& h.meta.index as int == core.slot_index(head)
                        &&& match old(active).mp.unwrap().held {
                            Some(prev) => {
                                &&& h.meta.item == prev.meta.item
                                &&& h.meta.receipt == prev.meta.receipt
                            }
                            None => true,
                        }
                    })
                    &&& (core.consumer_mode() is BoundedMp ==> {
                        let bh = final(active).bmp_held.unwrap();
                        &&& bh.meta.position == unified_front_ticket(core, *old(active), *old(reader))
                        &&& bh.meta.index as int == core.slot_index(head)
                    })
                }
                Some(None) => {
                    &&& !unified_front_ready(core, *old(active), *old(reader))
                    &&& unified_consumer_active(core, *final(active), *final(reader), final(view)@, false)
                    &&& !unified_held_some(core, *final(active))
                    &&& !unified_front_ready(core, *final(active), *final(reader))
                    &&& (core.consumer_mode() is Spsc ==> {
                        &&& final(reader).unwrap()@.ticket == old(reader).unwrap()@.ticket
                        &&& !final(reader).unwrap()@.claimed()
                        &&& !final(reader).unwrap()@.republished
                        &&& final(empty_out).contains_key(0)
                        &&& final(empty_out)[0].registry() == core.spsc_registry_id()
                        &&& final(empty_out)[0].ticket()
                            == unified_front_ticket(core, *old(active), *old(reader))
                        &&& final(empty_out)[0].observed_from() == old(view)@
                    })
                    &&& (!(core.consumer_mode() is Spsc) ==> !final(empty_out).contains_key(0))
                }
                None => {
                    &&& !final(empty_out).contains_key(0)
                    &&& !core.configuration().bounded_mode()
                    &&& !(core.consumer_mode() is BoundedMp)
                    &&& !unified_front_ready(core, *old(active), *old(reader))
                    &&& !unified_held_some(core, *final(active))
                    &&& !unified_front_ready(core, *final(active), *final(reader))
                    &&& unified_consumer_active(core, *final(active), *final(reader), final(view)@, false)
                    &&& (core.consumer_mode() is Spsc ==> (
                        final(active).spsc.unwrap().cursor matches Some(c)
                        && c.rmeta@.life_key.first
                            == unified_front_ticket(core, *old(active), *old(reader))
                    ))
                    &&& (core.consumer_mode() is LiveMp ==> (
                        final(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                            == unified_front_ticket(core, *old(active), *old(reader))
                        && final(active).mp.unwrap().cursor.head_tok@.head_pos
                            == 2 * unified_front_ticket(core, *old(active), *old(reader))
                    ))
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
    /// Cold growing-queue `LINK` handoff and successor observation for single-consumer `peek`:
    /// loads the committed head word, advances and retires the predecessor chunk immediately, and
    /// observes the front slot on the successor chunk.
    ///
    /// # Safety
    ///
    /// The sole growing consumer just observed `LINK` at `idx` on `chunk_ptr`.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof witnesses vanish from native code"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(found =>
        with Ghost(orig_ticket): Ghost<int>,
            Ghost(iter_view): Ghost<ThreadView>,
            Ghost(slot_idx): Ghost<usize>,
            Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(spsc_cursor): Tracked<Option<ConsumerCursor<T, S>>>,
            Tracked(spsc_obs): Tracked<Option<crate::queues::chunk::spsc_consumer::proof::SpscLinkObserved<S>>>,
            Tracked(mp_cursor): Tracked<Option<MpConsumerCursor<T, S>>>,
            Tracked(mp_share): Tracked<Option<ConsumerShare<T, S>>>,
            Tracked(mp_ret): Tracked<Option<MpCrossLinkRetirement<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> empty: Tracked<Option<EmptyObservation>>
        requires
            self.has_consumer_protocol(),
            old(active).spsc.is_none(),
            old(active).mp.is_none(),
            old(active).bmp_held.is_none(),
            !self.configuration().bounded_mode(),
            !(self.consumer_mode() is BoundedMp),
            0 <= orig_ticket,
            (slot_idx as int) == orig_ticket % (self.ring_layout().slots() as int),
            0 <= (slot_idx as int) < (self.ring_layout().slots() as int),
            old(view)@.contains(iter_view),
            self.consumer_mode() is Spsc ==> {
                &&& *old(reader) matches Some(r)
                &&& spsc_cursor matches Some(c)
                &&& spsc_obs matches Some(obs)
                &&& r.id() == self.spsc_reader_id()
                &&& !r@.parked && !r@.front_parked && !r@.taken && !r@.claimed() && !r@.republished
                &&& r@.published == orig_ticket && r@.ticket == orig_ticket
                &&& old(view)@.contains(r@.seen)
                &&& {
                    let proto = self.growing_protocol_opt().unwrap();
                    &&& c.head_chunk.id() == self.head_chunk_id()
                    &&& *c.head_chunk.value() == chunk_ptr
                    &&& c.share.frac() == (1 as real) / (2 as real)
                    &&& c.share.id() == obs.meta.old_share_id
                    &&& c.share.resource().binds(chunk_ptr)
                    &&& c.share.resource().chunk_value().terminal_empty()
                    &&& c.share.resource().chunk_value().recycle_view().is_none()
                    &&& c.share.resource().chunk_value().slot_values().len() == self.ring_layout().slots()
                    &&& c.marker@.namespace() == proto.consumer_park.constant().entry_ns
                    &&& c.marker@.constant().head == self.head_counter().loc()
                    &&& c.marker@.constant().claim == obs.meta.old_marker_claim
                    &&& c.marker@.constant().activation.0 == c.share.resource().chunk_value().entry_location()
                    &&& c.entry_seen.of(c.marker@)
                    &&& c.give.id() == proto.ring@.constant().tail_owner
                    &&& !c.give@.pending
                    &&& c.rmeta.id() == proto.reader_meta_id
                    &&& old(view)@.contains(c.seen)
                    &&& c.seen.contains(c.share.resource().initialized_at())
                    &&& c.seen.contains(c.give@.view)
                    &&& c.seen.contains(c.entry_seen@)
                    &&& obs.valid_for::<T>(
                        &proto.shared,
                        c.share.resource().chunk_value().slot_values(),
                        r@.ticket,
                        obs.old_gen,
                        obs.meta.old_share_id,
                        obs.meta.old_marker_claim,
                        r,
                        c.rmeta,
                        old(view)@,
                    )
                }
            },
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let ring = self.mp_protocol_opt().unwrap().ring.unwrap()@;
                &&& mp_cursor matches Some(cur)
                &&& mp_share matches Some(old_sh)
                &&& mp_ret matches Some(ret)
                &&& cur.head_tok.id() == key.consumer_id
                &&& cur.head_tok@.gen_consumed == orig_ticket
                &&& cur.head_tok@.head_pos == 2 * orig_ticket
                &&& !cur.head_tok@.word_loaned
                &&& cur.head_tok@.word_loan_hist.is_none()
                &&& cur.head_chunk matches Some(hc) && hc.id() == self.head_chunk_id() && *hc.value() == chunk_ptr
                &&& cur.give matches Some(gv) && gv.id() == ring.constant().tail_owner
                    && !gv@.pending && old(view)@.contains(gv@.view)
                &&& observations::gen_issued(cur.gen_receipt, key.gen_log)
                &&& cur.gen_receipt.1@.0 == cur.head_tok@.gen_stamp
                &&& cur.gen_receipt.1@.1.key.first == cur.head_tok@.gen_consumed
                &&& cur.gen_receipt.1@.1.owner.0 == Some(cur.gen_receipt.1@.1.owner.1@)
                &&& cur.gen_receipt.1@.1.owner.1@.binds(cur.gen_receipt.1@.1.pointer)
                &&& cur.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots
                &&& cur.gen_receipt.1@.1.key.slots() == key.slots
                &&& cur.share matches Some(sh)
                    && sh.valid(cur.gen_receipt.1@.1.share_id, remaining(key.slots))
                    && sh.resource() == cur.gen_receipt.1@.1.owner
                &&& cur.entry matches Some(er)
                    && mp_entry_right_valid(er, cur.gen_receipt.1@.1, key.words.head(), old(view)@)
                &&& cur.reader.id() == cur.gen_receipt.1@.1.key.reader
                &&& cur.reader@.consumed == cur.head_tok@.gen_consumed
                &&& cur.reader@.hold == Hold::Free
                &&& old(view)@.contains(key.base)
                &&& old(view)@.contains(cur.head_tok@.head_view)
                &&& old(view)@.contains(cur.head_tok@.gen_cover_view)
                &&& old(view)@.contains(cur.reader@.floor)
                &&& old(view)@.contains(cur.gen_receipt.1@.1.owner.1@.initialized_at())
                &&& forall |i: usize| i < key.slots
                    && #[trigger] cur.head_tok@.gen_vacated.contains_key(i)
                    ==> old(view)@.contains(cur.head_tok@.gen_vacated[i].seen)
                &&& old_sh.valid(ret.old_meta.share_id, remaining(key.slots))
                &&& old_sh.resource() == ret.old_meta.owner
                &&& ret.old_meta.pointer == chunk_ptr
                &&& old(view)@.contains(ret.old_meta.owner.1@.initialized_at())
                &&& ret.valid_for(key, ret.old_meta, cur.gen_receipt.1@.1, old(view)@)
                &&& ret.link_slot as int == slot_idx as int
            },
        ensures
            self.consumer_mode() is LiveMp && mp_cursor.unwrap().visible_front(
                self.mp_live_shared().constant(), old(view)@,
            ) ==> found.is_some(),
            self.consumer_mode() is LiveMp && found.is_none() ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(self.mp_live_shared().constant())
                &&& read.position() == orig_ticket
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            final(view)@.contains(old(view)@),
            unified_consumer_active(
                self, *final(active), *final(reader), final(view)@,
                found.is_some() && S::spsc_needs_word_loan(),
            ),
            unified_front_ticket(self, *final(active), *final(reader)) == orig_ticket,
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= final(reader).unwrap()@.published,
            self.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& final(active).mp.unwrap().cursor.head_tok@.head_pos == 2 * orig_ticket
            },
            found.is_some() == unified_held_some(self, *final(active)),
            (self.consumer_mode() is Spsc) ==> (found.is_none() == empty@.is_some()),
            !(self.consumer_mode() is Spsc) ==> empty@.is_none(),
            found matches Some(out_ptr) ==> {
                &&& out_ptr == unified_active_chunk_ptr(self, *final(active))
                &&& (slot_idx as int) < unified_active_slots(self, *final(active)).len()
                &&& (self.consumer_mode() is Spsc ==> {
                    let hf = final(active).spsc.unwrap().held.unwrap();
                    &&& hf.front.ticket == orig_ticket
                    &&& hf.front.index == slot_idx
                })
                &&& (self.consumer_mode() is LiveMp ==> {
                    let h = final(active).mp.unwrap().held.unwrap();
                    &&& h.meta.pos == orig_ticket
                    &&& h.meta.index == slot_idx
                })
            },
            found.is_none() ==> {
                &&& !unified_held_some(self, *final(active))
                &&& !unified_front_ready(self, *final(active), *final(reader))
                &&& (self.consumer_mode() is Spsc ==> {
                    &&& final(reader).unwrap()@.ticket == orig_ticket
                    &&& !final(reader).unwrap()@.claimed()
                    &&& !final(reader).unwrap()@.republished
                    &&& empty@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == orig_ticket
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                })
            },
        opens_invariants any
    )]
    unsafe fn sc_advance_and_select_after_link(
        &self,
        chunk_ptr: *mut Chunk<T, S>,
    ) -> Option<*mut Chunk<T, S>> {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let ghost is_mp = mode is LiveMp;
            let ghost link_view = view@;
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, _, _) =
                self.borrow_unified_invs();
            let tracked reader_ref: Option<&PhysicalReader> = match &*reader {
                Some(r) => Some(r),
                None => None,
            };
            let tracked mp_tok_ref = if is_mp {
                Some(&mp_cursor.tracked_borrow().head_tok)
            } else {
                None
            };
            let tracked _head_cursor;
            let ghost _head_sample;
            let tracked _head_bound;
            let tracked mut head_view = *view;
        }
        let head = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(None), Tracked(reader_ref), Tracked(mp_tok_ref),
                Tracked(&mut head_view), Ghost(1u64)
                => (Tracked(_head_cursor), Ghost(_head_sample), Tracked(_head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        self.ring_config().slots_are_power_of_two();
        let idx = self.index(head);
        proof_decl! {
            self.index_in_ring(head, orig_ticket);
            assert(idx == slot_idx);
            let tracked mut spsc_proto_opt = None;
            let tracked mut mp_ring_opt = None;
            if !is_mp {
                let tracked proto = self.borrow_growing_protocol();
                spsc_proto_opt = Some(proto);
            } else {
                let tracked proto = self.borrow_mp_protocol();
                self.expose_growing_recycler();
                mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
            }
            let tracked out_spsc_cursor;
            let tracked out_mp_cursor;
            let tracked _out_head_read;
        }
        // SAFETY: The growing consumer acquired LINK at `head` on its owned current chunk.
        unsafe {
            proof_with! {
                Ghost(is_mp),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(inactive_marker),
                Tracked(spsc_proto_opt),
                Tracked(&mut *reader),
                Tracked(spsc_cursor),
                Tracked(spsc_obs),
                Tracked(mp_ring_opt),
                Tracked(mp_cursor),
                Tracked(mp_share),
                Tracked(mp_ret),
                Tracked(&mut *view)
                => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
            }
            self.sc_advance_chunk_unified(chunk_ptr, head);
        }
        proof_decl! {
            let ghost after_advance = view@;
            ThreadView::contains_trans(after_advance, link_view, iter_view);
            if !is_mp {
                active.spsc = Some(SpscActiveFront {
                    cursor: Some(out_spsc_cursor.tracked_unwrap()),
                    held: None,
                });
            } else {
                let tracked fcur = out_mp_cursor.tracked_unwrap();
                if fcur.expected.is_some() && link_view.contains(fcur.expected.unwrap().1@.4) {
                    ThreadView::contains_trans(after_advance, link_view, fcur.expected.unwrap().1@.4);
                }
                active.mp = Some(MpActiveFront { cursor: fcur, held: None });
            }
            let tracked mut out_empty: Option<EmptyObservation> = None;
            let tracked mut empty_map = Map::<int, EmptyObservation>::tracked_empty();
        }
        // SAFETY: The sole consumer owns its active cursor on the successor chunk at `head`.
        let step = verus_exec_expr! { unsafe {
            Self::sc_slot_select_step(
                self,
                head,
                idx,
                Tracked(&mut *active),
                Tracked(&mut *reader),
                Tracked(&mut *view),
                Tracked(&mut empty_map),
                Ghost(true),
                Ghost(true),
            )
        } };
        let result = match step {
            Some(Some(next_ptr)) => Some(next_ptr),
            _ => {
                proof! {
                    assert(step matches Some(None));
                    if !is_mp {
                        let tracked e = empty_map.tracked_remove(0);
                        ThreadView::contains_trans(e.observed_from(), after_advance, link_view);
                        out_empty = Some(e);
                    } else {
                        let read = active.mp.unwrap().cursor.vacancy.unwrap();
                        ThreadView::contains_trans(read.observed_from(), after_advance, link_view);
                    }
                }
                None
            }
        };
        proof_with! { |= Tracked(out_empty) }
        result
    }

    /// Selects the current front slot's chunk pointer and index for single-consumer `peek`,
    /// handling growing `LINK` transitions in a single out-of-line cold call so the `FULL` fast
    /// path stays branch-straight.
    ///
    /// # Safety
    ///
    /// Hold the sole consumer cursor under the handoff and borrowing rules of
    /// [`sc_poll`](Self::sc_poll). Keep the selected front live until the borrow ends.
    #[inline]
    #[allow(
        clippy::manual_map,
        reason = "Verus exec code matches Option without Option::map closures"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(found =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> empty: Tracked<Option<EmptyObservation>>
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            !(self.consumer_mode() is BoundedMp),
            0 <= unified_front_ticket(self, *old(active), *old(reader)),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
        ensures
            self.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                self.mp_live_shared().constant(), old(view)@,
            ) ==> found.is_some(),
            self.consumer_mode() is LiveMp && found.is_none() ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(self.mp_live_shared().constant())
                &&& read.position() == old(active).mp.unwrap().cursor.head_tok@.gen_consumed
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            final(view)@.contains(old(view)@),
            unified_consumer_active(
                self, *final(active), *final(reader), final(view)@,
                found.is_some() && S::spsc_needs_word_loan(),
            ),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= final(reader).unwrap()@.published,
            self.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& final(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * unified_front_ticket(self, *old(active), *old(reader))
            },
            unified_front_ready(self, *old(active), *old(reader)) ==> found.is_some(),
            found.is_some() == unified_held_some(self, *final(active)),
            (self.consumer_mode() is Spsc) ==> (found.is_none() == empty@.is_some()),
            !(self.consumer_mode() is Spsc) ==> empty@.is_none(),
            found matches Some((chunk_ptr, idx)) ==> {
                &&& chunk_ptr == unified_active_chunk_ptr(self, *final(active))
                &&& (idx as int) < unified_active_slots(self, *final(active)).len()
                &&& (self.consumer_mode() is Spsc ==> {
                    let hf = final(active).spsc.unwrap().held.unwrap();
                    &&& hf.front.ticket == unified_front_ticket(self, *old(active), *old(reader))
                    &&& hf.front.index == idx
                    &&& match old(active).spsc.unwrap().held {
                        Some(prev) => {
                            &&& hf.front.claim == prev.front.claim
                            &&& S::spsc_readable_item(hf.front.readable)
                                == S::spsc_readable_item(prev.front.readable)
                        }
                        None => true,
                    }
                })
                &&& (self.consumer_mode() is LiveMp ==> {
                    let h = final(active).mp.unwrap().held.unwrap();
                    &&& h.meta.pos == unified_front_ticket(self, *old(active), *old(reader))
                    &&& h.meta.index == idx
                    &&& match old(active).mp.unwrap().held {
                        Some(prev) => {
                            &&& h.meta.item == prev.meta.item
                            &&& h.meta.receipt == prev.meta.receipt
                        }
                        None => true,
                    }
                })
            },
            found.is_none() ==> {
                &&& !unified_front_ready(self, *old(active), *old(reader))
                &&& !unified_held_some(self, *final(active))
                &&& !unified_front_ready(self, *final(active), *final(reader))
                &&& (self.consumer_mode() is Spsc ==> {
                    &&& final(reader).unwrap()@.ticket == old(reader).unwrap()@.ticket
                    &&& !final(reader).unwrap()@.claimed()
                    &&& !final(reader).unwrap()@.republished
                    &&& empty@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == unified_front_ticket(self, *old(active), *old(reader))
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                })
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_slot_select_peek(
        &self,
    ) -> Option<(*mut Chunk<T, S>, usize)> {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, spsc_shared_opt, spsc_reg_opt) =
                self.borrow_unified_invs();
            let ghost start_view = view@;
            let ghost orig_ticket = unified_front_ticket(self, *active, *reader);
            let tracked head_reader_ref: Option<&PhysicalReader> = match &*reader {
                Some(r) => Some(r),
                None => None,
            };
            let tracked head_mp_tok_ref = if mode is LiveMp {
                Some(&active.mp.tracked_borrow().cursor.head_tok)
            } else {
                None
            };
            let tracked _head_cursor;
            let ghost _head_sample;
            let tracked _head_bound;
        }
        let head = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(None), Tracked(head_reader_ref), Tracked(head_mp_tok_ref),
                Tracked(&mut *view), Ghost(1u64)
                => (Tracked(_head_cursor), Ghost(_head_sample), Tracked(_head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        self.ring_config().slots_are_power_of_two();
        let idx = self.index(head);
        proof_decl! {
            self.index_in_ring(head, orig_ticket);
            crate::queues::core::assembly::unified_consumer_active_later(
                self, *active, *reader, start_view, view@, false,
            );
            let ghost slot_idx = idx as int;
            let ghost iter_view = view@;
            if mode is LiveMp {
                let cur = active.mp.unwrap().cursor;
                if cur.expected.is_some() && start_view.contains(cur.expected.unwrap().1@.4) {
                    ThreadView::contains_trans(iter_view, start_view, cur.expected.unwrap().1@.4);
                }
            }
            let ghost iter_slots = unified_active_slots(self, *active);

            let tracked mut spsc_cursor_rest: Option<(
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
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<crate::queues::chunk::unified_consumer::UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            if mode is Spsc {
                let tracked mut sa = active.spsc.tracked_take();
                spsc_held_in = if sa.held.is_some() { Some(sa.held.tracked_take()) } else { None };
                if self.configuration().bounded_mode() {
                    let ghost meta = self.bounded_meta_opt().unwrap();
                    let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        self.head_chunk_id(), self.tail_chunk_loc(),
                        meta.binding.pointer(), meta.binding.slot_values(),
                    );
                    ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                    bounded_pair = Some(pair);
                } else {
                    let tracked ConsumerCursor {
                        head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                    } = sa.cursor.tracked_take();
                    ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                    inst_opt = Some(instance.clone());
                    rmeta_opt = Some(rmeta);
                    spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                }
            } else {
                let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                let tracked sh = cursor.share.tracked_take();
                let ghost meta = cursor.gen_receipt.1@.1;
                meta.key.index_is_mod(orig_ticket);
                assert(meta.key.index(orig_ticket) as int == slot_idx);
                if self.configuration().bounded_mode() {
                    let ghost key = self.mp_live_shared().constant();
                    let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        self.head_chunk_id(), self.tail_chunk_loc(),
                        key.first_pointer, key.first_slots,
                    );
                    bounded_pair = Some(pair);
                }
                mp_share_holder = Some(sh);
                mp_cursor_opt = Some(cursor);
                mp_held_in = held;
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if self.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&self.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if self.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `idx` comes from the current chunk's power-of-two ring.
        let slot = unsafe { chunk.slot_by_index(idx) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && self.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(None),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(true),
            )
        } };
        proof_decl! {
            let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
            if mode is Spsc && !self.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    spsc_cursor_rest.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                rebuilt_spsc_cursor = Some(ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                });
            }
            let tracked mut out_empty: Option<EmptyObservation> = None;
        }
        let result = if state == FULL {
            proof! {
                let tracked obs = _obs.get();
                if mode is Spsc {
                    let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                    let tracked cursor_out = if !self.configuration().bounded_mode() {
                        let tracked c = rebuilt_spsc_cursor.tracked_unwrap();
                        let tracked proto = self.borrow_growing_protocol();
                        c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                        Some(c)
                    } else {
                        ThreadView::contains_trans(view@, iter_view, self.initial_allocation_view().unwrap());
                        assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                        None
                    };
                    active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: Some(hf) });
                } else {
                    let tracked h = obs.mp_held.tracked_unwrap();
                    let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                    cur.share = mp_share_holder;
                    active.mp = Some(MpActiveFront { cursor: cur, held: Some(h) });
                }
            }
            Some((chunk_ptr, idx))
        } else if state == LINK {
            proof_decl! {
                let tracked obs = _obs.get();
                assert(!self.configuration().bounded_mode());
                let tracked mut spsc_obs_opt = None;
                let tracked mut mp_ret_opt = None;
                if mode is Spsc {
                    let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                    let tracked c = rebuilt_spsc_cursor.tracked_borrow();
                    ThreadView::contains_trans(view@, iter_view, c.seen);
                    spsc_obs_opt = Some(link_obs);
                } else {
                    let tracked ret = obs.mp_link.tracked_unwrap();
                    let tracked proto = self.borrow_mp_protocol();
                    let ghost key = proto.shared@.constant();
                    let tracked cur_ref = mp_cursor_opt.tracked_borrow();
                    if cur_ref.expected.is_some() && iter_view.contains(cur_ref.expected.unwrap().1@.4) {
                        ThreadView::contains_trans(view@, iter_view, cur_ref.expected.unwrap().1@.4);
                    }
                    ThreadView::contains_trans(view@, iter_view, key.base);
                    ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                    ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                    ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                    ret.old_meta.key.index_is_mod(orig_ticket);
                    assert(ret.link_slot as int == slot_idx);
                    mp_ret_opt = Some(ret);
                }
                let tracked link_empty;
            }
            // SAFETY: The growing consumer acquired LINK at `idx` on its owned current chunk.
            let next = unsafe {
                proof_with! {
                    Ghost(orig_ticket),
                    Ghost(iter_view),
                    Ghost(idx),
                    Tracked(&mut *active),
                    Tracked(&mut *reader),
                    Tracked(rebuilt_spsc_cursor),
                    Tracked(spsc_obs_opt),
                    Tracked(mp_cursor_opt),
                    Tracked(mp_share_holder),
                    Tracked(mp_ret_opt),
                    Tracked(&mut *view)
                    => Tracked(link_empty)
                }
                self.sc_advance_and_select_after_link(chunk_ptr)
            };
            proof! {
                ThreadView::contains_trans(view@, iter_view, start_view);
                if link_empty.is_some() {
                    let tracked mut le = link_empty.tracked_unwrap();
                    ThreadView::contains_trans(le.observed_from(), iter_view, start_view);
                    out_empty = Some(le);
                } else if mode is LiveMp && next.is_none() {
                    let read = active.mp.unwrap().cursor.vacancy.unwrap();
                    ThreadView::contains_trans(read.observed_from(), iter_view, start_view);
                }
            }
            if let Some(next_ptr) = next {
                Some((next_ptr, idx))
            } else {
                None
            }
        } else {
            proof! {
                ThreadView::contains_trans(view@, iter_view, start_view);
                let tracked obs = _obs.get();
                if mode is Spsc {
                    let tracked empty_obs = obs.spsc.tracked_unwrap().empty.tracked_unwrap();
                    let tracked cursor_out = if !self.configuration().bounded_mode() {
                        let tracked c = rebuilt_spsc_cursor.tracked_unwrap();
                        let tracked proto = self.borrow_growing_protocol();
                        c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                        Some(c)
                    } else {
                        ThreadView::contains_trans(view@, iter_view, self.initial_allocation_view().unwrap());
                        None
                    };
                    active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                    ThreadView::contains_trans(empty_obs.observed_from(), iter_view, start_view);
                    out_empty = Some(empty_obs);
                } else {
                    let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                    cur.share = mp_share_holder;
                    active.mp = Some(MpActiveFront { cursor: cur, held: None });
                }
            }
            None
        };
        proof! { ThreadView::contains_trans(view@, iter_view, start_view); }
        proof_with! { |= Tracked(out_empty) }
        result
    }

    /// Selects the current front slot's chunk pointer across SPSC, live MP, and stationary
    /// bounded-MP queues (bounded and growing), following at most one `LINK` transition.
    ///
    /// # Safety
    ///
    /// The caller owns the sole active consumer cursor and identifies the current absolute head.
    #[inline(always)]
    #[allow(
        clippy::single_match,
        clippy::manual_map,
        reason = "proof branch erases from native Rust and Verus avoids Option::map closure"
    )]
    #[verus_spec(found =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(for_peek): Ghost<bool>
            -> empty: Tracked<Option<EmptyObservation>>
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            0 <= unified_front_ticket(self, *old(active), *old(reader)),
            represents(head, 2 * unified_front_ticket(self, *old(active), *old(reader))),
            self.consumer_mode() is BoundedMp ==> {
                &&& old(active).bmp_held.is_none()
                &&& 0 <= old(reader).unwrap()@.published
                &&& self.initial_allocation_view() matches Some(a) && old(view)@.contains(a)
            },
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(
                self, *final(active), *final(reader), final(view)@,
                found.is_some() && for_peek && S::spsc_needs_word_loan(),
            ),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= final(reader).unwrap()@.published,
            self.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& old(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= final(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * unified_front_ticket(self, *old(active), *old(reader))
            },
            self.consumer_mode() is BoundedMp ==> {
                &&& final(reader).unwrap()@.published == old(reader).unwrap()@.published
                &&& final(reader).unwrap()@.ticket == old(reader).unwrap()@.ticket
                &&& (found.is_none() ==> *final(reader) == *old(reader))
            },
            unified_front_ready(self, *old(active), *old(reader)) ==> found.is_some(),
            found.is_some() == unified_held_some(self, *final(active)),
            (self.consumer_mode() is Spsc) ==> (found.is_none() == empty@.is_some()),
            !(self.consumer_mode() is Spsc) ==> empty@.is_none(),
            found matches Some((chunk_ptr, idx)) ==> {
                &&& chunk_ptr == unified_active_chunk_ptr(self, *final(active))
                &&& idx as int == self.slot_index(head)
                &&& (idx as int) < unified_active_slots(self, *final(active)).len()
                &&& (self.consumer_mode() is Spsc ==> {
                    let hf = final(active).spsc.unwrap().held.unwrap();
                    &&& hf.front.ticket == unified_front_ticket(self, *old(active), *old(reader))
                    &&& hf.front.index == idx
                    &&& match old(active).spsc.unwrap().held {
                        Some(prev) => {
                            &&& hf.front.claim == prev.front.claim
                            &&& S::spsc_readable_item(hf.front.readable)
                                == S::spsc_readable_item(prev.front.readable)
                        }
                        None => true,
                    }
                })
                &&& (self.consumer_mode() is LiveMp ==> {
                    let h = final(active).mp.unwrap().held.unwrap();
                    &&& h.meta.pos == unified_front_ticket(self, *old(active), *old(reader))
                    &&& h.meta.index == idx
                    &&& match old(active).mp.unwrap().held {
                        Some(prev) => {
                            &&& h.meta.item == prev.meta.item
                            &&& h.meta.receipt == prev.meta.receipt
                        }
                        None => true,
                    }
                })
                &&& (self.consumer_mode() is BoundedMp ==> {
                    let bh = final(active).bmp_held.unwrap();
                    &&& bh.meta.position == unified_front_ticket(self, *old(active), *old(reader))
                    &&& bh.meta.index == idx
                })
            },
            found.is_none() ==> {
                &&& !unified_held_some(self, *final(active))
                &&& !unified_front_ready(self, *final(active), *final(reader))
                &&& (self.consumer_mode() is Spsc ==> {
                    &&& final(reader).unwrap()@.ticket == old(reader).unwrap()@.ticket
                    &&& !final(reader).unwrap()@.claimed()
                    &&& !final(reader).unwrap()@.republished
                    &&& empty@ matches Some(e)
                        && e.registry() == self.spsc_registry_id()
                        && e.ticket() == unified_front_ticket(self, *old(active), *old(reader))
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                })
            },
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn sc_slot_select(
        &self,
        head: i64,
    ) -> Option<(*mut Chunk<T, S>, usize)> {
        self.ring_config().slots_are_power_of_two();
        let idx = self.index(head);
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let ghost orig_ticket = unified_front_ticket(self, *active, *reader);
            let ghost orig_view = view@;
            self.index_in_ring(head, orig_ticket);
            let tracked mut out_empty: Option<EmptyObservation> = None;
            let tracked mut empty_map = Map::<int, EmptyObservation>::tracked_empty();
        }
        // SAFETY: The sole consumer owns its active cursor at `head`.
        let step = verus_exec_expr! { unsafe {
            Self::sc_slot_select_step(
                self,
                head,
                idx,
                Tracked(&mut *active),
                Tracked(&mut *reader),
                Tracked(&mut *view),
                Tracked(&mut empty_map),
                Ghost(for_peek),
                Ghost(false),
            )
        } };
        let _result = match step {
            Some(Some(chunk_ptr)) => Some((chunk_ptr, idx)),
            Some(None) => {
                proof! {
                    if mode is Spsc {
                        out_empty = Some(empty_map.tracked_remove(0));
                    }
                }
                None
            }
            None => {
                proof_decl! {
                    let ghost after_link = view@;
                }
                // SAFETY: `sc_slot_select_step` advanced to the successor chunk; observe it once.
                let next_step = verus_exec_expr! { unsafe {
                    Self::sc_slot_select_step(
                        self,
                        head,
                        idx,
                        Tracked(&mut *active),
                        Tracked(&mut *reader),
                        Tracked(&mut *view),
                        Tracked(&mut empty_map),
                        Ghost(for_peek),
                        Ghost(true),
                    )
                } };
                proof! {
                    ThreadView::contains_trans(view@, after_link, orig_view);
                }
                match next_step {
                    Some(Some(chunk_ptr)) => Some((chunk_ptr, idx)),
                    _ => {
                        proof! {
                            assert(next_step matches Some(None));
                            if mode is Spsc {
                                let tracked e = empty_map.tracked_remove(0);
                                ThreadView::contains_trans(e.observed_from(), after_link, orig_view);
                                out_empty = Some(e);
                            }
                        }
                        None
                    }
                }
            }
        };
        proof_with! { |= Tracked(out_empty) }
        _result
    }

    /// Borrows the slot at `idx` from an already-selected head chunk pointer across SPSC, live MP,
    /// and stationary bounded MP without mutably borrowing cursor metadata.
    ///
    /// # Safety
    ///
    /// `chunk_ptr` must be the live current head chunk matched by `spsc_share`, `mp_share`, or
    /// `bounded_chunk`, and `idx` must lie within this queue's ring layout.
    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked proof arguments share the borrow lifetime"
    )]
    #[verus_spec(slot =>
        with Tracked(spsc_share): Tracked<Option<&'a Frac<ChunkLease<T, S>>>>,
            Tracked(mp_share): Tracked<Option<&'a ConsumerShare<T, S>>>,
            Tracked(view): Tracked<&ViewSeen>
        requires
            self.has_consumer_protocol(),
            (idx as int) < self.ring_layout().slots(),
            if self.configuration().bounded_mode() {
                match self.consumer_mode() {
                    ConsumerMode::Spsc => {
                        let meta = self.bounded_meta_opt().unwrap();
                        &&& chunk_ptr == meta.binding.pointer()
                        &&& self.initial_allocation_view() matches Some(alloc_seen)
                            && view@.contains(alloc_seen)
                    }
                    ConsumerMode::LiveMp => {
                        let key = self.mp_live_shared().constant();
                        &&& chunk_ptr == key.first_pointer
                        &&& view@.contains(key.bounded_lease.unwrap().initialized_at())
                    }
                    ConsumerMode::BoundedMp => {
                        let bmp = self.bounded_mp_protocol_opt().unwrap()@;
                        &&& chunk_ptr == bmp.binding().pointer()
                        &&& self.initial_allocation_view() matches Some(alloc_seen)
                            && view@.contains(alloc_seen)
                    }
                }
            } else {
                match self.consumer_mode() {
                    ConsumerMode::Spsc => {
                        &&& spsc_share matches Some(sh)
                        &&& sh.resource().binds(chunk_ptr)
                        &&& sh.resource().chunk_value().slot_values().len() == self.ring_layout().slots()
                        &&& view@.contains(sh.resource().initialized_at())
                    }
                    ConsumerMode::LiveMp => {
                        &&& mp_share matches Some(sh)
                        &&& sh.resource().0 == Some(sh.resource().1@)
                        &&& sh.resource().1@.binds(chunk_ptr)
                        &&& sh.resource().1@.chunk_value().slot_values().len() == self.ring_layout().slots()
                        &&& view@.contains(sh.resource().1@.initialized_at())
                    }
                    ConsumerMode::BoundedMp => false,
                }
            },
        ensures
            if self.configuration().bounded_mode() {
                match self.consumer_mode() {
                    ConsumerMode::Spsc =>
                        *slot == self.bounded_meta_opt().unwrap().binding.slot_values()[idx as int],
                    ConsumerMode::LiveMp =>
                        *slot == self.mp_live_shared().constant().first_slots[idx as int],
                    ConsumerMode::BoundedMp =>
                        *slot == self.bounded_mp_protocol_opt().unwrap()@.slots()[idx as int],
                }
            } else {
                match self.consumer_mode() {
                    ConsumerMode::Spsc =>
                        *slot == spsc_share.unwrap().resource().chunk_value().slot_values()[idx as int],
                    ConsumerMode::LiveMp =>
                        *slot == mp_share.unwrap().resource().1@.chunk_value().slot_values()[idx as int],
                    ConsumerMode::BoundedMp => false,
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn borrow_unified_slot<'a>(
        &'a self,
        chunk_ptr: *mut Chunk<T, S>,
        idx: usize,
    ) -> &'a S {
        proof_decl! {
            self.expose_consumer_mode();
            let tracked lease: &'a ChunkLease<T, S> = if self.configuration().bounded_mode() {
                let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
                match self.consumer_mode() {
                    ConsumerMode::Spsc => {
                        let ghost meta = self.bounded_meta_opt().unwrap();
                        let tracked (lease, _) = initial.head_loan(
                            self.head_chunk_id(), self.tail_chunk_loc(),
                            meta.binding.pointer(), meta.binding.slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), lease.initialized_at());
                        lease
                    }
                    ConsumerMode::LiveMp => {
                        let ghost key = self.mp_live_shared().constant();
                        let tracked (lease, _) = initial.head_loan(
                            self.head_chunk_id(), self.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        lease
                    }
                    ConsumerMode::BoundedMp => {
                        let tracked bmp_ref = self.borrow_bounded_mp_protocol();
                        bmp_ref.expose_key();
                        let ghost bmp = self.bounded_mp_protocol_opt().unwrap()@;
                        let tracked (lease, _) = initial.head_loan(
                            self.head_chunk_id(), self.tail_chunk_loc(),
                            bmp.binding().pointer(), bmp.binding().slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), lease.initialized_at());
                        lease
                    }
                }
            } else {
                match self.consumer_mode() {
                    ConsumerMode::Spsc => spsc_share.tracked_unwrap().borrow(),
                    ConsumerMode::LiveMp => mp_share.tracked_unwrap().borrow().0.tracked_borrow(),
                    ConsumerMode::BoundedMp => {
                        assert(false);
                        proof_from_false()
                    }
                }
            };
        }
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease), Tracked(view)) } };
        // SAFETY: `idx` lies within the current head chunk's ring.
        unsafe { chunk.slot_by_index(idx) }
    }

    /// Borrows the slot at `idx` from an already-selected SPSC head chunk pointer without borrowing
    /// `ConsumerCursor::rmeta`.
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
    #[allow(
        dead_code,
        reason = "SPSC-only slot borrow superseded at runtime by borrow_unified_slot"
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
            let tracked none_mp: Option<&'a ConsumerShare<T, S>> = None;
        }
        // SAFETY: `chunk_ptr` and `idx` satisfy the SPSC branch of `borrow_unified_slot`.
        unsafe {
            proof_with! { Tracked(share), Tracked(none_mp), Tracked(view) }
            self.borrow_unified_slot(chunk_ptr, idx)
        }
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
impl<T, S: SlotStorage<T>> UnifiedSlotStep<T, S> for Core<T, S> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof witnesses vanish from native code"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_slot_select_step(
        core: &Core<T, S>,
        head: i64,
        idx: usize,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _empty_out: Tracked<&mut Map<int, SpscEmptyObs>>,
        _for_peek: Ghost<bool>,
        _crossed: Ghost<bool>,
    ) -> Option<Option<*mut Chunk<T, S>>> {
        proof_decl! {
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked empty_out = _empty_out.get();
            let ghost for_peek = _for_peek@;
            let ghost crossed = _crossed@;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, spsc_shared_opt, spsc_reg_opt) =
                core.borrow_unified_invs();
            let ghost orig_ticket = unified_front_ticket(core, *active, *reader);
            let ghost slot_idx = core.slot_index(head);
            let ghost iter_view = view@;
            let ghost iter_slots = unified_active_slots(core, *active);

            let tracked mut bmp_access_opt: Option<&crate::queues::verus::bounded_mp::BoundedMpAccess<T, S>> = None;
            let tracked mut spsc_cursor_rest: Option<(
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
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<crate::queues::chunk::unified_consumer::UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked mut sa = active.spsc.tracked_take();
                    spsc_held_in = if sa.held.is_some() { Some(sa.held.tracked_take()) } else { None };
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
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                        inst_opt = Some(instance.clone());
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    let ghost meta = cursor.gen_receipt.1@.1;
                    meta.key.index_is_mod(orig_ticket);
                    assert(meta.key.index(orig_ticket) as int == slot_idx);
                    if core.configuration().bounded_mode() {
                        let ghost key = core.mp_live_shared().constant();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        bounded_pair = Some(pair);
                    }
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    let tracked bmp = core.borrow_bounded_mp_protocol();
                    bmp.expose_key();
                    bmp_access_opt = Some(bmp);
                    bmp.key().life_key.index_is_mod(orig_ticket);
                    assert(bmp.key().life_key.index(orig_ticket) as int == slot_idx);
                    let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        core.head_chunk_id(), core.tail_chunk_loc(),
                        bmp.binding().pointer(), bmp.binding().slot_values(),
                    );
                    ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                    bounded_pair = Some(pair);
                }
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if core.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&core.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if core.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `idx` comes from the current chunk's power-of-two ring.
        let slot = unsafe { chunk.slot_by_index(idx) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && core.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(bmp_access_opt),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(for_peek),
            )
        } };
        proof_decl! {
            let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
            if mode is Spsc && !core.configuration().bounded_mode() {
                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                    spsc_cursor_rest.tracked_unwrap();
                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                rebuilt_spsc_cursor = Some(ConsumerCursor {
                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                });
            }
        }
        match state {
            FULL => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked c = rebuilt_spsc_cursor.tracked_unwrap();
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                                None
                            };
                            active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: Some(hf) });
                        }
                        ConsumerMode::LiveMp => {
                            let tracked h = obs.mp_held.tracked_unwrap();
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront { cursor: cur, held: Some(h) });
                        }
                        ConsumerMode::BoundedMp => {
                            let tracked bh = obs.bmp_held.tracked_unwrap();
                            active.bmp_held = Some(bh);
                        }
                    }
                }
                Some(Some(chunk_ptr))
            }
            LINK => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    assert(!(mode is BoundedMp));
                    assert(!core.configuration().bounded_mode());
                    let ghost is_mp = mode is LiveMp;
                    let tracked mut spsc_proto_opt = None;
                    let tracked mut spsc_obs_opt = None;
                    let tracked mut mp_ring_opt = None;
                    let tracked mut mp_ret_opt = None;
                    if !is_mp {
                        assert(!crossed);
                        let tracked proto = core.borrow_growing_protocol();
                        let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                        let tracked c = rebuilt_spsc_cursor.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, c.seen);
                        spsc_proto_opt = Some(proto);
                        spsc_obs_opt = Some(link_obs);
                    } else {
                        let tracked ret = obs.mp_link.tracked_unwrap();
                        assert(!crossed);
                        let tracked proto = core.borrow_mp_protocol();
                        let ghost key = proto.shared@.constant();
                        core.expose_growing_recycler();
                        mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
                        let tracked cur_ref = mp_cursor_opt.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, key.base);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                        ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                        ret.old_meta.key.index_is_mod(orig_ticket);
                        assert(ret.link_slot as int == slot_idx);
                        mp_ret_opt = Some(ret);
                    }
                    let tracked out_spsc_cursor;
                    let tracked out_mp_cursor;
                    let tracked _out_head_read;
                }
                // SAFETY: The growing consumer acquired LINK at `head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Ghost(is_mp),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(inactive_marker),
                        Tracked(spsc_proto_opt),
                        Tracked(&mut *reader),
                        Tracked(rebuilt_spsc_cursor),
                        Tracked(spsc_obs_opt),
                        Tracked(mp_ring_opt),
                        Tracked(mp_cursor_opt),
                        Tracked(mp_share_holder),
                        Tracked(mp_ret_opt),
                        Tracked(&mut *view)
                        => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
                    }
                    core.sc_advance_chunk_unified(chunk_ptr, head);
                }
                proof_decl! {
                    if !is_mp {
                        active.spsc = Some(SpscActiveFront {
                            cursor: Some(out_spsc_cursor.tracked_unwrap()),
                            held: None,
                        });
                    } else {
                        let tracked fcur = out_mp_cursor.tracked_unwrap();
                        active.mp = Some(MpActiveFront { cursor: fcur, held: None });
                    }
                }
                None
            }
            _ => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked empty_obs = obs.spsc.tracked_unwrap().empty.tracked_unwrap();
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked c = rebuilt_spsc_cursor.tracked_unwrap();
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                            empty_out.tracked_insert(0, empty_obs);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront { cursor: cur, held: None });
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = None;
                        }
                    }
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
