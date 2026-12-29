// verus: proven
//! Ghost state, invariants, and growth transitions for single-producer operations.

use super::super::activation::bounded_slot_namespace;
use super::super::growing_protocol::cursor::{CursorParkKey, ProducerCursor};
use super::super::growing_protocol::{GrowingSpscProtocol, entry_marker_namespace};
use super::super::producer_slot::view_selects_tail_chunk;
use super::super::{Core, SlotStorage};
use crate::queues::chunk::Chunk;
use crate::queues::chunk::empty_slots::sealed::physical_cells;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::spsc_ops_types::{
    SpscEnqueued, SpscEntryBound, SpscLife, SpscLinkRight, SpscRegistry, SpscShared,
    SpscTicketInstance, SpscWriter, SpscWriterToken,
};
use crate::queues::chunk::successor::verus::StagedLink;
use crate::queues::core::storage::PointsTo;
use crate::queues::queue_utils::RingLayout;
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::{EntryCache, EntryRight, ProducerTickets};
use crate::queues::vec_prefix::VecPrefixDrain;
use crate::queues::verus::bounded_physical::live::WriterProgress;
use crate::queues::verus::chunk_window::SideRight;
use crate::queues::verus::entry_markers::{
    ActiveClaim, EntrySeen, MarkerInvariant, ReleasedClaim, close_active_bound, open_active_bound,
    register_bound, release,
};
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, Reader};
use crate::queues::verus::growing_physical::tickets::empty_tickets;
use crate::queues::verus::growing_spsc::{
    GrowingWriterMeta, growing_begin_grow, growing_finish_grow, spsc_growing, spsc_into_growing,
};
use crate::queues::verus::producer_writer::SpscRefusal;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::shared::Shared;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Producer cursor fields excluding `waiting: PointsTo<bool>`, so `sp_make_room` can mutably borrow
/// `waiting_for_entry` while passing the remaining cursor ownership into `sp_grow`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct CursorBody<T, S: SlotStorage<T>> {
    pub(super) tracked share: Frac<ChunkLease<T, S>>,
    pub(super) tracked tail_word: AtomicPointsTo<*mut Chunk<T, S>>,
    pub(super) ghost tail_stamp: nat,
    pub(super) tracked next_word: AtomicPointsTo<*mut Chunk<T, S>>,
    pub(super) ghost next_stamp: nat,
    pub(super) tracked marker: Shared<MarkerInvariant>,
    pub(super) tracked active: ActiveClaim,
    pub(super) tracked wmeta: SpscWriterToken<S>,
    pub(super) tracked instance: SpscTicketInstance,
    pub(super) tracked take: SideRight,
    pub(super) ghost seen: ThreadView,
}

impl<T, S: SlotStorage<T>> CursorBody<T, S> {
    pub(super) open spec fn valid_for(
        &self,
        key: CursorParkKey<T, S>,
        waiting: bool,
        cover: ThreadView,
    ) -> bool {
        let lease = self.share.resource();
        let slots = lease.chunk_value().slot_values();
        let wm = self.wmeta@;
        &&& self.share.frac() == (1 as real) / (2 as real)
        &&& self.share.id() == wm.share_id
        &&& lease.binds(lease.pointer())
        &&& lease.pointer().addr() != 0
        &&& slots.len() == key.slots
        &&& self.tail_word.loc() == key.tail_chunk
        &&& self.tail_word.hist().get_value(self.tail_stamp) == Some(lease.pointer())
        &&& sees_latest(self.tail_word, self.seen, self.tail_stamp)
        &&& self.next_word.loc() == lease.chunk_value().successor_location()
        &&& self.next_word.hist().is_max_timestamp(self.next_stamp)
        &&& self.next_word.hist().get_value(self.next_stamp) == Some(ptr::null_mut::<Chunk<T, S>>())
        &&& sees_latest(self.next_word, self.seen, self.next_stamp)
        &&& waiting == !wm.entered
        &&& self.marker@.namespace() == key.entry_ns
        &&& self.marker@.constant().head == key.head
        &&& self.marker@.constant().claim == wm.marker_claim
        &&& self.marker@.constant().activation.0 == lease.chunk_value().entry_location()
        &&& self.marker@.constant().bound.is_some()
        &&& self.marker@.constant().bound_loc() == Some(wm.entry_bound)
        &&& self.marker@.constant().bound_start() == 2 * wm.life_key.first
        &&& self.marker@.constant().bound_initial_entered() == (wm.generation == 0)
        &&& self.active.of(self.marker@)
        &&& self.wmeta.id() == key.writer_meta
        &&& !wm.growing && wm.in_flight.is_none()
        &&& wm.instance == self.instance
        &&& wm.life_key.cells == physical_cells(slots, |s: S| s.link_location())
        &&& wm.life_key.vacant == S::spsc_vacant(slots)
        &&& wm.life_key.records == S::spsc_records(slots)
        &&& wm.life_key.link_records == S::spsc_link_records(slots)
        &&& self.take.id() == key.ring_head_owner
        &&& !self.take@.pending
        &&& self.seen.contains(lease.initialized_at())
        &&& self.seen.contains(self.take@.view)
        &&& self.seen.contains(self.marker@.constant().bound_reset_seen())
        &&& self.seen.contains(wm.life_key.initial)
        &&& cover.contains(self.seen)
    }

    pub(super) open spec fn matches_entry(&self, key: CursorParkKey<T, S>, cache: EntryCache) -> bool {
        let wm = self.wmeta@;
        &&& cache.owner() == key.head
        &&& cache.start() == 2 * wm.life_key.first
        &&& cache.floor().is_some() == wm.entered
        &&& if wm.generation == 0 {
            &&& cache.marker().is_none()
            &&& self.marker@.constant().activation == key.first_marker
        } else {
            &&& cache.marker() == Some(self.marker@.constant().activation)
        }
    }

    pub(super) proof fn split(tracked cursor: ProducerCursor<T, S>) -> (tracked out: (Self, PointsTo<bool>))
        ensures
            forall |key: CursorParkKey<T, S>, cover: ThreadView|
                #[trigger] cursor.valid_for(key, cover) ==> (
                    out.0.valid_for(key, *out.1.value(), cover) && out.1.id() == key.waiting_id
                ),
            forall |key: CursorParkKey<T, S>, cache: EntryCache|
                #[trigger] cursor.matches_entry(key, cache) ==> out.0.matches_entry(key, cache),
            out.0.wmeta == cursor.wmeta,
            out.0.share == cursor.share,
            out.0.tail_word == cursor.tail_word,
            out.0.tail_stamp == cursor.tail_stamp,
    {
        let tracked ProducerCursor {
            share, tail_word, tail_stamp, next_word, next_stamp, waiting,
            marker, active, wmeta, instance, take, seen,
        } = cursor;
        (
            Self {
                share, tail_word, tail_stamp, next_word, next_stamp,
                marker, active, wmeta, instance, take, seen,
            },
            waiting,
        )
    }

    pub(super) proof fn rejoin(tracked self, tracked waiting: PointsTo<bool>) -> (tracked cursor: ProducerCursor<T, S>)
        ensures
            forall |key: CursorParkKey<T, S>, cover: ThreadView|
                #[trigger] self.valid_for(key, *waiting.value(), cover) && waiting.id() == key.waiting_id
                ==> cursor.valid_for(key, cover),
            forall |key: CursorParkKey<T, S>, cache: EntryCache|
                #[trigger] self.matches_entry(key, cache) ==> cursor.matches_entry(key, cache),
            cursor.wmeta == self.wmeta,
    {
        ProducerCursor {
            share: self.share,
            tail_word: self.tail_word,
            tail_stamp: self.tail_stamp,
            next_word: self.next_word,
            next_stamp: self.next_stamp,
            waiting,
            marker: self.marker,
            active: self.active,
            wmeta: self.wmeta,
            instance: self.instance,
            take: self.take,
            seen: self.seen,
        }
    }
}

/// Active SPSC producer state for either a bounded or growing queue between unpark and re-park.
pub(super) open spec fn spsc_active_ready<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    writer: SpscWriter,
    entry: EntryCache,
    cursor: Option<ProducerCursor<T, S>>,
    role: RoleRight,
    view: ThreadView,
) -> bool {
    &&& core.spsc_attached()
    &&& writer.id() == core.spsc_writer_id()
    &&& !writer@.reserved
    &&& writer@.pending_refresh.is_none()
    &&& writer@.tickets.valid()
    &&& writer@.tickets.owns_tail()
    &&& writer@.tickets.visible(writer@.seen)
    &&& 2 * writer@.end == writer@.tickets.positions().tail
    &&& writer@.tickets.positions().tail <= writer@.tickets.positions().epoch
    &&& writer@.tickets.positions().head == core.head_counter().loc()
    &&& writer@.tickets.tail_word().loc() == core.tail_counter().loc()
    &&& writer@.tickets.epoch_word().loc() == core.epoch_counter().loc()
    &&& entry.current_for(writer@.tickets)
    &&& (entry.floor().is_some() ==> entry.origin() == writer@.floor)
    &&& (entry.floor().is_none() ==> entry.renewed().is_none())
    &&& writer@.seen.contains(writer@.floor.seen)
    &&& view.contains(writer@.seen)
    &&& role.matches(&core.role_fields().producer_flag())
    &&& view.contains(role.required_view())
    &&& if core.configuration().bounded_mode() {
        let meta = core.bounded_meta_opt().unwrap();
        &&& cursor.is_none()
        &&& writer@.tickets.positions().bounded
        &&& writer@.tickets.positions().window == 2 * meta.key.capacity as int
        &&& writer@.tickets.positions().epoch == writer@.floor.position + 2 * meta.key.capacity as int
        &&& writer@.initial == meta.initial
        &&& writer@.park_token.is_none()
        &&& entry.floor().is_some()
        &&& view.contains(meta.initial)
    } else {
        let proto = core.growing_protocol_opt().unwrap();
        &&& cursor matches Some(c) && {
            let gkey = proto.shared.growing_key();
            &&& c.valid_for(proto.cursor_park.constant(), view)
            &&& c.matches_entry(proto.cursor_park.constant(), entry)
            &&& writer@.park_token == Some(proto.park_token_id)
            &&& !writer@.tickets.positions().bounded
            &&& writer@.tickets.positions().window == gkey.window_size()
            &&& writer@.tickets.positions().first == gkey.first_marker
            &&& writer@.tickets.positions().pending.is_none()
            &&& writer@.seen.contains(c.wmeta@.life_key.initial)
            &&& 2 * c.wmeta@.life_key.first <= writer@.tickets.positions().tail
            &&& (c.wmeta@.generation == 0 ==> c.wmeta@.entered)
            &&& (c.wmeta@.entered ==> writer@.tickets.positions().epoch == writer@.floor.position + gkey.window_size()
                && 2 * c.wmeta@.life_key.first <= writer@.floor.position)
            &&& (!c.wmeta@.entered ==> writer@.tickets.positions().epoch == 2 * c.wmeta@.life_key.first + gkey.window_size()
                && writer@.floor.position <= 2 * c.wmeta@.life_key.first)
        }
    }
}

/// Borrows the current tail chunk lease and tail cursor atomic without runtime branching.
pub(super) proof fn borrow_spsc_tail_cursor<'a, T, S: SlotStorage<T>>(
    tracked core: &'a Core<T, S>,
    tracked share_and_tail: &'a Option<(
        Frac<ChunkLease<T, S>>,
        AtomicPointsTo<*mut Chunk<T, S>>,
        Ghost<nat>,
        Ghost<ThreadView>,
    )>,
    view: ThreadView,
) -> (tracked out: (
    &'a ChunkLease<T, S>,
    &'a AtomicPointsTo<*mut Chunk<T, S>>,
    Ghost<*mut Chunk<T, S>>,
    Ghost<Seq<S>>,
))
    requires
        core.spsc_attached(),
        if core.configuration().bounded_mode() {
            let meta = core.bounded_meta_opt().unwrap();
            share_and_tail.is_none() && view.contains(meta.initial)
        } else {
            let proto = core.growing_protocol_opt().unwrap();
            let key = proto.cursor_park.constant();
            share_and_tail matches Some((share, tail_word, tail_stamp, seen)) && {
                let lease = share.resource();
                &&& lease.binds(lease.pointer())
                &&& lease.chunk_value().slot_values().len() == key.slots
                &&& tail_word.loc() == key.tail_chunk
                &&& tail_word.hist().get_value(tail_stamp@) == Some(lease.pointer())
                &&& sees_latest(*tail_word, seen@, tail_stamp@)
                &&& seen@.contains(lease.initialized_at())
                &&& view.contains(seen@)
            }
        },
    ensures
        out.0.binds(out.2@),
        out.0.chunk_value().slot_values() == out.3@,
        out.3@.len() == core.ring_layout().slots(),
        view.contains(out.0.initialized_at()),
        out.1.loc() == core.tail_chunk_loc(),
        view_selects_tail_chunk(*out.1, view, out.2@),
        core.configuration().bounded_mode() ==> out.3@ == core.bounded_meta_opt().unwrap().binding.slot_values(),
        !core.configuration().bounded_mode() ==> {
            let (share, _, _, _) = share_and_tail.unwrap();
            &&& out.3@ == share.resource().chunk_value().slot_values()
            &&& out.2@ == share.resource().pointer()
        },
{
    if core.configuration().bounded_mode() {
        let ghost meta = core.bounded_meta_opt().unwrap();
        let tracked (lease, points, _tail_view, Ghost(stamp)) =
            core.borrow_bounded_tail_loan(meta.binding.pointer(), meta.binding.slot_values());
        ThreadView::contains_trans(view, meta.initial, core.initial_allocation_view().unwrap());
        ThreadView::contains_trans(view, core.initial_allocation_view().unwrap(), lease.initialized_at());
        assert(view_selects_tail_chunk(*points, view, meta.binding.pointer())) by {
            assert forall |s: nat| #[trigger] points.hist().contains_timestamp(s) && {
                points.get_timestamp(view).is_none() || points.get_timestamp(view).unwrap() <= s
            } implies points.hist().value(s) == meta.binding.pointer() by {
                assert(s == stamp);
            };
        };
        (lease, points, Ghost(meta.binding.pointer()), Ghost(meta.binding.slot_values()))
    } else {
        let tracked (share, tail_word, Ghost(tail_stamp), Ghost(seen)) = share_and_tail.tracked_borrow();
        let tracked lease = share.borrow();
        ThreadView::contains_trans(view, seen, lease.initialized_at());
        tail_word.get_timestamp_monotonic(view, seen);
        assert(view_selects_tail_chunk(*tail_word, view, lease.pointer())) by {
            assert forall |s: nat| #[trigger] tail_word.hist().contains_timestamp(s) && {
                tail_word.get_timestamp(view).is_none() || tail_word.get_timestamp(view).unwrap() <= s
            } implies tail_word.hist().value(s) == lease.pointer() by {
                assert(s <= tail_stamp);
                assert(tail_stamp <= tail_word.get_timestamp(view).unwrap());
                assert(s == tail_stamp);
            };
        };
        (lease, tail_word, Ghost(lease.pointer()), Ghost(lease.chunk_value().slot_values()))
    }
}

/// Linear batch state (objective part) threaded through `VecPrefixDrain::take_batch` inside `Core::sp_fill`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpBatchState<'a, T, S: SlotStorage<T>> {
    pub(super) tracked shared: &'a SpscShared<S>,
    pub(super) tracked registry: &'a SpscRegistry,
    pub(super) tracked writer: SpscWriter,
    pub(super) tracked wmeta: Option<SpscWriterToken<S>>,
    pub(super) tracked instance: Option<SpscTicketInstance>,
    pub(super) tracked role: RoleRight,
    pub(super) tracked receipts: Map<int, SpscEnqueued<S>>,
    pub(super) ghost base_writer: WriterProgress,
    pub(super) ghost base_wmeta: Option<SpscWriterToken<S>>,
    pub(super) ghost base_instance: Option<SpscTicketInstance>,
    pub(super) ghost base_role: RoleRight,
    pub(super) ghost base_view: ThreadView,
    pub(super) ghost input: Seq<T>,
    pub(super) ghost cursor: int,
    pub(super) ghost count: usize,
}

/// Linear batch progress pairing `SpBatchState` with the thread view.
pub(in crate::queues) type SpBatchProgress<'a, T, S> = (SpBatchState<'a, T, S>, ViewSeen);

pub(super) open spec fn sp_batch_valid<'a, T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    chunk_slots: Seq<S>,
    step: int,
    position: i64,
    progress: SpBatchProgress<'a, T, S>,
) -> bool {
    let (state, view) = progress;
    &&& 0 <= step <= state.count
    &&& 0 <= state.cursor
    &&& state.cursor + state.count <= state.input.len()
    &&& core.spsc_attached()
    &&& state.shared.is_bounded() == core.configuration().bounded_mode()
    &&& state.shared.spsc_key().registry() == Some(state.registry.id())
    &&& state.shared.spsc_key().writer() == core.spsc_writer_id()
    &&& state.shared.spsc_key().slots() == core.ring_layout().slots() as int
    &&& state.registry.id() == core.spsc_registry_id()
    &&& state.writer.id() == core.spsc_writer_id()
    &&& state.writer@ == (WriterProgress {
        end: state.base_writer.end + step,
        reserved: false,
        seen: state.writer@.seen,
        ..state.base_writer
    })
    &&& state.wmeta.is_some() == state.base_wmeta.is_some()
    &&& (state.wmeta matches Some(wm) ==> {
        let base = state.base_wmeta.unwrap();
        &&& wm.id() == base.id()
        &&& wm@ == base@
    })
    &&& state.instance == state.base_instance
    &&& state.role == state.base_role
    &&& state.role.matches(&core.role_fields().producer_flag())
    &&& view@.contains(state.base_view)
    &&& view@.contains(state.writer@.seen)
    &&& view@.contains(state.role.required_view())
    &&& state.writer@.seen.contains(state.base_writer.seen)
    &&& crate::queues::verus::sp_credit::represents(position, 2 * (state.base_writer.end + step))
    &&& 2 * (state.base_writer.end + state.count) <= state.base_writer.tickets.positions().epoch
    &&& chunk_slots.len() == core.ring_layout().slots()
    &&& if core.configuration().bounded_mode() {
        &&& S::spsc_bounded_key_typed(state.shared.constant(), chunk_slots)
        &&& view@.contains(state.shared.constant().initial)
        &&& state.wmeta.is_none()
        &&& state.instance.is_none()
    } else {
        let gkey = state.shared.growing_key();
        &&& state.wmeta matches Some(wm) && {
            &&& wm.id() == gkey.writer_meta
            &&& !wm@.growing && wm@.in_flight.is_none()
            &&& state.instance == Some(wm@.instance)
            &&& wm@.life_key.cells == physical_cells(chunk_slots, |s: S| s.link_location())
            &&& wm@.life_key.vacant == S::spsc_vacant(chunk_slots)
            &&& wm@.life_key.records == S::spsc_records(chunk_slots)
            &&& wm@.life_key.link_records == S::spsc_link_records(chunk_slots)
        }
        &&& gkey.vacancy == S::link_vacancy()
        &&& gkey.payload == S::spsc_payload_word()
        &&& gkey.link == S::spsc_link_word()
    }
    &&& (forall |i: int| #[trigger] state.receipts.contains_key(i) <==> state.cursor <= i < state.cursor + step)
    &&& (forall |i: int| state.cursor <= i < state.cursor + step ==> {
        let r = #[trigger] state.receipts[i];
        &&& r.registry() == state.registry.id()
        &&& r.record().ticket == state.base_writer.end + (i - state.cursor)
        &&& S::item(r.record().payload) == state.input[i]
        &&& view@.contains(r.record().message.message)
    })
}

/// Objective state carried across iterations of `Core::sp_fill`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpFillContext<'a, T, S: SlotStorage<T>> {
    pub(super) tracked shared: &'a SpscShared<S>,
    pub(super) tracked registry: &'a SpscRegistry,
    pub(super) tracked writer: SpscWriter,
    pub(super) tracked entry: EntryCache,
    pub(super) tracked role: RoleRight,
    pub(super) tracked receipts: Map<int, SpscEnqueued<S>>,
    pub(super) tracked refusal: Option<SpscRefusal>,
    pub(super) ghost orig_writer_id: Loc,
    pub(super) ghost orig_end: int,
    pub(super) ghost orig_initial: ThreadView,
    pub(super) ghost orig_park_token: Option<Loc>,
    pub(super) ghost orig_role: RoleRight,
    pub(super) ghost before: ThreadView,
    pub(super) ghost incoming: Seq<T>,
}

/// Linear state carried across iterations of `Core::sp_fill`, pairing `SpFillContext` with cursor and view.
pub(in crate::queues) type SpFillState<'a, T, S> =
    (SpFillContext<'a, T, S>, Option<ProducerCursor<T, S>>, ViewSeen);

pub(super) open spec fn sp_fill_state_valid<'a, T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    drain: &VecPrefixDrain<'_, T>,
    full: SpFillState<'a, T, S>,
) -> bool {
    let (st, cursor, view) = full;
    &&& drain.valid()
    &&& drain.incoming() == st.incoming
    &&& spsc_active_ready(core, st.writer, st.entry, cursor, st.role, view@)
    &&& st.shared.is_bounded() == core.configuration().bounded_mode()
    &&& st.shared.namespace() == bounded_slot_namespace()
    &&& st.shared.spsc_key().head() == core.head_counter().loc()
    &&& st.shared.spsc_key().tail() == core.tail_counter().loc()
    &&& st.shared.spsc_key().epoch() == core.epoch_counter().loc()
    &&& st.shared.spsc_key().writer() == core.spsc_writer_id()
    &&& st.shared.spsc_key().slots() == core.ring_layout().slots() as int
    &&& st.shared.spsc_key().window_size() == core.configuration().credit_window()
    &&& st.shared.spsc_key().registry() == Some(st.registry.id())
    &&& st.registry.id() == core.spsc_registry_id()
    &&& (core.configuration().bounded_mode() ==> {
        let meta = core.bounded_meta_opt().unwrap();
        &&& st.shared.constant().window == meta.key
        &&& st.shared.constant().initial == meta.initial
        &&& st.shared.constant().vacancy == S::link_vacancy()
        &&& st.shared.constant().payload == S::spsc_payload_word()
        &&& S::spsc_bounded_key_typed(st.shared.constant(), meta.binding.slot_values())
    })
    &&& (!core.configuration().bounded_mode() ==> *st.shared == core.growing_protocol_opt().unwrap().shared)
    &&& st.writer.id() == st.orig_writer_id
    &&& (st.refusal matches Some(sample) ==> sample.observed.1.position == st.writer@.floor.position)
    &&& (st.refusal matches Some(sample) ==> sample.full(
        core.head_counter().loc(), 2 * st.writer@.end, core.bounded_capacity(), st.before, view@,
    ))
    &&& st.writer@.end == st.orig_end + drain.cursor() as int
    &&& st.writer@.initial == st.orig_initial
    &&& st.writer@.park_token == st.orig_park_token
    &&& st.role == st.orig_role
    &&& view@.contains(st.before)
    &&& (forall |i: int| #[trigger] st.receipts.contains_key(i) <==> 0 <= i < drain.cursor() as int)
    &&& (forall |i: int| 0 <= i < drain.cursor() as int ==> {
        let enq = #[trigger] st.receipts[i];
        &&& enq.registry() == core.spsc_registry_id()
        &&& enq.record().ticket == st.orig_end + i
        &&& S::item(enq.record().payload) == st.incoming[i]
        &&& view@.contains(enq.record().message.message)
    })
}

pub(super) open spec fn same_fill_origin<'a, T, S: SlotStorage<T>>(
    a: SpFillState<'a, T, S>,
    b: SpFillState<'a, T, S>,
) -> bool {
    let (a, _, _) = a;
    let (b, _, _) = b;
    &&& a.shared == b.shared
    &&& a.registry == b.registry
    &&& a.orig_writer_id == b.orig_writer_id
    &&& a.orig_end == b.orig_end
    &&& a.orig_initial == b.orig_initial
    &&& a.orig_park_token == b.orig_park_token
    &&& a.orig_role == b.orig_role
    &&& a.before == b.before
    &&& a.incoming == b.incoming
}

pub(super) open spec fn same_batch_origin<'a, T, S: SlotStorage<T>>(
    a: SpBatchProgress<'a, T, S>,
    b: SpBatchProgress<'a, T, S>,
) -> bool {
    let (a, _) = a;
    let (b, _) = b;
    &&& a.shared == b.shared
    &&& a.registry == b.registry
    &&& a.base_writer == b.base_writer
    &&& a.base_wmeta == b.base_wmeta
    &&& a.base_instance == b.base_instance
    &&& a.base_role == b.base_role
    &&& a.base_view == b.base_view
    &&& a.input == b.input
    &&& a.cursor == b.cursor
    &&& a.count == b.count
}

/// Initializes a freshly allocated chunk's `Life` and bound `MarkerInvariant`.
pub(super) proof fn prepare_next_chunk_life_and_marker<T, S: SlotStorage<T>>(
    next_slots: Seq<S>,
    tracked next_init: S::Initialization,
    tracked next_entry_right: EntryRight,
    tracked view: ViewSeen,
    head_loc: CellId,
    start_ticket: int,
    slots_len: usize,
) -> (tracked out: (
    Shared<MarkerInvariant>,
    ActiveClaim,
    EntrySeen,
    SpscEntryBound,
    SpscLife<S>,
    GhostVar<Reader<Option<S::Record>, S::Vacancy>>,
    SpscTicketInstance,
    SpscTicketInstance,
    ViewSeen,
))
    requires
        S::slots_vacant(next_slots, next_init),
        next_slots.len() == slots_len,
        2 <= slots_len <= usize::MAX,
        next_entry_right.valid(),
        next_entry_right.entry().is_none(),
        !next_entry_right.initial_entered(),
        next_entry_right.owner() == Some(head_loc),
        next_entry_right.start() == 2 * start_ticket,
        view@.contains(next_entry_right.reset_seen()),
        sees_latest(next_entry_right.word(), view@, next_entry_right.latest()),
    ensures
        out.8@.contains(view@),
        out.8@.contains(S::vacancy_view(next_init)),
        out.8@.contains(next_entry_right.reset_seen()),
        out.0@.namespace() == entry_marker_namespace(),
        out.0@.constant().head == head_loc,
        out.0@.constant().activation == next_entry_right.activation(),
        out.0@.constant().bound.is_some(),
        out.0@.constant().bound_loc() == Some(out.3.id()),
        out.0@.constant().bound_start() == 2 * start_ticket,
        !out.0@.constant().bound_initial_entered(),
        out.0@.constant().bound_reset_seen() == next_entry_right.reset_seen(),
        out.1.of(out.0@),
        out.2.of(out.0@),
        !out.2.published(),
        out.2@ == out.8@,
        out.3@.is_none(),
        out.4.valid(),
        out.4.loaned_word.is_none(),
        out.4.key.cells == physical_cells(next_slots, |s: S| s.link_location()),
        out.4.key.first == start_ticket,
        out.4.key.initial == out.8@,
        out.4.key.empty == S::link_vacancy(),
        out.4.key.full == S::spsc_payload_word(),
        out.4.key.link == S::spsc_link_word(),
        out.4.key.vacant == S::spsc_vacant(next_slots),
        out.4.key.records == S::spsc_records(next_slots),
        out.4.key.link_records == S::spsc_link_records(next_slots),
        out.4.key.slots() == slots_len as int,
        out.4.consumed == start_ticket,
        out.4.end == start_ticket,
        out.4.floor == out.8@,
        out.4.frozen.is_none(),
        out.4.records == Map::<int, Option<S::Record>>::empty(),
        out.5.id() == out.4.key.reader,
        out.5@ == out.4.reader@,
        forall |i: usize| i < slots_len && #[trigger] out.4.vacated.contains_key(i) ==>
            out.4.vacated[i].ticket < out.4.key.first,
        forall |i: usize| i < slots_len ==>
            out.4.floor.contains((#[trigger] out.4.all_points()[i]).hist().thread_view(out.4.empties[i])),
        out.6 == out.4.instance,
        out.7 == out.4.instance,
{
    S::spsc_word_axioms(next_slots);
    let tracked (next_vacancies, next_points, Ghost(next_empties), life_seen) =
        S::spsc_life_parts(next_slots, next_init, view);
    ThreadView::contains_trans(life_seen@, view@, next_entry_right.reset_seen());
    next_entry_right.word().get_timestamp_monotonic(life_seen@, view@);
    let tracked (next_marker_inv, next_active, next_entry_seen, next_bound) =
        register_bound(next_entry_right, life_seen@, head_loc, entry_marker_namespace());
    let tracked next_marker_shared = Shared::new(next_marker_inv);
    let tracked (next_t_inst, next_t_next) = empty_tickets(start_ticket);
    let tracked (next_r_auth, next_r_var) = GhostVarAuth::new(Reader::<Option<S::Record>, S::Vacancy> {
        consumed: start_ticket, floor: life_seen@, hold: Hold::Free, taken: None, lent: None,
    });
    let ghost next_cells = physical_cells(next_slots, |s: S| s.link_location());
    let ghost next_life_key = LifeKey::<Option<S::Record>, S::Vacancy, S::MarkerWord> {
        cells: next_cells, first: start_ticket, initial: life_seen@,
        registry: next_t_inst.id(), reader: next_r_auth.id(),
        empty: S::link_vacancy(), full: S::spsc_payload_word(), link: S::spsc_link_word(),
        vacant: S::spsc_vacant(next_slots), records: S::spsc_records(next_slots),
        link_records: S::spsc_link_records(next_slots),
    };
    let tracked next_life = Life::begin(
        next_life_key, next_t_inst, next_t_next, next_r_auth,
        next_vacancies, next_points, next_empties,
    );
    let tracked next_inst_prod = next_life.instance.clone();
    let tracked next_inst_cons = next_life.instance.clone();
    assert forall |i: usize| i < slots_len && #[trigger] next_life.vacated.contains_key(i) implies
        next_life.vacated[i].ticket < next_life.key.first by {
        assert(next_life.vacant.contains_key(i));
    };
    assert forall |t: int| !#[trigger] next_life.records.contains_key(t) by {
        if next_life.records.contains_key(t) {
            assert(next_life.live(t));
        }
    };
    assert(next_life.records =~= Map::<int, Option<S::Record>>::empty());
    (
        next_marker_shared, next_active, next_entry_seen, next_bound,
        next_life, next_r_var, next_inst_prod, next_inst_cons, life_seen,
    )
}

/// Opens the growing SPSC invariant to withdraw `ProducerTickets` and freeze the `LINK` slot.
pub(super) proof fn begin_grow_state<T, S: SlotStorage<T>>(
    tracked proto: &GrowingSpscProtocol<T, S>,
    tracked old_instance: SpscTicketInstance,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut SpscWriterToken<S>,
    seen: ThreadView,
    tracked credit: OpenInvariantCredit,
) -> (tracked out: (ProducerTickets, SpscLinkRight, S::Vacancy))
    requires
        !proto.shared.is_bounded(),
        old(writer).id() == proto.shared.growing_key().writer,
        old(wmeta).id() == proto.shared.growing_key().writer_meta,
        old_instance == old(wmeta)@.instance,
        !old(writer)@.reserved,
        old(writer)@.pending_refresh.is_none(),
        2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
        old(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().epoch,
        seen.contains(old(writer)@.seen),
    ensures
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { growing: true, ..old(wmeta)@ }),
        out.0.valid(),
        !out.0.owns_tail(),
        out.0.tail_word() == old(writer)@.tickets.tail_word(),
        out.0.epoch_word() == old(writer)@.tickets.epoch_word(),
        out.0.positions() == old(writer)@.tickets.positions(),
        out.1.position == old(writer)@.end,
        out.1.ticket.instance_id() == old(wmeta)@.life_key.registry,
        seen.contains(out.1.mark@.seen),
        out.1.mark@.granted == seen,
        (old(wmeta)@.life_key.vacant)(old(wmeta)@.life_key.index(old(writer)@.end), out.2, out.1.mark@.seen),
    opens_invariants [proto.shared.namespace()]
{
    let ghost gkey = proto.shared.growing_key();
    let tracked mut tickets_opt: Option<ProducerTickets> = None;
    let tracked mut link_right_opt: Option<SpscLinkRight> = None;
    let tracked mut link_vacancy_opt: Option<S::Vacancy> = None;
    open_atomic_invariant_in_proof!(credit => proto.shared.objective().inner() => spsc => {
        let tracked parts = spsc_into_growing(spsc, proto.shared.spsc_key());
        let tracked (next_parts, tks, lright, lvac) = growing_begin_grow(
            gkey, parts, old_instance, writer, wmeta, seen,
        );
        tickets_opt = Some(tks);
        link_right_opt = Some(lright);
        link_vacancy_opt = Some(lvac);
        spsc = spsc_growing(gkey, next_parts);
    });
    (
        tickets_opt.tracked_unwrap(),
        link_right_opt.tracked_unwrap(),
        link_vacancy_opt.tracked_unwrap(),
    )
}

/// Binds a staged successor link to the producer cursor and packages the old marker release and next metadata.
pub(super) proof fn bind_and_release_link<T, S: SlotStorage<T>>(
    tracked staged_link: StagedLink<Chunk<T, S>>,
    tracked tail_word: &AtomicPointsTo<*mut Chunk<T, S>>,
    tracked old_lease: &ChunkLease<T, S>,
    tracked old_marker: Shared<MarkerInvariant>,
    tracked old_active: ActiveClaim,
    tracked tickets: &ProducerTickets,
    tracked next_marker_cons: Shared<MarkerInvariant>,
    tracked next_entry_seen: EntrySeen,
    tracked next_inst_cons: SpscTicketInstance,
    tracked view: &mut ViewSeen,
    layout: RingLayout,
    tail: i64,
    tail_stamp: nat,
    tracked bind_credit: OpenInvariantCredit,
    tracked rel_credit: OpenInvariantCredit,
) -> (tracked out: (
    StagedLink<Chunk<T, S>>,
    ViewAt<ReleasedClaim>,
    ViewAt<(Shared<MarkerInvariant>, (EntrySeen, SpscTicketInstance))>,
))
    requires
        staged_link.source().is_none(),
        old_lease.binds(old_lease.pointer()),
        old(view)@.contains(old_lease.initialized_at()),
        sees_latest(*tail_word, old(view)@, tail_stamp),
        tail_word.hist().get_value(tail_stamp) == Some(old_lease.pointer()),
        old_marker@.constant().bound.is_some(),
        old_marker@.constant().activation == tickets.active(),
        old_marker@.constant().head == tickets.positions().head,
        old_lease.chunk_value().entry_location() == old_marker@.constant().activation.0,
        old_lease.chunk_value().slot_values().len() == layout.slots(),
        old_active.of(old_marker@),
        staged_link.write().cell.loc() == old_lease.chunk_value().successor_location(),
        ({
            let index = (tail as int / 2) % layout.slots() as int;
            &&& 0 <= index < layout.slots()
            &&& staged_link.write().slot == S::physical_cell(old_lease.chunk_value().slot_values()[index])
        }),
        tickets.valid(),
        tickets.visible(old(view)@),
        !tickets.positions().bounded,
        tickets.positions().pending.is_some(),
        staged_link.write().activation == tickets.positions().pending,
        tickets.tail_word().hist().get_value(tickets.positions().tail_stamp) == Some(tail),
    ensures
        out.0.write() == staged_link.write(),
        out.0.source() == Some((*tail_word, tail_stamp, *tickets, layout.slots())),
        out.1.value().of(old_marker@),
        out.2.value() == (next_marker_cons, (next_entry_seen, next_inst_cons)),
        final(view)@.contains(old(view)@),
        final(view)@.contains(out.1.thread_view()),
        final(view)@.contains(out.2.thread_view()),
        out.1.thread_view().contains(old(view)@),
        out.2.thread_view().contains(out.1.thread_view()),
    opens_invariants [old_marker@.namespace()]
{
    let tracked mut bound_link_opt: Option<StagedLink<Chunk<T, S>>> = None;
    open_atomic_invariant_in_proof!(bind_credit => old_marker.borrow().objective().inner() => mstate => {
        let tracked (old_entry_right, claim_auth, seen_auth, bound_var) =
            open_active_bound(old_marker.borrow(), mstate, &old_active);
        let tracked bound_link = staged_link.bind_cursor(
            tail_word, old_lease, &old_entry_right, tickets, &*view,
            layout, tail, tail_stamp,
        );
        bound_link_opt = Some(bound_link);
        mstate = close_active_bound(
            old_marker@.constant(), old_entry_right, claim_auth, seen_auth, bound_var,
        );
    });
    let tracked bound_link = bound_link_opt.tracked_unwrap();
    let tracked old_released_claim = release(old_marker.borrow(), old_active, rel_credit);
    let tracked (old_rel_at, after_rel) = ViewAt::new_incl(old_released_claim, *view);
    let tracked (next_meta_at, after_meta) =
        ViewAt::new_incl((next_marker_cons, (next_entry_seen, next_inst_cons)), after_rel);
    *view = after_meta;
    ThreadView::contains_trans(view@, old_rel_at.thread_view(), old(view)@);
    (bound_link, old_rel_at, next_meta_at)
}

/// Returns updated `ProducerTickets` to the growing SPSC invariant to complete `sp_grow`.
pub(super) proof fn finish_grow_state<T, S: SlotStorage<T>>(
    tracked proto: &GrowingSpscProtocol<T, S>,
    tracked tickets: ProducerTickets,
    after: ThreadView,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut SpscWriterToken<S>,
    tracked credit: OpenInvariantCredit,
)
    requires
        !proto.shared.is_bounded(),
        old(writer).id() == proto.shared.growing_key().writer,
        old(wmeta).id() == proto.shared.growing_key().writer_meta,
        old(writer)@.reserved,
        old(wmeta)@.growing,
        !old(wmeta)@.entered,
        old(wmeta)@.life_key.first == old(writer)@.end,
        tickets.valid(),
        !tickets.owns_tail(),
        !tickets.positions().bounded,
        tickets.positions().head == proto.shared.growing_key().head,
        tickets.tail_word() == old(writer)@.tickets.tail_word(),
        tickets.epoch_word().loc() == proto.shared.growing_key().epoch,
        tickets.positions().window == proto.shared.growing_key().window_size(),
        tickets.positions().first == proto.shared.growing_key().first_marker,
        tickets.positions().pending.is_none(),
        tickets.positions().tail == 2 * old(writer)@.end,
        tickets.positions().epoch == 2 * old(writer)@.end + proto.shared.growing_key().window_size(),
        tickets.visible(after),
        after.contains(old(writer)@.seen),
    ensures
        final(writer).id() == old(writer).id(),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.tail_word() == tickets.tail_word(),
        final(writer)@.tickets.epoch_word() == tickets.epoch_word(),
        final(writer)@.tickets.positions() == tickets.positions(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets, reserved: false, seen: after, ..old(writer)@
        }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { growing: false, ..old(wmeta)@ }),
    opens_invariants [proto.shared.namespace()]
{
    let ghost gkey = proto.shared.growing_key();
    open_atomic_invariant_in_proof!(credit => proto.shared.objective().inner() => spsc => {
        let tracked parts = spsc_into_growing(spsc, proto.shared.spsc_key());
        let tracked next_parts = growing_finish_grow(
            gkey, parts, tickets, after, writer, wmeta,
        );
        spsc = spsc_growing(gkey, next_parts);
    });
}

} // verus!
