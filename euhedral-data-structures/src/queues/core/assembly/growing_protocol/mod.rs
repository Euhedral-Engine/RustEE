// verus: proven
//! Persistent growing SPSC protocol state attached to Core before sharing.

pub(in crate::queues) mod consumer_cursor;
pub(in crate::queues) mod cursor;

use super::Core;
use super::FirstChunkBinding;
use super::activation::bounded_slot_namespace;
use super::recycler::RecyclerStart;
use crate::queues::chunk::Chunk;
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::empty_slots::sealed::physical_cells;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::spsc_ops_types::{
    SpscRegistry, SpscShared, SpscTicketInstance, SpscWriterToken,
};
use crate::queues::chunk::successor::verus::{
    LinkPublication, LinkPublicationParts, StagedShare, StagedShareParts,
};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::core::initial_chunk::InitialChunk;
use crate::queues::core::storage::PointsTo;
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_physical::{PhysicalInvariant, PhysicalReader};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::chunk_window::RingInvariant;
use crate::queues::verus::entry_markers::{
    EntrySeen, MarkerInvariant, ReleasedClaim, register_bound,
};
use crate::queues::verus::growing_physical::loan::{self, Released};
use crate::queues::verus::growing_spsc::handoff::make_empty_handoff_table;
use crate::queues::verus::growing_spsc::{
    HandoffMeta, HandoffTableInvariant, prepare_growing_spsc,
};
use crate::queues::verus::producer_writer::WriterState;
use crate::queues::verus::sp_credit::sees_latest;
use consumer_cursor::{
    ConsumerCursor, ConsumerParkInvariant, consumer_park_namespace, new_consumer_park_with_parts,
};
use cursor::{
    CursorParkInvariant, ProducerCursor, cursor_park_namespace, new_cursor_park_with_token,
};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::shared::Shared;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) open spec fn handoff_table_namespace() -> int {
    20
}

pub(in crate::queues) open spec fn entry_marker_namespace() -> int {
    23
}

/// Objective per-generation payload stored beside `LinkPublication` and `old_share` in `HandoffTableInvariant`.
pub(in crate::queues) type GrowingHandoffExtra<T, S> = (
    (StagedShareParts<T, S>, AtomicPointsTo<*mut Chunk<T, S>>),
    (
        (ViewAt<ReleasedClaim>, <S as crate::queues::chunk::front_selection::FrontWord>::Vacancy),
        ViewAt<(Shared<MarkerInvariant>, (EntrySeen, SpscTicketInstance))>,
    ),
);

/// Entry predicate coupling each generation's `HandoffMeta`, successor share/marker, `LinkPublication`,
/// and producer's released share of the old chunk atomically at the `LINK` Release store.
pub(in crate::queues) open spec fn growing_handoff_entry_valid<T, S: SlotStorage<T>>(
    head: CellId,
    slots: usize,
    entry_ns: int,
) -> spec_fn(
    nat,
    HandoffMeta<S::Record, S::Vacancy, S::MarkerWord>,
    GrowingHandoffExtra<T, S>,
    LinkPublicationParts<Chunk<T, S>, S::MarkerWord>,
    Released<Frac<ChunkLease<T, S>>>,
) -> bool {
    |_g: nat,
     meta: HandoffMeta<S::Record, S::Vacancy, S::MarkerWord>,
     extra: GrowingHandoffExtra<T, S>,
     pub_parts: LinkPublicationParts<Chunk<T, S>, S::MarkerWord>,
     old_share: Released<Frac<ChunkLease<T, S>>>| {
        let pub_rec = LinkPublication::from_parts(pub_parts);
        let ((staged_parts, next_word), ((rel_claim, link_vac), next_meta)) = extra;
        let (next_marker, (next_seen, next_inst)) = next_meta.value();
        let staged = StagedShare::<T, S>::from_parts(staged_parts);
        let next_lease = staged.custody().resource();
        let next_slots = next_lease.chunk_value().slot_values();
        let old_frac = loan::value(old_share);
        let old_lease = old_frac.resource();
        let old_slots = old_lease.chunk_value().slot_values();
        let old_idx = (meta.position % slots as int) as usize;
        &&& staged.matches(next_word)
        &&& staged.custody().frac() == (1 as real) / (2 as real)
        &&& staged.custody().id() == meta.next_share_id
        &&& next_lease.binds(next_lease.pointer())
        &&& next_lease.pointer().addr() != 0
        &&& next_lease.chunk_value().terminal_empty()
        &&& next_lease.chunk_value().recycle_view().is_none()
        &&& next_slots.len() == slots
        &&& pub_rec.successor() == staged.write()
        &&& pub_rec.successor().slot == meta.link_cell
        &&& pub_rec.successor().cell.matches(next_word)
        &&& pub_rec.successor().cell.loc() == next_word.loc()
        &&& pub_rec.successor().cell.stored_at() == staged.write().cell.stored_at()
        &&& pub_rec.successor().cell.lease.pointer() == next_lease.pointer()
        &&& pub_rec.marker() == meta.link_word
        &&& pub_rec.receipt().order == core::sync::atomic::Ordering::Release
        &&& pub_rec.receipt().timestamp == meta.link_stamp
        &&& pub_rec.receipt().message_view == meta.link_view
        &&& meta.link_view.contains(staged.write().cell.stored_at())
        &&& meta.link_view.contains(next_lease.initialized_at())
        &&& meta.link_view.contains(rel_claim.thread_view())
        &&& meta.link_view.contains(next_meta.thread_view())
        &&& meta.link_view.contains(next_seen@)
        &&& meta.link_view.contains(next_marker@.constant().bound_reset_seen())
        &&& meta.link_view.contains(old_share.0.thread_view())
        &&& loan::valid(old_share)
        &&& old_frac.frac() == (1 as real) / (2 as real)
        &&& old_frac.id() == meta.old_share_id
        &&& old_lease.chunk_value().successor_location() == next_word.loc()
        &&& old_slots.len() == slots
        &&& 0 <= old_idx < slots
        &&& (S::spsc_vacant(old_slots))(old_idx, link_vac, meta.link_view)
        &&& rel_claim.value().claim_id() == meta.old_marker_claim
        &&& rel_claim.value().is_released()
        &&& next_marker@.namespace() == entry_ns
        &&& next_marker@.constant().head == head
        &&& next_marker@.constant().claim == meta.next_marker_claim
        &&& next_marker@.constant().activation.0 == next_lease.chunk_value().entry_location()
        &&& next_marker@.constant().bound.is_some()
        &&& next_marker@.constant().bound_loc() == Some(meta.next_entry_bound)
        &&& next_marker@.constant().bound_start() == 2 * meta.next_first
        &&& !next_marker@.constant().bound_initial_entered()
        &&& next_seen.of(next_marker@)
        &&& !next_seen.published()
        &&& next_inst == meta.next_instance
        &&& meta.next_cells == physical_cells(next_slots, |s: S| s.link_location())
        &&& meta.next_vacant == S::spsc_vacant(next_slots)
        &&& meta.next_records == S::spsc_records(next_slots)
        &&& meta.next_link_records == S::spsc_link_records(next_slots)
    }
}

pub(in crate::queues) type GrowingHandoffTable<T, S> = HandoffTableInvariant<
    ChunkLease<T, S>,
    LinkPublicationParts<Chunk<T, S>, <S as crate::queues::chunk::LinkWord>::MarkerWord>,
    GrowingHandoffExtra<T, S>,
    <S as crate::queues::chunk::front_selection::FrontWord>::Record,
    <S as crate::queues::chunk::front_selection::FrontWord>::Vacancy,
    <S as crate::queues::chunk::LinkWord>::MarkerWord,
>;

/// Persistent objective growing SPSC protocol state stored on Core before Arc sharing.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct GrowingSpscProtocol<T, S: SlotStorage<T>> {
    pub tracked shared: SpscShared<S>,
    pub tracked registry: SpscRegistry,
    pub tracked cursor_park: CursorParkInvariant<T, S>,
    pub tracked consumer_park: ConsumerParkInvariant<T, S>,
    pub tracked handoff: GrowingHandoffTable<T, S>,
    pub tracked ring: Shared<RingInvariant<Chunk<T, S>>>,
    pub ghost slots: usize,
    pub ghost max_pooled: usize,
    pub ghost reader_id: Loc,
    pub ghost writer_id: Loc,
    pub ghost writer_meta_id: Loc,
    pub ghost reader_meta_id: Loc,
    pub ghost park_token_id: Loc,
    pub ghost consumer_park_id: Loc,
    pub ghost handoff_meta_id: Loc,
    pub ghost initial_view: ThreadView,
}

impl<T, S: SlotStorage<T>> GrowingSpscProtocol<T, S> {
    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, S>) -> bool {
        let gkey = self.shared.growing_key();
        &&& !core.configuration().bounded_mode()
        &&& core.configuration().valid_credit_window()
        &&& core.configuration().credit_window() == 2 * (core.ring_layout().slots() as int - 1)
        &&& !self.shared.is_bounded()
        &&& self.shared.namespace() == bounded_slot_namespace()
        &&& gkey.head == core.head_counter().loc()
        &&& gkey.tail == core.tail_counter().loc()
        &&& gkey.epoch == core.epoch_counter().loc()
        &&& core.configuration().valid_credit_window()
        &&& core.configuration().credit_window() as int == gkey.window_size()
        &&& gkey.slots == core.ring_layout().slots()
        &&& self.slots == core.ring_layout().slots()
        &&& gkey.vacancy == S::link_vacancy()
        &&& gkey.payload == S::spsc_payload_word()
        &&& gkey.link == S::spsc_link_word()
        &&& gkey.claim_history == S::spsc_claim_history()
        &&& gkey.same_item == S::spsc_same_item()
        &&& gkey.reader == self.reader_id
        &&& gkey.writer == self.writer_id
        &&& gkey.writer_meta == self.writer_meta_id
        &&& gkey.reader_meta == self.reader_meta_id
        &&& gkey.park_token == self.park_token_id
        &&& gkey.consumer_park == self.consumer_park_id
        &&& gkey.handoff_meta == self.handoff_meta_id
        &&& gkey.registry == Some(self.registry.id())
        &&& self.cursor_park.namespace() == cursor_park_namespace()
        &&& self.cursor_park.constant().head == core.head_counter().loc()
        &&& self.cursor_park.constant().tail_chunk == core.tail_chunk_loc()
        &&& self.cursor_park.constant().waiting_id == core.entry_cache_id()
        &&& self.cursor_park.constant().slots == core.ring_layout().slots()
        &&& self.cursor_park.constant().writer_meta == self.writer_meta_id
        &&& self.cursor_park.constant().ring_head_owner == self.ring@.constant().head_owner
        &&& self.cursor_park.constant().park_token == self.park_token_id
        &&& self.cursor_park.constant().first_marker == gkey.first_marker
        &&& self.cursor_park.constant().entry_ns == entry_marker_namespace()
        &&& self.consumer_park.namespace() == consumer_park_namespace()
        &&& self.consumer_park.constant().head == core.head_counter().loc()
        &&& self.consumer_park.constant().head_chunk == core.head_chunk_id()
        &&& self.consumer_park.constant().slots == core.ring_layout().slots()
        &&& self.consumer_park.constant().reader_meta == self.reader_meta_id
        &&& self.consumer_park.constant().ring_tail_owner == self.ring@.constant().tail_owner
        &&& self.consumer_park.constant().park_token == self.consumer_park_id
        &&& self.consumer_park.constant().entry_ns == entry_marker_namespace()
        &&& self.consumer_park.constant().registry == self.registry.id()
        &&& self.handoff.namespace() == handoff_table_namespace()
        &&& self.handoff.constant().meta_loc == self.handoff_meta_id
        &&& self.handoff.constant().entry_valid == growing_handoff_entry_valid::<T, S>(
            core.head_counter().loc(), core.ring_layout().slots(), entry_marker_namespace(),
        )
        &&& core.growing_recycler().ring_matches(self.ring@)
        &&& core.growing_recycler().max_spec() == self.max_pooled
        &&& self.ring@.constant().accepts
            == live_accepts::<T, S>(false, core.ring_layout().slots(), core.head_counter().loc())
        &&& self.ring@.constant().required_view == live_required_view::<T, S>()
        &&& self.ring@.namespace() == 1
        &&& (core.reader_enrolled(self.reader_id) || core.mc_reader_enrolled(self.reader_id))
        &&& (core.reader_enrolled(self.reader_id) ==> core.reader_parking_id().is_none())
        &&& core.writer_enrolled(self.writer_id)
        &&& core.role_fields().producer_flag().writer_head() == Some(core.head_counter().loc())
        &&& core.default_sentinel_namespaces()
    }
}

/// Ghost metadata identifying an attached bounded SPSC protocol without existentials.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct BoundedSpscMeta<T, S: SlotStorage<T>> {
    pub binding: FirstChunkBinding<T, S>,
    pub key: BoundedKey,
    pub reader: Loc,
    pub writer: Loc,
    pub initial: ThreadView,
}

/// Builds the complete growing SPSC protocol, initial reader, and writer state before role-flag creation.
#[allow(clippy::type_complexity, reason = "proof-only startup bundle")]
pub(in crate::queues::core) proof fn prepare_growing_protocol<T, S: SlotStorage<T>>(
    head_loc: CellId,
    tail_loc: CellId,
    epoch_loc: CellId,
    head_chunk_id: CellId,
    tail_chunk_loc: CellId,
    waiting_id: CellId,
    slots_len: usize,
    max_pooled: usize,
    pointer: *mut Chunk<T, S>,
    slot_values: Seq<S>,
    tracked initialization: <S as crate::queues::chunk::sealed::Sealed>::Initialization,
    tracked initial_chunk: InitialChunk<T, S>,
    tracked tickets: ProducerTickets,
    tracked head: HeadRight,
    tracked entry_cache: EntryCache,
    tracked words_seen: ViewSeen,
    tracked entry_right: EntryRight,
    tracked waiting: PointsTo<bool>,
    tracked recycler: RecyclerStart<T, S>,
    defer_writer: bool,
) -> (tracked out: (
    GrowingSpscProtocol<T, S>,
    PhysicalReader,
    Option<WriterState>,
    Option<ViewAt<WriterState>>,
    ViewSeen,
))
    requires
        2 <= slots_len <= usize::MAX,
        2 * (slots_len as int - 1) <= i64::MAX,
        pointer.addr() != 0,
        slot_values.len() == slots_len,
        S::slots_initialized(slot_values, initialization),
        initial_chunk.binds(head_chunk_id, tail_chunk_loc, pointer, slot_values),
        initial_chunk.entry_location() == entry_right.word().loc(),
        head.valid(), head.word().loc() == head_loc,
        head.positions()[head.tip()] == 0,
        sees_latest(head.word(), words_seen@, head.tip()),
        tickets.valid(), tickets.owns_tail(), !tickets.positions().bounded,
        tickets.positions().head == head_loc,
        tickets.tail_word().loc() == tail_loc,
        tickets.epoch_word().loc() == epoch_loc,
        tickets.positions().window == 2 * (slots_len as int - 1),
        tickets.positions().tail == 0,
        tickets.positions().epoch == 2 * (slots_len as int - 1),
        tickets.positions().pending.is_none(),
        tickets.visible(words_seen@),
        entry_cache.current_for(tickets),
        entry_cache.marker().is_none(),
        entry_cache.entered(head),
        entry_cache.start() == 0,
        entry_cache.floor() == Some(entry_cache.origin()),
        entry_cache.origin().position == 0,
        crate::queues::verus::bounded_reuse_view::covers_head_message(head, entry_cache.origin()),
        words_seen@.contains(entry_cache.origin().seen),
        entry_right.valid(),
        entry_right.owner() == Some(head_loc),
        entry_right.initial_entered(),
        entry_right.entry().is_none(),
        entry_right.start() == 0,
        entry_right.activation() == tickets.active(),
        words_seen@.contains(entry_right.reset_seen()),
        waiting.id() == waiting_id,
        *waiting.value() == false,
        recycler.0@.constant().accepts == live_accepts::<T, S>(false, slots_len, head_loc),
        recycler.0@.constant().required_view == live_required_view::<T, S>(),
        recycler.0@.namespace() == 1,
        recycler.0@.constant().head_owner == recycler.1.id(),
        recycler.0@.constant().tail_owner == recycler.2.id(),
        recycler.0@.constant().head_owner != recycler.0@.constant().tail_owner,
        recycler.1@.allocating && !recycler.2@.allocating,
        !recycler.1@.pending && !recycler.2@.pending,
        recycler.1@.view == recycler.3@ && recycler.2@.view == recycler.3@,
    ensures
        ({
            let (protocol, reader, writer_opt, parked_opt, cover) = out;
            let gkey = protocol.shared.growing_key();
            &&& !protocol.shared.is_bounded()
            &&& protocol.shared.namespace() == bounded_slot_namespace()
            &&& gkey.head == head_loc
            &&& gkey.tail == tail_loc
            &&& gkey.epoch == epoch_loc
            &&& gkey.slots == slots_len
            &&& protocol.slots == slots_len
            &&& protocol.max_pooled == max_pooled
            &&& gkey.vacancy == S::link_vacancy()
            &&& gkey.payload == S::spsc_payload_word()
            &&& gkey.link == S::spsc_link_word()
            &&& gkey.claim_history == S::spsc_claim_history()
            &&& gkey.same_item == S::spsc_same_item()
            &&& gkey.reader == reader.id()
            &&& protocol.reader_id == reader.id()
            &&& gkey.writer == protocol.writer_id
            &&& gkey.writer_meta == protocol.writer_meta_id
            &&& gkey.reader_meta == protocol.reader_meta_id
            &&& gkey.park_token == protocol.park_token_id
            &&& gkey.consumer_park == protocol.consumer_park_id
            &&& gkey.handoff_meta == protocol.handoff_meta_id
            &&& gkey.registry == Some(protocol.registry.id())
            &&& protocol.cursor_park.namespace() == cursor_park_namespace()
            &&& protocol.cursor_park.constant().head == head_loc
            &&& protocol.cursor_park.constant().tail_chunk == tail_chunk_loc
            &&& protocol.cursor_park.constant().waiting_id == waiting_id
            &&& protocol.cursor_park.constant().slots == slots_len
            &&& protocol.cursor_park.constant().writer_meta == protocol.writer_meta_id
            &&& protocol.cursor_park.constant().ring_head_owner == recycler.0@.constant().head_owner
            &&& protocol.cursor_park.constant().park_token == protocol.park_token_id
            &&& protocol.cursor_park.constant().first_marker == gkey.first_marker
            &&& protocol.cursor_park.constant().entry_ns == entry_marker_namespace()
            &&& protocol.consumer_park.namespace() == consumer_park_namespace()
            &&& protocol.consumer_park.constant().head == head_loc
            &&& protocol.consumer_park.constant().head_chunk == head_chunk_id
            &&& protocol.consumer_park.constant().slots == slots_len
            &&& protocol.consumer_park.constant().reader_meta == protocol.reader_meta_id
            &&& protocol.consumer_park.constant().ring_tail_owner == recycler.0@.constant().tail_owner
            &&& protocol.consumer_park.constant().park_token == protocol.consumer_park_id
            &&& protocol.consumer_park.constant().entry_ns == entry_marker_namespace()
            &&& protocol.consumer_park.constant().registry == protocol.registry.id()
            &&& protocol.handoff.namespace() == handoff_table_namespace()
            &&& protocol.handoff.constant().meta_loc == protocol.handoff_meta_id
            &&& protocol.handoff.constant().entry_valid == growing_handoff_entry_valid::<T, S>(
                head_loc, slots_len, entry_marker_namespace(),
            )
            &&& protocol.ring == recycler.0
            &&& !reader@.parked
            &&& reader@.at_published_head()
            &&& reader@.published == 0
            &&& !reader@.front_parked
            &&& cover@.contains(reader@.seen)
            &&& writer_opt.is_some() == !defer_writer
            &&& parked_opt.is_some() == defer_writer
            &&& writer_opt matches Some(ws) ==> {
                &&& ws.valid()
                &&& ws.head() == head_loc
                &&& ws.writer().id() == protocol.writer_id
                &&& ws.writer()@.end == 0
                &&& ws.cursor_park() matches Some(tok) && tok.id() == protocol.park_token_id && tok@.is_some()
                &&& cover@.contains(ws.required_view())
            }
            &&& parked_opt matches Some(pw) ==> {
                &&& pw.value().valid()
                &&& pw.value().head() == head_loc
                &&& pw.value().writer().id() == protocol.writer_id
                &&& pw.value().cursor_park() matches Some(tok) && tok.id() == protocol.park_token_id && tok@.is_some()
                &&& pw.thread_view().contains(pw.value().required_view())
                &&& cover@.contains(pw.thread_view())
            }
        }),
{
    S::spsc_word_axioms(slot_values);
    S::initial_vacancies(slot_values, initialization);
    let tracked (
        lease, lease_seen, head_chunk, tail_word, tail_view, Ghost(tail_stamp),
        next_word, next_view, Ghost(next_stamp),
    ) = initial_chunk.into_cursors(head_chunk_id, tail_chunk_loc, pointer, slot_values);
    lease.binds_pointer(pointer);
    let tracked (ring, take, give, ring_seen) = recycler;
    let tracked base = words_seen.join(lease_seen).join(tail_view).join(next_view).join(ring_seen);
    let tracked (vacancies, points, Ghost(empties), init_seen) =
        S::spsc_life_parts(slot_values, initialization, base);
    // All initial observations are contained in `init_seen`.
    ThreadView::contains_trans(init_seen@, base@, words_seen@);
    ThreadView::contains_trans(init_seen@, words_seen@, entry_cache.origin().seen);
    ThreadView::contains_trans(init_seen@, words_seen@, entry_right.reset_seen());
    ThreadView::contains_trans(init_seen@, base@, lease_seen@);
    ThreadView::contains_trans(init_seen@, lease_seen@, lease.initialized_at());
    ThreadView::contains_trans(init_seen@, base@, tail_view@);
    ThreadView::contains_trans(init_seen@, base@, next_view@);
    ThreadView::contains_trans(init_seen@, base@, ring_seen@);
    head.word().get_timestamp_monotonic(init_seen@, words_seen@);
    tickets.visible_later(words_seen@, init_seen@);
    tail_word.get_timestamp_monotonic(init_seen@, tail_view@);
    next_word.get_timestamp_monotonic(init_seen@, next_view@);
    assert(tail_word.hist().is_max_timestamp(tail_stamp));
    assert(next_word.hist().is_max_timestamp(next_stamp));
    entry_right.word().get_timestamp_monotonic(init_seen@, entry_right.reset_seen());

    let ghost first_marker = entry_right.activation();
    let tracked (marker_inv, active_claim, entry_seen, entry_bound) =
        register_bound(entry_right, init_seen@, head_loc, entry_marker_namespace());
    let tracked marker_shared = Shared::new(marker_inv);
    let tracked marker_consumer = marker_shared.clone();

    let tracked mut full_share = Frac::new(lease);
    let ghost share_id = full_share.id();
    let tracked prod_share = full_share.split();
    let tracked cons_share = full_share;

    let ghost marker_claim = marker_shared@.constant().claim;
    let tracked (park_auth, park_token_init) =
        GhostVarAuth::<Option<(ThreadView, EntryCache)>>::new(None);
    let ghost park_token_id = park_auth.id();
    let ghost cells = physical_cells(slot_values, |s: S| s.link_location());
    let tracked (
        Ghost(gkey), parts, mut reader, writer, wmeta, rmeta, registry, ticket_inst,
        handoff_meta_auth, cons_park_auth,
    ) = prepare_growing_spsc::<S::Record, S::Vacancy, S::MarkerWord>(
        head_loc, tail_loc, epoch_loc, slots_len,
        S::link_vacancy(), S::spsc_payload_word(), S::spsc_link_word(),
        S::spsc_claim_history(), S::spsc_same_item(),
        cells, init_seen@, S::spsc_vacant(slot_values), S::spsc_records(slot_values),
        S::spsc_link_records(slot_values),
        vacancies, points, empties, head, tickets, entry_cache.origin(), init_seen@, entry_bound,
        park_token_id, share_id, marker_claim,
    );
    let tracked cons_ticket_inst = ticket_inst.clone();

    let tracked cursor = ProducerCursor::<T, S> {
        share: prod_share,
        tail_word,
        tail_stamp,
        next_word,
        next_stamp,
        waiting,
        marker: marker_shared,
        active: active_claim,
        wmeta,
        instance: ticket_inst,
        take,
        seen: init_seen@,
    };
    let tracked (cursor_park, park_token, after_park) = new_cursor_park_with_token(
        head_loc, tail_chunk_loc, waiting_id, slots_len, gkey.writer_meta,
        ring@.constant().head_owner, first_marker, entry_marker_namespace(), entry_cache,
        park_auth, park_token_init, cursor, init_seen,
    );

    let ghost handoff_meta_id = handoff_meta_auth.id();
    let tracked handoff = make_empty_handoff_table::<
        ChunkLease<T, S>,
        LinkPublicationParts<Chunk<T, S>, S::MarkerWord>,
        GrowingHandoffExtra<T, S>,
        S::Record,
        S::Vacancy,
        S::MarkerWord,
    >(
        handoff_meta_auth,
        growing_handoff_entry_valid::<T, S>(head_loc, slots_len, entry_marker_namespace()),
        handoff_table_namespace(),
    );

    let tracked consumer_cursor = ConsumerCursor::<T, S> {
        head_chunk,
        share: cons_share,
        marker: marker_consumer,
        entry_seen,
        rmeta,
        instance: cons_ticket_inst,
        give,
        seen: init_seen@,
    };
    let ghost consumer_park_id = cons_park_auth.id();
    let tracked (consumer_park, parked_parts, after_cons) = new_consumer_park_with_parts(
        head_loc, head_chunk_id, slots_len, gkey.reader_meta,
        ring@.constant().tail_owner, entry_marker_namespace(), registry.id(),
        gkey, parts, &mut reader, cons_park_auth, consumer_cursor, after_park,
    );
    let tracked shared = PhysicalInvariant::new_growing(gkey, parked_parts, bounded_slot_namespace());

    let ghost reader_id = reader.id();
    let ghost writer_id = writer.id();
    let ghost writer_meta_id = gkey.writer_meta;
    let ghost reader_meta_id = gkey.reader_meta;
    let tracked writer_state = WriterState::new_with_cursor(writer, entry_cache, init_seen@, park_token);
    ThreadView::contains_trans(after_cons@, after_park@, init_seen@);
    let tracked (writer_opt, parked_opt, cover) = if defer_writer {
        let tracked req_seen = after_cons.weaken(init_seen@).join(after_cons.weaken(after_park@));
        let tracked covering_in = after_cons.join(req_seen);
        let tracked (parked, cover) = ViewAt::new_incl(writer_state, covering_in);
        ThreadView::contains_trans(cover@, covering_in@, after_cons@);
        ThreadView::contains_trans(cover@, after_cons@, init_seen@);
        ThreadView::contains_trans(cover@, covering_in@, req_seen@);
        assert(init_seen@.join(init_seen@) =~= init_seen@);
        assert(req_seen@ =~= writer_state.required_view());
        (None, Some(parked), cover)
    } else {
        let tracked req_seen = after_cons.weaken(init_seen@).join(after_cons.weaken(after_park@));
        let tracked cover = after_cons.join(req_seen);
        ThreadView::contains_trans(cover@, after_cons@, init_seen@);
        assert(init_seen@.join(init_seen@) =~= init_seen@);
        assert(req_seen@ =~= writer_state.required_view());
        (Some(writer_state), None, cover)
    };

    let tracked protocol = GrowingSpscProtocol {
        shared,
        registry,
        cursor_park,
        consumer_park,
        handoff,
        ring,
        slots: slots_len,
        max_pooled,
        reader_id,
        writer_id,
        writer_meta_id,
        reader_meta_id,
        park_token_id,
        consumer_park_id,
        handoff_meta_id,
        initial_view: init_seen@,
    };
    (protocol, reader, writer_opt, parked_opt, cover)
}

impl<T, S: SlotStorage<T>> Core<T, S> {
        pub(in crate::queues) open spec fn growing_spsc_attached(&self) -> bool {
        self.growing_protocol_opt() matches Some(proto) && proto.matches_core(self)
    }

        pub(in crate::queues) open spec fn growing_spsc_ready(&self, max: usize) -> bool {
        self.growing_protocol_opt() matches Some(proto)
            && proto.matches_core(self)
            && proto.max_pooled == max
    }

        pub(in crate::queues) open spec fn bounded_spsc_attached(&self) -> bool {
        self.bounded_meta_opt() matches Some(meta) && {
            &&& !self.without_bounded_protocol()
            &&& self.configuration().bounded_mode()
            &&& self.configuration().valid_credit_window()
            &&& self.configuration().credit_window() as int == 2 * meta.key.capacity as int
            &&& self.bounded_capacity() == Some(meta.key.capacity as u64)
            &&& 0 < meta.key.capacity < meta.key.cells.len()
            &&& meta.key.matches_core(self)
            &&& meta.binding.slot_values().len() == self.ring_layout().slots()
            &&& self.retains_first_chunk(meta.binding.pointer(), meta.binding.slot_values())
            &&& self.initial_allocation_view() matches Some(alloc_seen) && meta.initial.contains(alloc_seen)
            &&& S::bounded_slots_match(
                self.bounded_state(), meta.binding.slot_values(), meta.key,
                bounded_slot_namespace(), meta.reader, meta.writer, meta.initial,
            )
            &&& (self.reader_enrolled(meta.reader) || self.mc_reader_enrolled(meta.reader))
            &&& (self.reader_enrolled(meta.reader) ==> self.reader_parking_id() == S::parking_id(self.bounded_state()))
            &&& self.writer_enrolled(meta.writer)
            &&& self.role_fields().producer_flag().writer_head() == Some(self.head_counter().loc())
            &&& self.default_sentinel_namespaces()
        }
    }

    /// True when this Core carries an active single-role SPSC protocol (bounded or growing).
        pub(in crate::queues) open spec fn spsc_attached(&self) -> bool {
        if self.configuration().bounded_mode() {
            self.bounded_spsc_attached()
        } else {
            self.growing_spsc_attached()
        }
    }

    pub(in crate::queues) open spec fn spsc_reader_id(&self) -> Loc
        recommends self.spsc_attached(),
    {
        if self.configuration().bounded_mode() {
            self.bounded_meta_opt().unwrap().reader
        } else {
            self.growing_protocol_opt().unwrap().reader_id
        }
    }

    pub(in crate::queues) open spec fn spsc_writer_id(&self) -> Loc
        recommends self.spsc_attached(),
    {
        if self.configuration().bounded_mode() {
            self.bounded_meta_opt().unwrap().writer
        } else {
            self.growing_protocol_opt().unwrap().writer_id
        }
    }

        pub(in crate::queues) open spec fn spsc_registry_id(&self) -> vstd::tokens::InstanceId
        recommends self.spsc_attached(),
    {
        if self.configuration().bounded_mode() {
            S::protocol_registry(self.bounded_state())
        } else {
            self.growing_protocol_opt().unwrap().registry.id()
        }
    }

        pub(in crate::queues) open spec fn spsc_writer_matches(&self, state: WriterState) -> bool {
        &&& self.spsc_attached()
        &&& state.valid()
        &&& state.writer().id() == self.spsc_writer_id()
        &&& state.head() == self.head_counter().loc()
        &&& if self.configuration().bounded_mode() {
            let meta = self.bounded_meta_opt().unwrap();
            &&& state.startup() == meta.initial
            &&& state.cursor_park().is_none()
            &&& state.writer()@.tickets.positions().bounded
            &&& state.writer()@.tickets.positions().window == 2 * meta.key.capacity as int
            &&& state.writer()@.tickets.positions().epoch == state.writer()@.floor.position + 2 * meta.key.capacity as int
            &&& state.writer()@.tickets.tail_word().loc() == self.tail_counter().loc()
            &&& state.writer()@.tickets.epoch_word().loc() == self.epoch_counter().loc()
            &&& state.entry().floor().is_some()
        } else {
            let proto = self.growing_protocol_opt().unwrap();
            &&& state.cursor_park() matches Some(tok) && tok.id() == proto.park_token_id && tok@.is_some()
            &&& !state.writer()@.tickets.positions().bounded
            &&& state.writer()@.tickets.positions().window == 2 * (self.ring_layout().slots() as int - 1)
            &&& state.writer()@.tickets.tail_word().loc() == self.tail_counter().loc()
            &&& state.writer()@.tickets.epoch_word().loc() == self.epoch_counter().loc()
        }
    }

    /// Borrows the unified `SpscShared` invariant and `SpscRegistry` for either bounded or growing SPSC.
        pub(in crate::queues) proof fn borrow_spsc_invariant<'a>(
        tracked &'a self,
    ) -> (tracked out: (&'a SpscShared<S>, &'a SpscRegistry))
        requires self.spsc_attached(),
        ensures
            out.0.is_bounded() == self.configuration().bounded_mode(),
            out.0.namespace() == bounded_slot_namespace(),
            out.0.spsc_key().head() == self.head_counter().loc(),
            out.0.spsc_key().tail() == self.tail_counter().loc(),
            out.0.spsc_key().epoch() == self.epoch_counter().loc(),
            out.0.spsc_key().writer() == self.spsc_writer_id(),
            out.0.spsc_key().reader() == self.spsc_reader_id(),
            out.0.spsc_key().slots() == self.ring_layout().slots() as int,
            out.0.spsc_key().registry() == Some(out.1.id()),
            out.1.id() == self.spsc_registry_id(),
            self.configuration().bounded_mode() ==> {
                let meta = self.bounded_meta_opt().unwrap();
                &&& out.0.constant().window == meta.key
                &&& out.0.constant().initial == meta.initial
                &&& out.0.constant().vacancy == S::link_vacancy()
                &&& out.0.constant().payload == S::spsc_payload_word()
                &&& out.0.constant().claim_history == S::spsc_claim_history()
                &&& out.0.constant().same_item == S::spsc_same_item()
                &&& S::spsc_bounded_key_typed(out.0.constant(), meta.binding.slot_values())
            },
            !self.configuration().bounded_mode() ==> {
                let proto = self.growing_protocol_opt().unwrap();
                &&& *out.0 == proto.shared
                &&& *out.1 == proto.registry
            },
    {
        self.expose_bounded_meta();
        self.expose_growing_protocol();
        if self.configuration().bounded_mode() {
            let ghost meta = self.bounded_meta@.unwrap();
            let tracked bp = self.borrow_bounded_state();
            let tracked (shared, registry, _) = S::borrow_bounded_spsc(
                bp, meta.binding.slot_values(), meta.key, bounded_slot_namespace(),
                meta.reader, meta.writer, meta.initial,
            );
            (shared, registry)
        } else {
            let tracked gp = self.growing_protocol.borrow().tracked_borrow();
            (&gp.shared, &gp.registry)
        }
    }

    /// Borrows the bounded SPSC shared invariant, registry, and namespace-24 front-parking invariant.
    pub(in crate::queues) proof fn borrow_bounded_spsc_with_park<'a>(
        tracked &'a self,
    ) -> (tracked out: (
        &'a SpscShared<S>,
        &'a SpscRegistry,
        &'a crate::queues::verus::spsc_front_park::BoundedFrontPark<
            <S as crate::queues::chunk::front_selection::FrontWord>::FrontReadable,
            S::Record,
            S::MarkerWord,
        >,
    ))
        requires self.bounded_spsc_attached(),
        ensures
            ({
                let meta = self.bounded_meta_opt().unwrap();
                &&& out.0.is_bounded()
                &&& out.0.namespace() == bounded_slot_namespace()
                &&& out.0.constant().window == meta.key
                &&& out.0.constant().reader == meta.reader
                &&& out.0.constant().writer == meta.writer
                &&& out.0.constant().initial == meta.initial
                &&& out.0.constant().vacancy == S::link_vacancy()
                &&& out.0.constant().payload == S::spsc_payload_word()
                &&& out.0.constant().claim_history == S::spsc_claim_history()
                &&& out.0.constant().same_item == S::spsc_same_item()
                &&& out.0.constant().registry == Some(out.1.id())
                &&& out.1.id() == self.spsc_registry_id()
                &&& S::spsc_bounded_key_typed(out.0.constant(), meta.binding.slot_values())
                &&& out.2.namespace() == crate::queues::verus::spsc_front_park::spsc_front_park_namespace()
                &&& out.2.constant().park_token == out.0.constant().front_park
                &&& out.2.constant().entry_valid == (|fc: crate::queues::consumer_reader::FrontClaim,
                    pv: ThreadView,
                    entry: crate::queues::verus::spsc_front_park::ParkedFrontEntry<
                        <S as crate::queues::chunk::front_selection::FrontWord>::FrontReadable,
                        S::Record,
                        S::MarkerWord,
                    >| S::spsc_parked_front_valid(meta.binding.slot_values(), out.1.id(), fc, pv, entry))
            }),
    {
        self.expose_bounded_meta();
        let ghost meta = self.bounded_meta@.unwrap();
        let tracked bp = self.borrow_bounded_state();
        S::borrow_bounded_spsc(
            bp, meta.binding.slot_values(), meta.key, bounded_slot_namespace(),
            meta.reader, meta.writer, meta.initial,
        )
    }

    /// Borrows the growing SPSC protocol on an attached unbounded Core.
        pub(in crate::queues) proof fn borrow_growing_protocol<'a>(
        tracked &'a self,
    ) -> (tracked proto: &'a GrowingSpscProtocol<T, S>)
        requires self.growing_spsc_attached(),
        ensures *proto == self.growing_protocol_opt().unwrap(), proto.matches_core(self),
    {
        self.expose_growing_protocol();
        self.growing_protocol.borrow().tracked_borrow()
    }

    /// Authenticates an enrolled writer against the shared SPSC invariant to recover full writer invariants.
    pub(in crate::queues) proof fn authenticate_spsc_writer(
        tracked &self,
        tracked state: &WriterState,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.spsc_attached(),
            state.valid(),
            state.writer().id() == self.spsc_writer_id(),
            state.head() == self.head_counter().loc(),
        ensures
            self.spsc_writer_matches(*state),
        opens_invariants [bounded_slot_namespace()]
    {
        self.authenticate_writer_and_claim(state, None, credit);
    }

    /// Read the writer and the registry's next unissued ticket from the same invariant.
    pub(in crate::queues) proof fn authenticate_writer_and_claim(
        tracked &self,
        tracked state: &WriterState,
        tracked claim: Option<&crate::queues::chunk::spsc_ops_types::SpscRetained<S>>,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.spsc_attached(),
            claim matches Some(c) ==> c.registry() == self.spsc_registry_id(),
            state.valid(),
            state.writer().id() == self.spsc_writer_id(),
            state.head() == self.head_counter().loc(),
        ensures
            self.spsc_writer_matches(*state),
            claim matches Some(c) ==> 0 <= c.record().ticket < state.writer()@.end,
        opens_invariants [bounded_slot_namespace()]
    {
        let tracked (shared, registry) = self.borrow_spsc_invariant();
        let tracked writer = state.borrow_writer();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if self.configuration().bounded_mode() {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                crate::queues::verus::bounded_physical::live::live_parts_valid(shared.constant(), *live);
                crate::queues::verus::bounded_physical::physical_parts_valid(shared.constant(), live.0);
                crate::queues::verus::bounded_spsc::Window::packed_tickets(live.0.0);
                live.1.0.agree(writer);
                if let Some(c) = claim {
                    c.precedes(registry, &live.1.1.1.0, writer@.end);
                }
            } else {
                let tracked tuple = crate::queues::verus::growing_spsc::spsc_borrow_growing(&spsc, shared.spsc_key());
                crate::queues::verus::growing_spsc::GrowingSpscParts::<S::Record, S::Vacancy, S::MarkerWord>::packed_fields(*tuple);
                tuple.1.1.1.0.1.agree(writer);
                if let Some(c) = claim {
                    c.precedes(registry, &tuple.1.1.1.1.1.1.0.0, writer@.end);
                }
            }
        });
    }

    /// Authenticates an unparked growing cursor against the shared SPSC invariant.
        pub(in crate::queues) proof fn authenticate_growing_cursor(
        tracked &self,
        tracked writer: &crate::queues::verus::bounded_physical::live::PhysicalWriter,
        tracked wmeta: &SpscWriterToken<S>,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.growing_spsc_attached(),
            writer.id() == self.growing_protocol_opt().unwrap().writer_id,
            wmeta.id() == self.growing_protocol_opt().unwrap().writer_meta_id,
        ensures
            ({
                let proto = self.growing_protocol_opt().unwrap();
                let gkey = proto.shared.growing_key();
                let w = writer@;
                let wm = wmeta@;
                &&& w.tickets.positions().first == gkey.first_marker
                &&& !wm.growing ==> w.tickets.positions().pending.is_none()
                &&& w.seen.contains(wm.life_key.initial)
                &&& 2 * wm.life_key.first <= w.tickets.positions().tail
                &&& w.tickets.positions().tail <= w.tickets.positions().epoch
                &&& (wm.generation == 0 ==> wm.entered)
                &&& (wm.entered ==> w.tickets.positions().epoch == w.floor.position + gkey.window_size()
                    && 2 * wm.life_key.first <= w.floor.position)
                &&& (!wm.entered && !wm.growing ==> w.tickets.positions().epoch == 2 * wm.life_key.first + gkey.window_size()
                    && w.floor.position <= 2 * wm.life_key.first)
            }),
        opens_invariants [bounded_slot_namespace()]
    {
        let tracked proto = self.borrow_growing_protocol();
        open_atomic_invariant_in_proof!(credit => proto.shared.objective().inner() => spsc => {
            let tracked tuple = crate::queues::verus::growing_spsc::spsc_borrow_growing(&spsc, proto.shared.spsc_key());
            crate::queues::verus::growing_spsc::GrowingSpscParts::<S::Record, S::Vacancy, S::MarkerWord>::packed_fields(*tuple);
            tuple.1.1.1.0.1.agree(writer);
            tuple.1.1.1.1.0.0.agree(wmeta);
        });
    }

    /// Restores the bound on the two positions from their common window.
    pub(in crate::queues) proof fn bounded_spsc_window(
        tracked &self,
        tracked state: &WriterState,
        tracked reader: &PhysicalReader,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.spsc_attached(),
            self.bounded_capacity().is_some(),
            state.writer().id() == self.spsc_writer_id(),
            reader.id() == self.spsc_reader_id(),
        ensures
            reader@.published <= state.writer()@.end
                <= reader@.published + self.bounded_capacity().unwrap() as int,
            state.writer()@.floor.position <= 2 * reader@.published,
        opens_invariants [bounded_slot_namespace()]
    {
        let tracked (shared, _) = self.borrow_spsc_invariant();
        let tracked writer = state.borrow_writer();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
            crate::queues::verus::bounded_physical::live::live_parts_valid(shared.constant(), *live);
            crate::queues::verus::bounded_physical::physical_parts_valid(shared.constant(), live.0);
            crate::queues::verus::bounded_spsc::Window::packed_tickets(live.0.0);
            live.1.0.agree(writer);
            live.0.1.1.1.0.0.agree(reader);
        });
    }

    /// A transfer can call its sink only after claiming a ticket below the borrowed writer.
    pub(in crate::queues) proof fn claimed_before_writer(
        tracked &self,
        tracked state: &WriterState,
        tracked reader: &PhysicalReader,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.spsc_attached(),
            state.valid(),
            state.writer().id() == self.spsc_writer_id(),
            reader.id() == self.spsc_reader_id(),
            reader@.claimed(),
        ensures
            reader@.ticket <= state.writer()@.end,
        opens_invariants [bounded_slot_namespace()]
    {
        let tracked (shared, _) = self.borrow_spsc_invariant();
        let tracked writer = state.borrow_writer();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if self.configuration().bounded_mode() {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                crate::queues::verus::bounded_physical::live::live_parts_valid(shared.constant(), *live);
                crate::queues::verus::bounded_physical::physical_parts_valid(shared.constant(), live.0);
                crate::queues::verus::bounded_spsc::Window::packed_tickets(live.0.0);
                live.1.0.agree(writer);
                live.0.1.1.1.0.0.agree(reader);
            } else {
                let tracked tuple = crate::queues::verus::growing_spsc::spsc_borrow_growing(&spsc, shared.spsc_key());
                crate::queues::verus::growing_spsc::GrowingSpscParts::<S::Record, S::Vacancy, S::MarkerWord>::packed_fields(*tuple);
                tuple.1.1.1.0.1.agree(writer);
                tuple.1.1.1.0.0.agree(reader);
                crate::queues::verus::growing_spsc::claimed_before_writer(
                    shared.growing_key(),
                    crate::queues::verus::growing_spsc::GrowingSpscParts::from_parts(*tuple),
                );
            }
        });
    }

    /// Authenticates an enrolled SPSC consumer reader against the shared invariant.
    pub(in crate::queues) proof fn authenticate_spsc_reader(
        tracked &self,
        tracked reader: &PhysicalReader,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.spsc_attached(),
            reader.id() == self.spsc_reader_id(),
            !reader@.parked,
        ensures
            0 <= reader@.published,
            reader@.published <= crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket(*reader),
            self.configuration().bounded_mode() ==> {
                let meta = self.bounded_meta_opt().unwrap();
                &&& reader@.seen.contains(meta.initial)
                &&& (reader@.claimed() ==> !reader@.republished && !reader@.taken)
                &&& (reader@.front_parked ==> reader@.at_published_head())
            },
            !self.configuration().bounded_mode() ==> {
                &&& (!reader@.loaned() ==> reader@.at_published_head())
                &&& (reader@.claimed() ==> !reader@.republished && !reader@.taken)
            },
        opens_invariants [bounded_slot_namespace()]
    {
        let tracked (shared, _) = self.borrow_spsc_invariant();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if self.configuration().bounded_mode() {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                crate::queues::verus::bounded_physical::live::live_parts_valid(shared.constant(), *live);
                crate::queues::verus::bounded_physical::physical_parts_valid(shared.constant(), live.0);
                crate::queues::verus::bounded_spsc::Window::packed_tickets(live.0.0);
                live.0.1.1.1.0.0.agree(reader);
            } else {
                let tracked tuple = crate::queues::verus::growing_spsc::spsc_borrow_growing(&spsc, shared.spsc_key());
                crate::queues::verus::growing_spsc::GrowingSpscParts::<S::Record, S::Vacancy, S::MarkerWord>::packed_fields(*tuple);
                tuple.1.1.1.0.0.agree(reader);
            }
        });
    }

    /// Unparks an idle SPSC consumer into an active `SpscActiveFront` (growing cursor, bounded ns-24
    /// parked front, or legacy `ParkingReceipt`) in pure proof mode with zero runtime instructions.
    pub(in crate::queues) proof fn unpark_spsc_consumer(
        tracked &self,
        tracked reader: &mut PhysicalReader,
        tracked receipt: Option<crate::queues::chunk::compact_payload::ParkingReceipt>,
        tracked view: ViewSeen,
        tracked auth_credit: OpenInvariantCredit,
        tracked auth2_credit: OpenInvariantCredit,
        tracked park_credit: OpenInvariantCredit,
        tracked shared_credit: OpenInvariantCredit,
    ) -> (tracked out: (
        super::SpscActiveFront<T, S>,
        Option<crate::queues::chunk::compact_payload::ParkingReceipt>,
    ))
        requires
            self.spsc_attached(),
            old(reader).id() == self.spsc_reader_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.taken,
            old(reader)@.at_published_head()
                || (self.configuration().bounded_mode()
                    && match receipt {
                        Some(r) => r.mark().is_some()
                            && Some(r.id()) == S::parking_id(self.bounded_state())
                            && r.matches_reader(*old(reader), self.role_fields().consumer_flag().id()),
                        None => false,
                    }),
            match receipt {
                Some(r) => r.mark().is_some() ==> (
                    self.configuration().bounded_mode()
                    && Some(r.id()) == S::parking_id(self.bounded_state())
                    && r.matches_reader(*old(reader), self.role_fields().consumer_flag().id())
                ),
                None => true,
            },
            view@.contains(old(reader)@.seen),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.published == crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket(*final(reader)),
            super::spsc_consumer_active(self, out.0.cursor, out.0.held, *final(reader), view@, false),
            out.0.held.is_some() == (old(reader)@.front_parked
                || (receipt matches Some(r) && r.mark().is_some())),
            (out.0.held.is_some() || final(reader)@.republished)
                == (old(reader)@.front_parked
                    || (receipt matches Some(r) && r.mark().is_some())
                    || old(reader)@.republished),
            out.1.is_some() == receipt.is_some(),
            out.1 matches Some(r) ==> {
                &&& r.id() == receipt.unwrap().id()
                &&& r.mark().is_none()
            },
        opens_invariants any
    {
        self.authenticate_spsc_reader(reader, auth_credit);
        if self.configuration().bounded_mode() {
            self.expose_bounded_meta();
            let ghost meta = self.bounded_meta_opt().unwrap();
            let ghost slots = meta.binding.slot_values();
            let ghost alloc_seen = self.initial_allocation_view().unwrap();
            ThreadView::contains_trans(view@, reader@.seen, meta.initial);
            ThreadView::contains_trans(view@, meta.initial, alloc_seen);
            if reader@.front_parked {
                let tracked (shared, registry, park) = self.borrow_bounded_spsc_with_park();
                let tracked entry = crate::queues::verus::spsc_front_park::unpark_bounded_front(
                    park, shared, reader, view, park_credit, shared_credit,
                );
                let ghost pv = choose |pv: ThreadView| #[trigger] view@.contains(pv)
                    && (park.constant().entry_valid)(reader@.claim.unwrap(), pv, entry);
                S::spsc_parked_front_valid_later(
                    slots, registry.id(), reader@.claim.unwrap(), pv, view@, entry,
                );
                self.authenticate_spsc_reader(reader, auth2_credit);
                assert(reader@.claimed() && !reader@.republished && !reader@.taken);
                (super::SpscActiveFront {
                    cursor: None,
                    held: Some(crate::queues::chunk::spsc_ops_types::SpscHeldFront {
                        phantom: core::marker::PhantomData,
                        front: entry,
                        word_loan: None,
                    }),
                }, receipt)
            } else if receipt.is_some() && receipt.unwrap().mark().is_some() {
                let tracked proto = self.borrow_bounded_state();
                let tracked mut r = receipt.tracked_unwrap();
                let tracked hf = S::resume_legacy_parking_spsc(
                    proto, self.role_fields().consumer_flag().id(), park_credit, reader, &mut r,
                    view, slots, meta.key, bounded_slot_namespace(), meta.writer, meta.initial,
                );
                (super::SpscActiveFront {
                    cursor: None,
                    held: Some(hf),
                }, Some(r))
            } else {
                (super::SpscActiveFront {
                    cursor: None,
                    held: None,
                }, receipt)
            }
        } else {
            let tracked proto = self.borrow_growing_protocol();
            let tracked (cursor, front_opt) = consumer_cursor::unpark_consumer_cursor(
                &proto.consumer_park, &proto.shared, reader, view, park_credit, shared_credit,
            );
            let tracked held = if front_opt.is_some() {
                Some(crate::queues::chunk::spsc_ops_types::SpscHeldFront {
                    phantom: core::marker::PhantomData,
                    front: front_opt.tracked_unwrap(),
                    word_loan: None,
                })
            } else {
                None
            };
            if reader@.claimed() {
                self.authenticate_spsc_reader(reader, auth2_credit);
            }
            (super::SpscActiveFront {
                cursor: Some(cursor),
                held,
            }, receipt)
        }
    }

    /// Restores any lent front word on an active SPSC front without runtime instructions.
    pub(in crate::queues) proof fn restore_active_word_loan(
        tracked &self,
        tracked active: &mut super::SpscActiveFront<T, S>,
        tracked reader: &mut PhysicalReader,
        view: ThreadView,
        tracked credit: OpenInvariantCredit,
    )
        requires
            super::spsc_consumer_active(
                self, old(active).cursor, old(active).held, *old(reader), view,
                old(active).held matches Some(hf) && hf.word_loan.is_some(),
            ),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.claim == old(reader)@.claim,
            final(reader)@.seen == old(reader)@.seen,
            final(reader)@.parked == old(reader)@.parked,
            final(reader)@.taken == old(reader)@.taken,
            final(reader)@.republished == old(reader)@.republished,
            final(reader)@.front_parked == old(reader)@.front_parked,
            final(active).cursor == old(active).cursor,
            final(active).held.is_some() == old(active).held.is_some(),
            old(active).held matches Some(hf) ==> (
                final(active).held matches Some(nhf)
                && nhf.front == hf.front
                && nhf.word_loan.is_none()
            ),
            super::spsc_consumer_active(
                self, final(active).cursor, final(active).held, *final(reader), view, false,
            ),
            self.configuration().bounded_mode() ==> !final(reader)@.loaned(),
            !self.configuration().bounded_mode() ==> (
                final(reader)@.loan_floor matches Some((tag, _)) && tag == 0
            ),
        opens_invariants [bounded_slot_namespace()]
    {
        if active.held.is_some() {
            let tracked (shared, registry) = self.borrow_spsc_invariant();
            let tracked mut hf = active.held.tracked_take();
            let ghost slots = super::spsc_active_slots(self, active.cursor);
            S::spsc_parked_front_claim_facts(
                slots, registry.id(), reader@.claim.unwrap(), view, hf.front,
            );
            if self.configuration().bounded_mode() {
                S::restore_held_word_spsc(shared, reader, None, None, &mut hf, credit);
            } else {
                let tracked c = active.cursor.tracked_borrow();
                S::restore_held_word_spsc(
                    shared, reader, Some(&c.rmeta), Some(c.instance.clone()), &mut hf, credit,
                );
            }
            active.held = Some(hf);
        }
    }

    /// Parks an active SPSC consumer (and any held peeked front) back into namespace 24 so the
    /// reader returns to `at_published_head()` before releasing the consumer role flag.
    pub(in crate::queues) proof fn park_spsc_consumer(
        tracked &self,
        tracked mut active: super::SpscActiveFront<T, S>,
        tracked reader: &mut PhysicalReader,
        tracked view: &mut ViewSeen,
        tracked restore_credit: OpenInvariantCredit,
        tracked park_credit: OpenInvariantCredit,
        tracked shared_credit: OpenInvariantCredit,
    )
        requires
            super::spsc_consumer_active(
                self, active.cursor, active.held, *old(reader), old(view)@,
                active.held matches Some(hf) && hf.word_loan.is_some(),
            ),
            old(reader)@.published == crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket(*old(reader)),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.at_published_head(),
            !final(reader)@.parked,
            final(reader)@.front_parked == active.held.is_some(),
            final(reader)@.republished == old(reader)@.republished,
            final(view)@.contains(old(view)@),
            final(view)@.contains(final(reader)@.seen),
        opens_invariants any
    {
        self.restore_active_word_loan(&mut active, reader, view@, restore_credit);
        let tracked super::SpscActiveFront { cursor, held, .. } = active;
        if self.configuration().bounded_mode() {
            if held.is_some() {
                let tracked hf = held.tracked_unwrap();
                let tracked (shared, registry, park) = self.borrow_bounded_spsc_with_park();
                let ghost slots = self.bounded_meta_opt().unwrap().binding.slot_values();
                let ghost before_v = view@;
                assert forall |v: ThreadView| #[trigger] v.contains(before_v) implies
                    (park.constant().entry_valid)(reader@.claim.unwrap(), v, hf.front)
                by {
                    S::spsc_parked_front_valid_later(
                        slots, registry.id(), reader@.claim.unwrap(), before_v, v, hf.front,
                    );
                };
                crate::queues::verus::spsc_front_park::park_bounded_front(
                    park, shared, reader, hf.front, view, park_credit, shared_credit,
                );
            }
        } else {
            let tracked proto = self.borrow_growing_protocol();
            let tracked c = cursor.tracked_unwrap();
            let tracked front_opt = if held.is_some() {
                Some(held.tracked_unwrap().front)
            } else {
                None
            };
            consumer_cursor::park_consumer_cursor(
                &proto.consumer_park, &proto.shared, reader, c, front_opt, view,
                park_credit, shared_credit,
            );
        }
    }
}

} // verus!
