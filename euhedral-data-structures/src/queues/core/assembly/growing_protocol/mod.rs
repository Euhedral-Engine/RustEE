// verus: proven
//! Persistent growing SPSC protocol state attached to Core before sharing.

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
use crate::queues::chunk::successor::verus::{StagedShare, StagedShareParts};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::core::initial_chunk::InitialChunk;
use crate::queues::core::storage::PointsTo;
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_physical::{PhysicalInvariant, PhysicalReader};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::entry_markers::{
    EntrySeen, MarkerInvariant, ReleasedClaim, register_bound,
};
use crate::queues::verus::growing_physical::loan::Released;
use crate::queues::verus::growing_spsc::{
    GrowingReaderToken, GrowingSpscKey, SpscKey, prepare_growing_spsc, spsc_growing,
};
use crate::queues::verus::producer_writer::WriterState;
use crate::queues::verus::sp_credit::sees_latest;
use cursor::{
    CursorParkInvariant, CursorParkKey, ProducerCursor, cursor_park_namespace,
    new_cursor_park_with_token,
};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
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

/// Objective handoff record deposited per growth generation for the single consumer.
pub(in crate::queues) type GrowingHandoffEntry<T, S> = (
    (StagedShareParts<T, S>, AtomicPointsTo<*mut Chunk<T, S>>),
    (
        (ViewAt<ReleasedClaim>, <S as crate::queues::chunk::front_selection::FrontWord>::Vacancy),
        ViewAt<(Shared<MarkerInvariant>, (EntrySeen, SpscTicketInstance))>,
    ),
);

pub(in crate::queues) type HandoffTableState<T, S> = (
    Map<nat, GrowingHandoffEntry<T, S>>,
    Map<nat, Released<Frac<ChunkLease<T, S>>>>,
);

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct HandoffTableKey<T, S: SlotStorage<T>> {
    pub phantom: core::marker::PhantomData<(T, S)>,
    pub head: CellId,
    pub slots: usize,
    pub entry_ns: int,
}

pub(in crate::queues) struct HandoffTablePred;

impl<T, S: SlotStorage<T>> InvariantPredicate<HandoffTableKey<T, S>, HandoffTableState<T, S>>
    for HandoffTablePred
{
    closed spec fn inv(key: HandoffTableKey<T, S>, state: HandoffTableState<T, S>) -> bool {
        let (entries, _retired_shares) = state;
        forall |g: nat| #[trigger] entries.contains_key(g) ==> {
            let ((staged_parts, next_word), ((_rel_claim, _vac), next_meta)) = entries[g];
            let (next_marker, (next_seen, _next_inst)) = next_meta.value();
            let staged = StagedShare::<T, S>::from_parts(staged_parts);
            &&& staged.matches(next_word)
            &&& staged.custody().frac() == (1 as real) / (2 as real)
            &&& staged.custody().resource().chunk_value().slot_values().len() == key.slots
            &&& next_marker@.namespace() == key.entry_ns
            &&& next_marker@.constant().head == key.head
            &&& next_marker@.constant().activation.0 == staged.custody().resource().chunk_value().entry_location()
            &&& next_seen.of(next_marker@)
        }
    }
}

pub(in crate::queues) type HandoffTableInvariant<T, S> =
    ObjectiveInvariant<HandoffTableKey<T, S>, HandoffTableState<T, S>, HandoffTablePred>;

/// Consumer-side generation-0 custody retained on the growing protocol until consumer attachment.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct GrowingConsumerStart<T, S: SlotStorage<T>> {
    pub tracked head_chunk: PointsTo<*mut Chunk<T, S>>,
    pub tracked share: Frac<ChunkLease<T, S>>,
    pub tracked marker: Shared<MarkerInvariant>,
    pub tracked entry_seen: EntrySeen,
    pub tracked rmeta: GrowingReaderToken<S::Record, S::Vacancy, S::MarkerWord>,
    pub tracked give: SideRight,
}

/// Persistent objective growing SPSC protocol state stored on Core before Arc sharing.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct GrowingSpscProtocol<T, S: SlotStorage<T>> {
    pub tracked shared: SpscShared<S>,
    pub tracked registry: SpscRegistry,
    pub tracked cursor_park: CursorParkInvariant<T, S>,
    pub tracked handoff: HandoffTableInvariant<T, S>,
    pub tracked ring: RingInvariant<Chunk<T, S>>,
    pub tracked consumer_start: ViewAt<GrowingConsumerStart<T, S>>,
    pub ghost slots: usize,
    pub ghost max_pooled: usize,
    pub ghost reader_id: Loc,
    pub ghost writer_id: Loc,
    pub ghost writer_meta_id: Loc,
    pub ghost park_token_id: Loc,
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
        &&& gkey.reader == self.reader_id
        &&& gkey.writer == self.writer_id
        &&& gkey.writer_meta == self.writer_meta_id
        &&& gkey.park_token == self.park_token_id
        &&& gkey.registry == Some(self.registry.id())
        &&& self.cursor_park.namespace() == cursor_park_namespace()
        &&& self.cursor_park.constant().head == core.head_counter().loc()
        &&& self.cursor_park.constant().tail_chunk == core.tail_chunk_loc()
        &&& self.cursor_park.constant().waiting_id == core.entry_cache_id()
        &&& self.cursor_park.constant().slots == core.ring_layout().slots()
        &&& self.cursor_park.constant().writer_meta == self.writer_meta_id
        &&& self.cursor_park.constant().ring_head_owner == self.ring.constant().head_owner
        &&& self.cursor_park.constant().park_token == self.park_token_id
        &&& self.cursor_park.constant().first_marker == gkey.first_marker
        &&& self.cursor_park.constant().entry_ns == entry_marker_namespace()
        &&& self.handoff.namespace() == handoff_table_namespace()
        &&& self.handoff.constant().head == core.head_counter().loc()
        &&& self.handoff.constant().slots == core.ring_layout().slots()
        &&& self.handoff.constant().entry_ns == entry_marker_namespace()
        &&& core.growing_recycler().ring_matches(self.ring)
        &&& core.growing_recycler().max_spec() == self.max_pooled
        &&& self.ring.constant().accepts
            == live_accepts::<T, S>(false, core.ring_layout().slots(), core.head_counter().loc())
        &&& self.ring.constant().required_view == live_required_view::<T, S>()
        &&& self.ring.namespace() == 1
        &&& core.reader_enrolled(self.reader_id)
        &&& core.writer_enrolled(self.writer_id)
        &&& core.role_fields().producer_flag().writer_head() == Some(core.head_counter().loc())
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

/// Deposits a successor handoff entry into the growing handoff table before LINK publication.
pub(in crate::queues) proof fn deposit_handoff<T, S: SlotStorage<T>>(
    tracked table: &HandoffTableInvariant<T, S>,
    generation: nat,
    tracked staged: StagedShare<T, S>,
    tracked next_word: AtomicPointsTo<*mut Chunk<T, S>>,
    tracked released_claim: ViewAt<ReleasedClaim>,
    tracked vacancy: S::Vacancy,
    tracked next_meta: ViewAt<(Shared<MarkerInvariant>, (EntrySeen, SpscTicketInstance))>,
    tracked credit: OpenInvariantCredit,
)
    requires
        staged.matches(next_word),
        staged.custody().frac() == (1 as real) / (2 as real),
        staged.custody().resource().chunk_value().slot_values().len() == table.constant().slots,
        ({
            let (next_marker, (next_seen, _next_inst)) = next_meta.value();
            &&& next_marker@.namespace() == table.constant().entry_ns
            &&& next_marker@.constant().head == table.constant().head
            &&& next_marker@.constant().activation.0 == staged.custody().resource().chunk_value().entry_location()
            &&& next_seen.of(next_marker@)
        }),
    opens_invariants [table.namespace()]
{
    let tracked entry = (
        (staged.pack(), next_word),
        ((released_claim, vacancy), next_meta),
    );
    open_atomic_invariant_in_proof!(credit => table.inner() => state => {
        let tracked (mut entries, retired_shares) = state;
        entries.tracked_insert(generation, entry);
        state = (entries, retired_shares);
    });
}

/// Deposits the producer's released share of the old chunk after its LINK borrow ends.
pub(in crate::queues) proof fn deposit_old_share<T, S: SlotStorage<T>>(
    tracked table: &HandoffTableInvariant<T, S>,
    generation: nat,
    tracked old_share: Released<Frac<ChunkLease<T, S>>>,
    tracked credit: OpenInvariantCredit,
)
    opens_invariants [table.namespace()]
{
    open_atomic_invariant_in_proof!(credit => table.inner() => state => {
        let tracked (entries, mut retired_shares) = state;
        retired_shares.tracked_insert(generation, old_share);
        state = (entries, retired_shares);
    });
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
        tickets.valid(), !tickets.positions().bounded,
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
        recycler.0.constant().accepts == live_accepts::<T, S>(false, slots_len, head_loc),
        recycler.0.constant().required_view == live_required_view::<T, S>(),
        recycler.0.namespace() == 1,
        recycler.0.constant().head_owner == recycler.1.id(),
        recycler.0.constant().tail_owner == recycler.2.id(),
        recycler.0.constant().head_owner != recycler.0.constant().tail_owner,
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
            &&& gkey.reader == reader.id()
            &&& protocol.reader_id == reader.id()
            &&& gkey.writer == protocol.writer_id
            &&& gkey.writer_meta == protocol.writer_meta_id
            &&& gkey.park_token == protocol.park_token_id
            &&& gkey.registry == Some(protocol.registry.id())
            &&& protocol.cursor_park.namespace() == cursor_park_namespace()
            &&& protocol.cursor_park.constant().head == head_loc
            &&& protocol.cursor_park.constant().tail_chunk == tail_chunk_loc
            &&& protocol.cursor_park.constant().waiting_id == waiting_id
            &&& protocol.cursor_park.constant().slots == slots_len
            &&& protocol.cursor_park.constant().writer_meta == protocol.writer_meta_id
            &&& protocol.cursor_park.constant().ring_head_owner == recycler.0.constant().head_owner
            &&& protocol.cursor_park.constant().park_token == protocol.park_token_id
            &&& protocol.cursor_park.constant().first_marker == gkey.first_marker
            &&& protocol.cursor_park.constant().entry_ns == entry_marker_namespace()
            &&& protocol.handoff.namespace() == handoff_table_namespace()
            &&& protocol.handoff.constant().head == head_loc
            &&& protocol.handoff.constant().slots == slots_len
            &&& protocol.handoff.constant().entry_ns == entry_marker_namespace()
            &&& protocol.ring == recycler.0
            &&& !reader@.parked
            &&& reader@.at_published_head()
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

    let tracked (park_auth, park_token_init) =
        GhostVarAuth::<Option<(ThreadView, EntryCache)>>::new(None);
    let ghost park_token_id = park_auth.id();
    let ghost cells = physical_cells(slot_values, |s: S| s.link_location());
    let tracked (Ghost(gkey), parts, reader, writer, wmeta, rmeta, registry, ticket_inst) =
        prepare_growing_spsc::<S::Record, S::Vacancy, S::MarkerWord>(
            head_loc, tail_loc, epoch_loc, slots_len,
            S::link_vacancy(), S::spsc_payload_word(), S::spsc_link_word(), S::spsc_claim_history(),
            cells, init_seen@, S::spsc_vacant(slot_values), S::spsc_records(slot_values),
            S::spsc_link_records(slot_values),
            vacancies, points, empties, head, tickets, entry_cache.origin(), init_seen@, entry_bound,
            park_token_id,
        );
    let tracked shared = PhysicalInvariant::new_growing(gkey, parts, bounded_slot_namespace());

    let tracked mut full_share = Frac::new(lease);
    let tracked prod_share = full_share.split();
    let tracked cons_share = full_share;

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
        ring.constant().head_owner, first_marker, entry_marker_namespace(), entry_cache,
        park_auth, park_token_init, cursor, init_seen,
    );

    let tracked handoff = HandoffTableInvariant::new(
        HandoffTableKey {
            phantom: core::marker::PhantomData,
            head: head_loc,
            slots: slots_len,
            entry_ns: entry_marker_namespace(),
        },
        (Map::tracked_empty(), Map::tracked_empty()),
        handoff_table_namespace(),
    );

    let tracked consumer_start_val = GrowingConsumerStart {
        head_chunk,
        share: cons_share,
        marker: marker_consumer,
        entry_seen,
        rmeta,
        give,
    };
    let tracked (consumer_start, after_cons) = ViewAt::new_incl(consumer_start_val, after_park);

    let ghost reader_id = reader.id();
    let ghost writer_id = writer.id();
    let ghost writer_meta_id = gkey.writer_meta;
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
        handoff,
        ring,
        consumer_start,
        slots: slots_len,
        max_pooled,
        reader_id,
        writer_id,
        writer_meta_id,
        park_token_id,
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
            &&& self.reader_enrolled(meta.reader)
            &&& self.writer_enrolled(meta.writer)
            &&& self.role_fields().producer_flag().writer_head() == Some(self.head_counter().loc())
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
            out.0.spsc_key().slots() == self.ring_layout().slots() as int,
            out.0.spsc_key().registry() == Some(out.1.id()),
            out.1.id() == self.spsc_registry_id(),
            self.configuration().bounded_mode() ==> {
                let meta = self.bounded_meta_opt().unwrap();
                &&& out.0.constant().window == meta.key
                &&& out.0.constant().initial == meta.initial
                &&& out.0.constant().vacancy == S::link_vacancy()
                &&& out.0.constant().payload == S::spsc_payload_word()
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
            S::borrow_bounded_spsc(
                bp, meta.binding.slot_values(), meta.key, bounded_slot_namespace(),
                meta.reader, meta.writer, meta.initial,
            )
        } else {
            let tracked gp = self.growing_protocol.borrow().tracked_borrow();
            (&gp.shared, &gp.registry)
        }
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
        let tracked (shared, _) = self.borrow_spsc_invariant();
        let tracked writer = state.borrow_writer();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if self.configuration().bounded_mode() {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                crate::queues::verus::bounded_physical::live::live_parts_valid(shared.constant(), *live);
                crate::queues::verus::bounded_physical::physical_parts_valid(shared.constant(), live.0);
                crate::queues::verus::bounded_spsc::Window::packed_tickets(live.0.0);
                live.1.0.agree(writer);
            } else {
                let tracked tuple = crate::queues::verus::growing_spsc::spsc_borrow_growing(&spsc, shared.spsc_key());
                crate::queues::verus::growing_spsc::GrowingSpscParts::<S::Record, S::Vacancy, S::MarkerWord>::packed_fields(*tuple);
                tuple.1.1.1.0.1.agree(writer);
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
}

} // verus!
