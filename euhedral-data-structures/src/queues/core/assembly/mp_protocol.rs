// verus: proven
//! Persistent live multi-producer protocol state and consumer cursor parking (ns 25/26/27/28)
//! attached to `Core` before `Arc` sharing.

use super::Core;
use super::growing_protocol::consumer_cursor::SpscActiveFront;
use super::recycler::RecyclerStart;
use crate::queues::chunk::mp_consumer_window::{
    mp_cursor_borrowed_any, mp_cursor_borrowed_any_later, mp_held_entry_valid,
    mp_held_entry_valid_later, restore_mp_word_loan,
};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::unified_consumer::{UnifiedBmpHeld, UnifiedMpHeld};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::initial_chunk::InitialChunk;
use crate::queues::queue_utils::{MAX_SIZE, RESIZING};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id, obs_floor, obs_id, obs_weight,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor as MpConsumerCursor, ConsumerHeadState, ConsumerHeadTok, CursorRemainder,
    CycleFloorTok, CycleObserver, LiveKey, LiveLease, LiveShared, mp_entry_right_monotonic,
    start_live_bounded, start_live_growing,
};
use crate::queues::sp_access::verus::multi_producer::{producer_state_start, ready_for_mp};
use crate::queues::sp_access::verus::{
    ChunkGenerations, EntryRight, HeadRight, ProducerTickets, producer_state_valid, state_later,
};
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
use crate::queues::verus::chunk_window::RingInvariant;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::arithmetic::power2::pow2;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::shared::Shared;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Disjoint invariant namespace for the live multi-producer shared protocol (`LiveShared`).
pub(in crate::queues) open spec fn mp_live_namespace() -> int {
    25
}

/// Disjoint invariant namespace for live multi-producer LINK handoff exchange.
pub(in crate::queues) open spec fn mp_exchange_namespace() -> int {
    26
}

/// Disjoint invariant namespace for the live multi-producer consumer cursor parking cell.
pub(in crate::queues) open spec fn mp_consumer_park_namespace() -> int {
    27
}

/// Disjoint invariant namespace for the inactive stationary bounded-MP sentinel on non-pair Cores.
pub(in crate::queues) open spec fn inactive_bmp_namespace() -> int {
    28
}

/// Immutable key wiring a parked live-MP consumer cursor to its `LiveKey`, head chunk cell,
/// and enrolled `PhysicalReader` identity.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct MpConsumerParkKey<T, S: SlotStorage<T>> {
    pub live_key: LiveKey<T, S>,
    pub head_chunk: CellId,
    pub reader_id: Loc,
}

/// Active live-MP consumer cursor and optional held front slot, held while a consumer is active.
#[allow(
    dead_code,
    reason = "erased live-MP consumer front vanishes from native code"
)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpActiveFront<T, S: SlotStorage<T>> {
    pub tracked cursor: MpConsumerCursor<T, S>,
    pub tracked held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
}

/// Unified active consumer front across SPSC, live multi-producer, and stationary bounded-MP queues.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct UnifiedActiveFront<T, S: SlotStorage<T>> {
    pub tracked spsc: Option<SpscActiveFront<T, S>>,
    pub tracked mp: Option<MpActiveFront<T, S>>,
    pub tracked bmp_held: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>>,
}

/// Validity of an active (unparked) live-MP consumer cursor and optional held front slot.
pub(in crate::queues) open spec fn mp_consumer_active<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    head_chunk_id: CellId,
    cursor: MpConsumerCursor<T, S>,
    held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    view: ThreadView,
    need_loan: bool,
) -> bool {
    let meta = cursor.gen_receipt.1@.1;
    let slots = meta.owner.1@.chunk_value().slot_values();
    &&& 0 <= cursor.head_tok@.gen_consumed
    &&& 0 <= cursor.head_tok@.head_pos
    &&& cursor.share matches Some(sh)
    &&& mp_cursor_borrowed_any(key, MpConsumerCursor { share: None, ..cursor }, sh, held, view)
    &&& (key.words.bounded() ==> {
        &&& meta.pointer == key.first_pointer
        &&& meta.owner.1@ == key.bounded_lease.unwrap()
        &&& meta.owner.1@.chunk_value().slot_values() == key.first_slots
        &&& meta.owner.0.is_none()
    })
    &&& (!key.words.bounded() ==> {
        &&& cursor.head_chunk matches Some(hc) && hc.id() == head_chunk_id
        &&& meta.owner.0 == Some(meta.owner.1@)
    })
    &&& match held {
        None => !need_loan,
        Some(h) => {
            &&& h.meta.index < slots.len()
            &&& mp_held_entry_valid(
                key, &slots[h.meta.index as int], slots, cursor, h, view, need_loan,
            )
        }
    }
}

/// Monotonicity of `mp_consumer_active` under thread-view extension.
pub(in crate::queues) proof fn mp_consumer_active_later<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    head_chunk_id: CellId,
    cursor: MpConsumerCursor<T, S>,
    held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    earlier: ThreadView,
    later: ThreadView,
    need_loan: bool,
)
    requires
        mp_consumer_active(key, head_chunk_id, cursor, held, earlier, need_loan),
        later.contains(earlier),
    ensures
        mp_consumer_active(key, head_chunk_id, cursor, held, later, need_loan),
{
    let sh = cursor.share.unwrap();
    mp_cursor_borrowed_any_later(
        key, MpConsumerCursor { share: None, ..cursor }, sh, held, earlier, later,
    );
    if let Some(h) = held {
        let slots = cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values();
        mp_held_entry_valid_later(
            key, &slots[h.meta.index as int], slots, cursor, h, earlier, later, need_loan,
        );
    }
}

pub(in crate::queues) type MpConsumerParkPayload<T, S> = (
    CursorRemainder<T, S>,
    Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
);

pub(in crate::queues) type MpConsumerParkState<T, S> = (
    GhostVarAuth<ReaderProgress>,
    Option<(ConsumerHeadTok, ViewAt<MpConsumerParkPayload<T, S>>)>,
);

pub struct MpConsumerParkPred;

impl<T, S: SlotStorage<T>> InvariantPredicate<MpConsumerParkKey<T, S>, MpConsumerParkState<T, S>>
    for MpConsumerParkPred
{
    closed spec fn inv(
        key: MpConsumerParkKey<T, S>,
        state: MpConsumerParkState<T, S>,
    ) -> bool {
        let (auth, parked) = state;
        &&& auth.id() == key.reader_id
        &&& auth@.loan_floor.is_none() == parked.is_some()
        &&& !auth@.parked
        &&& !auth@.taken
        &&& !auth@.republished
        &&& !auth@.claimed()
        &&& 0 <= auth@.published
        &&& auth@.ticket == auth@.published
        &&& parked matches Some((head, wrapped)) ==> {
            let (rest, held) = wrapped.value();
            let cursor = MpConsumerCursor::restored(head, rest);
            &&& auth@.seen == wrapped.thread_view()
            &&& auth@.published == cursor.head_tok@.gen_consumed
            &&& auth@.front_parked == held.is_some()
            &&& cursor.head_tok@.head_pos == 2 * cursor.head_tok@.gen_consumed
            &&& mp_consumer_active(
                key.live_key, key.head_chunk, cursor, held, wrapped.thread_view(), false,
            )
        }
    }
}

pub(in crate::queues) type MpConsumerParkInvariant<T, S> =
    ObjectiveInvariant<MpConsumerParkKey<T, S>, MpConsumerParkState<T, S>, MpConsumerParkPred>;

/// The parked physical reader pins the logical head. Checking it requires
/// no access to the parked item or its readable permission.
pub(in crate::queues) proof fn agree_parked_head<T, S: SlotStorage<T>>(
    tracked park: &MpConsumerParkInvariant<T, S>,
    tracked claim: &crate::queues::consumer_claim::QueueClaim,
    tracked reader: Option<&PhysicalReader>,
    tracked checkout: Option<&crate::queues::McIdle>,
    first: int, ready: ThreadView,
    tracked receipt: Option<&crate::queues::consumer_reader::ReaderEnrollment>,
    tracked claim_credit: OpenInvariantCredit,
    tracked auth: &GhostVarAuth<ConsumerHeadState>,
    tracked credit: OpenInvariantCredit,
)
    requires
        park.namespace() == mp_consumer_park_namespace(),
        claim.ready(), claim.initial_reader_view().is_none(),
        reader.is_some() || checkout.is_some(),
        checkout matches Some(token) ==> first == token.published() && ready.contains(token.seen()),
        reader matches Some(rd) ==> !rd@.loaned() && rd@.published == first && ready.contains(rd@.seen),
        checkout matches Some(token) ==> {
            &&& token.valid(claim.checkout_id(), claim.release_history())
            &&& receipt matches Some(entry)
            &&& entry.id() == claim.enrollment_id() && entry.parking_id().is_none()
            &&& entry@ == Some(park.constant().reader_id)
        },
        reader matches Some(reader) ==> reader.id() == park.constant().reader_id,
        auth.id() == park.constant().live_key.consumer_id,
    ensures
        auth@.head_pos == 2 * first,
        ready.contains(auth@.head_view),
    opens_invariants [park.namespace(), crate::queues::consumer_claim::claim_namespace()]
{
    open_atomic_invariant_in_proof!(credit => park.inner() => state => {
        if checkout.is_some() {
            let tracked token = checkout.tracked_unwrap();
            claim.agree_idle_reader(token, receipt.tracked_unwrap(), &state.0, claim_credit);
            ThreadView::contains_trans(ready, token.seen(), state.0@.seen);
        } else {
            state.0.agree(reader.tracked_unwrap());
        }
        let tracked pair = state.1.tracked_borrow();
        auth.agree(&pair.0);
        ThreadView::contains_trans(ready, state.0@.seen, auth@.head_view);
    });
}

/// Parks the initial live-MP consumer cursor and creates its enrolled `PhysicalReader`.
pub(in crate::queues) proof fn new_mp_consumer_park<T, S: SlotStorage<T>>(
    live_key: LiveKey<T, S>,
    head_chunk: CellId,
    tracked cursor: MpConsumerCursor<T, S>,
    tracked view: ViewSeen,
) -> (tracked out: (MpConsumerParkInvariant<T, S>, PhysicalReader, ViewSeen))
    requires
        cursor.head_tok@.gen_consumed == 0,
        cursor.head_tok@.head_pos == 0,
        mp_consumer_active(live_key, head_chunk, cursor, None, view@, false),
    ensures
        out.0.namespace() == mp_consumer_park_namespace(),
        out.0.constant().live_key == live_key,
        out.0.constant().head_chunk == head_chunk,
        out.0.constant().reader_id == out.1.id(),
        !out.1@.parked,
        out.1@.at_published_head(),
        out.1@.published == 0,
        !out.1@.front_parked,
        out.1@.seen == out.2@,
        out.2@.contains(view@),
{
    let ghost before = view@;
    let tracked (head, rest) = cursor.separate_head();
    let tracked payload: MpConsumerParkPayload<T, S> = (rest, None);
    let tracked (wrapped, seen) = ViewAt::new_incl(payload, view);
    mp_consumer_active_later(live_key, head_chunk, cursor, None, before, seen@, false);
    let tracked (auth, reader) = GhostVarAuth::new(ReaderProgress {
        ticket: 0,
        published: 0,
        claim: None,
        loan_floor: None,
        parked: false,
        seen: seen@,
        taken: false,
        republished: false,
        front_parked: false,
    });
    let ghost key = MpConsumerParkKey::<T, S> {
        live_key,
        head_chunk,
        reader_id: auth.id(),
    };
    let tracked park =
        MpConsumerParkInvariant::new(key, (auth, Some((head, wrapped))), mp_consumer_park_namespace());
    (park, reader, seen)
}

/// Unparks the exclusive live-MP consumer cursor and optional held front (opens only ns 27).
pub(in crate::queues) proof fn unpark_mp_consumer<T, S: SlotStorage<T>>(
    tracked park: &MpConsumerParkInvariant<T, S>,
    tracked reader: &mut PhysicalReader,
    tracked view: ViewSeen,
    tracked park_credit: OpenInvariantCredit,
) -> (tracked active: MpActiveFront<T, S>)
    requires
        old(reader).id() == park.constant().reader_id,
        !old(reader)@.loaned(),
        view@.contains(old(reader)@.seen),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((0nat, view@)),
            front_parked: false,
            seen: view@,
            ..old(reader)@
        }),
        final(reader)@.published == old(reader)@.published,
        final(reader)@.published == active.cursor.head_tok@.gen_consumed,
        active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed,
        active.held.is_some() == old(reader)@.front_parked,
        mp_consumer_active(
            park.constant().live_key,
            park.constant().head_chunk,
            active.cursor,
            active.held,
            view@,
            false,
        ),
    opens_invariants [park.namespace()]
{
    let tracked mut wrapped_opt: Option<(ConsumerHeadTok, ViewAt<MpConsumerParkPayload<T, S>>)> = None;
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        auth.agree(reader);
        auth.update(
            reader,
            ReaderProgress {
                loan_floor: Some((0nat, view@)),
                front_parked: false,
                seen: view@,
                ..reader@
            },
        );
        wrapped_opt = parked;
        state = (auth, None);
    });
    let tracked (head, wrapped) = wrapped_opt.tracked_unwrap();
    let ghost wrapped_view = wrapped.thread_view();
    let tracked (rest, held) = wrapped.into_inner(view);
    let tracked cursor = MpConsumerCursor::restore_head(head, rest);
    mp_consumer_active_later(
        park.constant().live_key,
        park.constant().head_chunk,
        cursor,
        held,
        wrapped_view,
        view@,
        false,
    );
    MpActiveFront { cursor, held }
}

/// Restores any compact word loan on an active live-MP front slot with zero runtime instructions.
pub(in crate::queues) proof fn restore_mp_active_word_loan<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    head_chunk_id: CellId,
    tracked active: &mut MpActiveFront<T, S>,
    view: ThreadView,
    tracked credit: OpenInvariantCredit,
)
    requires
        mp_consumer_active(
            shared.constant(),
            head_chunk_id,
            old(active).cursor,
            old(active).held,
            view,
            old(active).held matches Some(h) && h.word_loan.is_some(),
        ),
    ensures
        final(active).cursor.head_tok.id() == old(active).cursor.head_tok.id(),
        final(active).cursor.head_tok@.gen_consumed == old(active).cursor.head_tok@.gen_consumed,
        final(active).cursor.head_tok@.head_pos == old(active).cursor.head_tok@.head_pos,
        final(active).cursor.head_tok@.gen_stamp == old(active).cursor.head_tok@.gen_stamp,
        final(active).held.is_some() == old(active).held.is_some(),
        old(active).held matches Some(h) ==> (
            final(active).held matches Some(nh)
            && nh.readable == h.readable
            && nh.meta == h.meta
            && nh.word_loan.is_none()
        ),
        mp_consumer_active(
            shared.constant(),
            head_chunk_id,
            final(active).cursor,
            final(active).held,
            view,
            false,
        ),
    opens_invariants [shared.namespace()]
{
    if active.held.is_some() && active.held.unwrap().word_loan.is_some() {
        let tracked mut h = active.held.tracked_take();
        let ghost slots = active.cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values();
        let ghost idx = h.meta.index;
        restore_mp_word_loan(
            shared,
            &mut active.cursor,
            &mut h,
            credit,
            &slots[idx as int],
            slots,
            view,
        );
        active.held = Some(h);
    }
}

/// Re-parks an active live-MP consumer cursor and optional held front back into ns 27,
/// returning `reader` to `at_published_head()`.
pub(in crate::queues) proof fn park_mp_consumer<T, S: SlotStorage<T>>(
    tracked park: &MpConsumerParkInvariant<T, S>,
    tracked shared: &LiveShared<T, S>,
    tracked mut active: MpActiveFront<T, S>,
    tracked reader: &mut PhysicalReader,
    tracked view: &mut ViewSeen,
    tracked restore_credit: OpenInvariantCredit,
    tracked park_credit: OpenInvariantCredit,
)
    requires
        old(reader).id() == park.constant().reader_id,
        old(reader)@.loaned(),
        old(view)@.contains(old(reader)@.seen),
        shared.constant() == park.constant().live_key,
        active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed,
        mp_consumer_active(
            park.constant().live_key,
            park.constant().head_chunk,
            active.cursor,
            active.held,
            old(view)@,
            active.held matches Some(h) && h.word_loan.is_some(),
        ),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@.at_published_head(),
        !final(reader)@.parked,
        final(reader)@.published == active.cursor.head_tok@.gen_consumed,
        final(reader)@.front_parked == active.held.is_some(),
        final(reader)@.seen == final(view)@,
        final(view)@.contains(old(view)@),
    opens_invariants any
{
    restore_mp_active_word_loan(
        shared,
        park.constant().head_chunk,
        &mut active,
        view@,
        restore_credit,
    );
    let ghost before = view@;
    let ghost gen_consumed = active.cursor.head_tok@.gen_consumed;
    let ghost has_held = active.held.is_some();
    let tracked MpActiveFront { cursor, held } = active;
    let tracked (head, rest) = cursor.separate_head();
    let tracked payload: MpConsumerParkPayload<T, S> = (rest, held);
    let tracked (wrapped, next_seen) = ViewAt::new_incl(payload, *view);
    *view = next_seen;
    mp_consumer_active_later(
        park.constant().live_key,
        park.constant().head_chunk,
        cursor,
        held,
        before,
        next_seen@,
        false,
    );
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, _none) = state;
        auth.agree(reader);
        auth.update(
            reader,
            ReaderProgress {
                ticket: gen_consumed,
                published: gen_consumed,
                claim: None,
                loan_floor: None,
                parked: false,
                seen: next_seen@,
                taken: false,
                republished: false,
                front_parked: has_held,
            },
        );
        state = (auth, Some((head, wrapped)));
    });
}

/// Persistent objective live multi-producer protocol state attached to `Core` before `Arc` sharing.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct CoreMpProtocol<T, S: SlotStorage<T>> {
    pub tracked shared: Shared<LiveShared<T, S>>,
    pub tracked ring: Option<Shared<RingInvariant<Chunk<T, S>>>>,
    pub tracked consumer_park: MpConsumerParkInvariant<T, S>,
    pub ghost reader_id: Loc,
    pub ghost max_pooled: usize,
}

impl<T, S: SlotStorage<T>> CoreMpProtocol<T, S> {
    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, S>) -> bool {
        let ring_ref = match &self.ring {
            Some(r) => Some(&r@),
            None => None,
        };
        &&& self.shared@.namespace() == mp_live_namespace()
        &&& self.shared@.constant().exchange_ns == mp_exchange_namespace()
        &&& self.shared@.constant().observer.is_none()
        &&& self.shared@.constant().words.bounded() == core.configuration().bounded_mode()
        &&& self.ring.is_some() == !core.configuration().bounded_mode()
        &&& core.live_mp_ready(&self.shared@, ring_ref)
        &&& self.consumer_park.namespace() == mp_consumer_park_namespace()
        &&& self.consumer_park.constant().live_key == self.shared@.constant()
        &&& self.consumer_park.constant().head_chunk == core.head_chunk_id()
        &&& self.consumer_park.constant().reader_id == self.reader_id
        &&& (core.reader_enrolled(self.reader_id) || core.mc_reader_enrolled(self.reader_id))
        &&& (core.reader_enrolled(self.reader_id) ==> core.reader_parking_id().is_none())
        &&& (!core.configuration().bounded_mode() ==> core.growing_recycler().max_spec() == self.max_pooled)
        &&& self.shared@.constant().first_slots.len() == core.ring_layout().slots()
        &&& core.default_sentinel_namespaces()
    }
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// True when this `Core` carries an active live multi-producer protocol (bounded or growing).
    pub(in crate::queues) open spec fn mp_attached(&self) -> bool {
        self.mp_protocol_opt() matches Some(proto) && proto.matches_core(self)
    }

    /// True when this growing `Core` carries an active live multi-producer protocol with recycler limit `max`.
    pub(in crate::queues) open spec fn growing_mp_ready(&self, max: usize) -> bool {
        &&& !self.configuration().bounded_mode()
        &&& self.configuration().credit_window() == 2 * (self.ring_layout().slots() as int - 1)
        &&& self.mp_protocol_opt() matches Some(proto)
            && proto.matches_core(self)
            && proto.max_pooled == max
    }

    /// True when this bounded `Core` carries an active live multi-producer protocol with capacity `capacity`.
    pub(in crate::queues) open spec fn bounded_mp_live_ready(&self, capacity: u64) -> bool {
        &&& self.configuration().bounded_mode()
        &&& self.bounded_capacity() == Some(capacity)
        &&& self.configuration().credit_window() as int == 2 * capacity as int
        &&& self.mp_attached()
    }

    /// The enrolled `PhysicalReader` identity for an attached live-MP `Core`.
    pub(in crate::queues) open spec fn mp_reader_id(&self) -> Loc
        recommends self.mp_attached(),
    {
        self.mp_protocol_opt().unwrap().reader_id
    }

    /// The live shared invariant of an attached live-MP `Core`.
    pub(in crate::queues) open spec fn mp_live_shared(&self) -> LiveShared<T, S>
        recommends self.mp_attached(),
    {
        self.mp_protocol_opt().unwrap().shared@
    }

    /// The optional growing recycler ring of an attached live-MP `Core`.
    pub(in crate::queues) open spec fn mp_live_ring(&self) -> Option<RingInvariant<Chunk<T, S>>>
        recommends self.mp_attached(),
    {
        match self.mp_protocol_opt().unwrap().ring {
            Some(r) => Some(r@),
            None => None,
        }
    }

    /// True when this `Core` carries a stationary `BoundedMpAccess` protocol (`Queue::bounded_mp_pair`).
    pub(in crate::queues) open spec fn bounded_mp_attached(&self) -> bool {
        &&& !S::spsc_needs_word_loan()
        &&& self.bounded_mp_protocol_opt() matches Some(bmp) && {
            &&& bmp@.matches_core(self)
            &&& bmp@.queue_id() == self.claim_flag()
            &&& (self.reader_enrolled(bmp@.consumer_id()) || self.mc_reader_enrolled(bmp@.consumer_id()))
            &&& (self.reader_enrolled(bmp@.consumer_id()) ==> self.reader_parking_id().is_none())
        }
    }

    /// The enrolled `PhysicalReader` identity for an attached stationary `BoundedMpAccess` `Core`.
    pub(in crate::queues) open spec fn bmp_reader_id(&self) -> Loc
        recommends self.bounded_mp_attached(),
    {
        self.bounded_mp_protocol_opt().unwrap()@.consumer_id()
    }

    /// True when this `Core` has a verified consumer protocol attached and enrolled on `mc_lock`.
    pub(in crate::queues) open spec fn has_mc_consumer_protocol(&self) -> bool {
        ||| (self.spsc_attached() && self.mc_reader_enrolled(self.spsc_reader_id()))
        ||| (self.mp_attached() && self.mc_reader_enrolled(self.mp_reader_id()))
        ||| (self.bounded_mp_attached() && self.mc_reader_enrolled(self.bmp_reader_id()))
    }

    pub(in crate::queues) open spec fn fill_window(
        &self, held: crate::queues::MpFillWindow, shared: LiveShared<T, S>,
    ) -> bool {
        let key = shared.constant();
        &&& self.mp_attached()
        &&& self.mp_live_shared() == shared
        &&& key.words.bounded()
        &&& held.limit == 2 * held.head + key.words.window()
        &&& held.last matches Some(er) ==> {
            &&& crate::queues::sp_access::verus::multi_producer::observations::issued(*er, key.tail_reads)
            &&& held.ready.contains(er.1@.0.observation().seen)
        }
        &&& held.active.is_some() || held.reader.is_some() || held.checkout.is_some()
        &&& held.active matches Some(tok) ==> tok.id() == key.consumer_id && tok@.head_pos == 2 * held.head
        &&& held.reader matches Some(rd) ==> {
            &&& rd.id() == self.mp_reader_id() && !rd@.loaned() && rd@.published == held.head
            &&& held.ready.contains(rd@.seen)
        }
        &&& held.checkout matches Some(token) ==> {
            &&& self.reserved_consumption(*token) && self.mc_reader_enrolled(self.mp_reader_id())
            &&& token.published() == held.head && held.ready.contains(token.seen())
        }
    }

    /// The reader is borrowed for the entire operation. Authenticate the
    /// actual epoch against this reader, including after a renewal.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn bound_fill_epoch(
        tracked &self, tracked held: &crate::queues::MpFillWindow,
        tracked shared: &LiveShared<T, S>,
        tracked sample: &crate::queues::sp_access::verus::multi_producer::live::EpochRead,
        tracked live_credit: OpenInvariantCredit, tracked park_credit: OpenInvariantCredit,
        tracked claim_credit: OpenInvariantCredit,
    )
        requires
            self.fill_window(*held, *shared),
            crate::queues::sp_access::verus::multi_producer::observations::issued(
                *sample, shared.constant().epoch_reads,
            ),
        ensures sample.1@.1 <= held.limit,
        opens_invariants [mp_live_namespace(), mp_consumer_park_namespace(), crate::queues::consumer_claim::claim_namespace()]
    {
        use crate::queues::sp_access::verus::multi_producer::live::{LiveState, live_inv, bounded_epoch_sample};
        broadcast use crate::queues::sp_access::verus::multi_producer::live::live_mp_inv_iff;
        let tracked proto = self.borrow_mp_protocol();
        let tracked (_, enrollment) = self.borrow_mc_lock_parts();
        let ghost key = shared.constant();
        open_atomic_invariant_in_proof!(live_credit => shared.objective().inner() => parts => {
            let tracked state = LiveState::unpack(parts);
            reveal(live_inv);
            if let Some(tok) = held.active {
                state.consumer_auth.agree(tok);
            } else {
                agree_parked_head(
                    &proto.consumer_park, &self.mc_lock.0, held.reader, held.checkout, held.head, held.ready,
                    enrollment, claim_credit, &state.consumer_auth, park_credit,
                );
            }
            bounded_epoch_sample(key, &state, sample);
            parts = state.pack();
        });
    }

    /// Match a recorded size sample against the current parked head. The
    /// checkout keeps the reader home. Its view excludes an older stamp.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn identify_parked_head(
        tracked &self,
        tracked idle: &crate::queues::IdleSize,
        tracked sample: &crate::queues::sp_access::verus::multi_producer::live::HeadRead,
        read: crate::queues::sp_access::verus::SizeWord, before: ThreadView,
        tracked live_credit: OpenInvariantCredit, tracked park_credit: OpenInvariantCredit,
        tracked claim_credit: OpenInvariantCredit,
    )
        requires
            self.size_ready(*idle, before), self.mp_attached(), idle.parked(),
            read.acquired(self.mp_live_shared().constant().words.head(), before),
            crate::queues::sp_access::verus::multi_producer::observations::issued(
                *sample, self.mp_live_shared().constant().head_reads,
            ),
            sample.1@.0.observation().stamp == read.read.timestamp,
            sample.1@.0.observation().ticket == read.wire,
        ensures
            represents(read.wire, 2 * idle.first),
            self.configuration().bounded_mode() ==> 2 * (idle.end - idle.first) <= self.configuration().credit_window(),
        opens_invariants [mp_live_namespace(), mp_consumer_park_namespace(), crate::queues::consumer_claim::claim_namespace()]
    {
        use crate::queues::sp_access::verus::multi_producer::live::{LiveState, live_inv, open_live_words};
        broadcast use crate::queues::sp_access::verus::multi_producer::live::live_mp_inv_iff;
        let tracked proto = self.borrow_mp_protocol();
        let tracked (_, enrollment) = self.borrow_mc_lock_parts();
        let tracked shared = proto.shared.borrow();
        let ghost key = shared.constant();
        open_atomic_invariant_in_proof!(live_credit => shared.objective().inner() => parts => {
            let tracked state = LiveState::unpack(parts);
            reveal(live_inv);
            open_live_words(key, state);
            agree_parked_head(
                &proto.consumer_park, &self.mc_lock.0, idle.reader, idle.checkout, idle.first, idle.ready,
                enrollment, claim_credit,
                &state.consumer_auth, park_credit,
            );
            if key.words.bounded() {
                crate::queues::sp_access::verus::multi_producer::live::bounded_idle_window(key, &state, idle);
            }
            let ghost head = HeadRight::from_parts(state.head);
            let ghost point = head.word();
            let ghost seen = sample.1@.0.observation().seen;
            ThreadView::contains_refl(seen);
            crate::queues::sp_access::verus::multi_producer::observations::authenticate_word(
                &state.head_reads, &state.head_reads_inst, sample, point, head.positions(), seen,
            );
            ThreadView::contains_trans(before, idle.ready, state.consumer_auth@.head_view);
            point.get_timestamp_monotonic(before, state.consumer_auth@.head_view);
            point.get_timestamp_loc(read.point, before);
            assert(read.read.timestamp == head.tip());
            parts = state.pack();
        });
    }

    /// Authenticates an idle live-MP consumer reader and unparks its `MpActiveFront` (opens only ns 27).
    pub(in crate::queues) proof fn unpark_mp_active(
        tracked &self,
        tracked reader: &mut PhysicalReader,
        tracked view: ViewSeen,
        tracked park_credit: OpenInvariantCredit,
    ) -> (tracked active: MpActiveFront<T, S>)
        requires
            self.mp_attached(),
            old(reader).id() == self.mp_reader_id(),
            !old(reader)@.loaned(),
            view@.contains(old(reader)@.seen),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress {
                loan_floor: Some((0nat, view@)),
                front_parked: false,
                seen: view@,
                ..old(reader)@
            }),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.published == active.cursor.head_tok@.gen_consumed,
            active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed,
            active.held.is_some() == old(reader)@.front_parked,
            mp_consumer_active(
                self.mp_live_shared().constant(),
                self.head_chunk_id(),
                active.cursor,
                active.held,
                view@,
                false,
            ),
        opens_invariants [mp_consumer_park_namespace()]
    {
        let tracked proto = self.borrow_mp_protocol();
        unpark_mp_consumer(&proto.consumer_park, reader, view, park_credit)
    }

    /// Restores any compact word loan on an active live-MP front on this `Core`.
    pub(in crate::queues) proof fn restore_mp_word_loan_on_core(
        tracked &self,
        tracked active: &mut MpActiveFront<T, S>,
        view: ThreadView,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.mp_attached(),
            mp_consumer_active(
                self.mp_live_shared().constant(),
                self.head_chunk_id(),
                old(active).cursor,
                old(active).held,
                view,
                old(active).held matches Some(h) && h.word_loan.is_some(),
            ),
        ensures
            final(active).cursor.head_tok.id() == old(active).cursor.head_tok.id(),
            final(active).cursor.head_tok@.gen_consumed == old(active).cursor.head_tok@.gen_consumed,
            final(active).cursor.head_tok@.head_pos == old(active).cursor.head_tok@.head_pos,
            final(active).cursor.head_tok@.gen_stamp == old(active).cursor.head_tok@.gen_stamp,
            final(active).held.is_some() == old(active).held.is_some(),
            old(active).held matches Some(h) ==> (
                final(active).held matches Some(nh)
                && nh.readable == h.readable
                && nh.meta == h.meta
                && nh.word_loan.is_none()
            ),
            mp_consumer_active(
                self.mp_live_shared().constant(),
                self.head_chunk_id(),
                final(active).cursor,
                final(active).held,
                view,
                false,
            ),
        opens_invariants [mp_live_namespace()]
    {
        let tracked proto = self.borrow_mp_protocol();
        restore_mp_active_word_loan(
            proto.shared.borrow(),
            self.head_chunk_id(),
            active,
            view,
            credit,
        );
    }

    /// Re-parks an active live-MP consumer front back into this `Core`'s ns-27 park invariant.
    pub(in crate::queues) proof fn park_mp_active(
        tracked &self,
        tracked active: MpActiveFront<T, S>,
        tracked reader: &mut PhysicalReader,
        tracked view: &mut ViewSeen,
        tracked restore_credit: OpenInvariantCredit,
        tracked park_credit: OpenInvariantCredit,
    )
        requires
            self.mp_attached(),
            old(reader).id() == self.mp_reader_id(),
            old(reader)@.loaned(),
            old(view)@.contains(old(reader)@.seen),
            active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed,
            mp_consumer_active(
                self.mp_live_shared().constant(),
                self.head_chunk_id(),
                active.cursor,
                active.held,
                old(view)@,
                active.held matches Some(h) && h.word_loan.is_some(),
            ),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@.at_published_head(),
            !final(reader)@.parked,
            final(reader)@.published == active.cursor.head_tok@.gen_consumed,
            final(reader)@.front_parked == active.held.is_some(),
            final(reader)@.seen == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants any
    {
        let tracked proto = self.borrow_mp_protocol();
        park_mp_consumer(
            &proto.consumer_park,
            proto.shared.borrow(),
            active,
            reader,
            view,
            restore_credit,
            park_credit,
        );
    }
}

/// Constructor-returned startup bundle for activating `MpLiveSession` on a `Core`-attached MP queue.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpStartBundle<T, S: SlotStorage<T>> {
    pub tracked shared: Shared<LiveShared<T, S>>,
    pub tracked ring: Option<Shared<RingInvariant<Chunk<T, S>>>>,
    pub tracked budget: CycleBudgetTok,
    pub tracked observer: CycleObserver,
    pub tracked floor: CycleFloorTok,
    pub tracked seen: ViewSeen,
}

impl<T, S: SlotStorage<T>> MpStartBundle<T, S> {
    pub(in crate::queues) open spec fn matches_protocol(
        &self,
        proto: CoreMpProtocol<T, S>,
    ) -> bool {
        let key = proto.shared@.constant();
        &&& self.shared@ == proto.shared@
        &&& (key.words.bounded() ==> key.fixed_storage())
        &&& match (&self.ring, &proto.ring) {
            (Some(a), Some(b)) => a@ == b@,
            (None, None) => true,
            _ => false,
        }
        &&& budget_id(self.budget) == key.cycle.id()
        &&& budget_count(self.budget) == (TICKET_PERIOD - 1 - key.words.window()) as nat
        &&& key.observer_ready(self.observer, self.seen@)
        &&& obs_id(self.observer.token) == 0
        &&& obs_floor(self.observer.token) == 0
        &&& obs_weight(self.observer.token) == (1 as real)
        &&& self.observer.anchor.is_none()
        &&& self.floor.id() == key.cycle_floor_id
        &&& self.floor@ == 0
        &&& self.seen@.contains(key.base)
    }
}

/// Builds the complete growing live-MP protocol, startup bundle, and parked consumer reader
/// inside `Core::build` before creating `mc_lock` and `RoleFlags`.
#[allow(clippy::type_complexity, reason = "proof-only startup bundle")]
#[verifier::spinoff_prover]
pub(in crate::queues::core) proof fn prepare_mp_growing_protocol<T, S: SlotStorage<T>>(
    head_loc: CellId,
    tail_loc: CellId,
    epoch_loc: CellId,
    head_chunk_id: CellId,
    tail_chunk_loc: CellId,
    slots_len: usize,
    max_pooled: usize,
    pointer: *mut Chunk<T, S>,
    slot_values: Seq<S>,
    tracked initialization: <S as crate::queues::chunk::sealed::Sealed>::Initialization,
    tracked initial_chunk: InitialChunk<T, S>,
    tracked tickets: ProducerTickets,
    tracked head: HeadRight,
    tracked words_seen: ViewSeen,
    tracked entry_right: EntryRight,
    tracked recycler: RecyclerStart<T, S>,
) -> (tracked out: (
    CoreMpProtocol<T, S>,
    MpStartBundle<T, S>,
    PhysicalReader,
    ViewSeen,
))
    requires
        2 <= slots_len <= MAX_SIZE,
        exists |shift: nat| shift <= 30 && slots_len == #[trigger] pow2(shift),
        pointer.addr() != 0,
        slot_values.len() == slots_len,
        S::slots_initialized(slot_values, initialization),
        initial_chunk.binds(head_chunk_id, tail_chunk_loc, pointer, slot_values),
        initial_chunk.entry_location() == entry_right.word().loc(),
        ready_for_mp(tickets, head, words_seen@),
        head.valid(),
        head.word().loc() == head_loc,
        head.positions()[head.tip()] == 0,
        sees_latest(head.word(), words_seen@, head.tip()),
        tickets.valid(),
        tickets.owns_tail(),
        !tickets.positions().bounded,
        tickets.positions().head == head_loc,
        tickets.tail_word().loc() == tail_loc,
        tickets.epoch_word().loc() == epoch_loc,
        tickets.positions().window == 2 * (slots_len as int - 1),
        tickets.positions().tail == 0,
        tickets.positions().epoch == 2 * (slots_len as int - 1),
        tickets.positions().pending.is_none(),
        tickets.visible(words_seen@),
        entry_right.valid(),
        entry_right.owner() == Some(head_loc),
        entry_right.initial_entered(),
        entry_right.entry().is_none(),
        entry_right.start() == 0,
        words_seen@.contains(entry_right.reset_seen()),
        recycler.0@.constant().accepts == live_accepts::<T, S>(true, slots_len, head_loc),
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
            let (proto, bundle, reader, cover) = out;
            let key = proto.shared@.constant();
            &&& proto.shared@.namespace() == mp_live_namespace()
            &&& key.exchange_ns == mp_exchange_namespace()
            &&& key.observer.is_none()
            &&& !key.words.bounded()
            &&& key.words.head() == head_loc
            &&& key.words.tail() == tail_loc
            &&& key.words.epoch() == epoch_loc
            &&& key.words.window() == 2 * (slots_len as int - 1)
            &&& key.chunk_loc == tail_chunk_loc
            &&& key.slots == slots_len
            &&& key.first_pointer == pointer
            &&& key.first_slots == slot_values
            &&& key.ring == Some(recycler.0@)
            &&& key.take_id == Some(recycler.0@.constant().head_owner)
            &&& proto.ring matches Some(r) && r@ == recycler.0@
            &&& proto.max_pooled == max_pooled
            &&& proto.consumer_park.namespace() == mp_consumer_park_namespace()
            &&& proto.consumer_park.constant().live_key == key
            &&& proto.consumer_park.constant().head_chunk == head_chunk_id
            &&& proto.consumer_park.constant().reader_id == reader.id()
            &&& proto.reader_id == reader.id()
            &&& bundle.matches_protocol(proto)
            &&& !reader@.parked
            &&& reader@.at_published_head()
            &&& reader@.published == 0
            &&& !reader@.front_parked
            &&& reader@.seen == cover@
            &&& cover@.contains(reader@.seen)
        }),
{
    let tracked (
        lease, ready, front, chunk_word, published, Ghost(chunk_stamp),
        successor, empty, Ghost(successor_stamp),
    ) = initial_chunk.into_cursors(head_chunk_id, tail_chunk_loc, pointer, slot_values);
    let ghost original = lease;
    let tracked (tail, epoch, Ghost(words), progress, epochs) =
        producer_state_start(tickets, head, words_seen@);
    let tracked pre_rec_seen = words_seen.join(ready).join(published).join(empty);
    let ghost pre_rec = pre_rec_seen@;
    state_later(progress, tail, epochs, epoch, head, words.window() as int, words_seen@, pre_rec);
    let ghost stamp = tickets.positions().tail_stamp;
    assert(tail.hist().value(stamp) == 0);
    assert(0i64 & RESIZING == 0) by (compute);
    let tracked ledger = ChunkGenerations::start(
        chunk_word, tail, chunk_stamp, stamp, pointer, published@, pre_rec, &lease,
    );
    successor.get_timestamp_monotonic(pre_rec, empty@);
    chunk_word.get_timestamp_monotonic(pre_rec, published@);
    tail.get_timestamp_monotonic(pre_rec, words_seen@);
    epoch.get_timestamp_monotonic(pre_rec, words_seen@);
    head.word().get_timestamp_monotonic(pre_rec, words_seen@);
    ThreadView::contains_trans(pre_rec, ready@, original.initialized_at());
    ThreadView::contains_trans(pre_rec, words_seen@, head.word().hist().thread_view(head.tip()));
    ThreadView::contains_trans(
        pre_rec,
        head.word().hist().thread_view(head.tip()),
        tail.hist().thread_view(stamp),
    );
    producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_rec);

    let tracked (ring, take, give, rec_seen) = recycler;
    let tracked seen_rec = pre_rec_seen.join(rec_seen);
    let ghost pre_life = seen_rec@;
    let tracked vac_seen = S::vacancy_seen(&initialization);
    let tracked mut seen = seen_rec.join(vac_seen);
    let ghost post_vac_join = seen@;
    S::initial_vacancies(original.chunk_value().slot_values(), initialization);
    let tracked (life, consumer_share, reader_var, Ghost(key)) =
        S::begin_vacant_life::<LiveLease<T, S>>(
            original.chunk_value().slot_values(),
            initialization,
            (Some(lease), Ghost(original)),
            0,
            &mut seen,
        );
    ThreadView::contains_trans(seen@, post_vac_join, pre_life);
    ThreadView::contains_trans(seen@, pre_life, pre_rec);
    ThreadView::contains_trans(seen@, pre_rec, words_seen@);
    ThreadView::contains_trans(seen@, words_seen@, entry_right.reset_seen());
    entry_right.word().get_timestamp_monotonic(seen@, entry_right.reset_seen());
    ThreadView::contains_trans(seen@, pre_rec, ledger.base());
    ThreadView::contains_trans(seen@, pre_rec, original.initialized_at());
    ThreadView::contains_trans(seen@, pre_rec, tail.hist().thread_view(progress.tip()));
    ThreadView::contains_trans(seen@, pre_rec, head.word().hist().thread_view(head.tip()));
    ThreadView::contains_trans(seen@, pre_life, take@.view);
    ThreadView::contains_trans(seen@, pre_life, give@.view);
    tail.get_timestamp_monotonic(seen@, pre_rec);
    epoch.get_timestamp_monotonic(seen@, pre_rec);
    head.word().get_timestamp_monotonic(seen@, pre_rec);
    chunk_word.get_timestamp_monotonic(seen@, pre_rec);
    successor.get_timestamp_monotonic(seen@, pre_rec);
    assert forall |i: usize| i < slots_len && #[trigger] life.vacated.contains_key(i) implies
        seen@.contains(life.vacated[i].seen) by {
        life.slot_words(i);
    };
    let ghost generation = ledger.generation_at(progress.tip());
    let tracked (live_shared, budget, observer, floor, consumer_tok, first_gen_receipt, _witness) =
        start_live_growing(
            words,
            tail_chunk_loc,
            slots_len as nat,
            generation,
            pointer,
            original.chunk_value().slot_values(),
            ring@,
            mp_exchange_namespace(),
            mp_live_namespace(),
            false,
            false,
            tail,
            progress,
            epoch,
            epochs,
            head,
            chunk_word,
            ledger,
            take,
            successor,
            successor_stamp,
            key,
            (Some(original), Ghost(original)),
            consumer_share.id(),
            life,
            seen,
        );
    let ghost live_key = live_shared.constant();
    let tracked cursor = MpConsumerCursor {
        head_tok: consumer_tok,
        share: Some(consumer_share),
        reader: reader_var,
        entry: Some(entry_right),
        give: Some(give),
        head_chunk: Some(front),
        gen_receipt: first_gen_receipt,
        expected: None, vacancy: None,
    };
    assert(mp_consumer_active(live_key, head_chunk_id, cursor, None, seen@, false));
    let tracked (consumer_park, phys_reader, cover) =
        new_mp_consumer_park(live_key, head_chunk_id, cursor, seen);
    let tracked shared = Shared::new(live_shared);
    let tracked bundle_shared = Shared::clone(&shared);
    let tracked bundle_ring = Shared::clone(&ring);
    let ghost reader_id = phys_reader.id();
    let tracked proto = CoreMpProtocol {
        shared,
        ring: Some(ring),
        consumer_park,
        reader_id,
        max_pooled,
    };
    let tracked bundle = MpStartBundle {
        shared: bundle_shared,
        ring: Some(bundle_ring),
        budget,
        observer,
        floor,
        seen,
    };
    (proto, bundle, phys_reader, cover)
}

/// Builds the complete bounded live-MP protocol, startup bundle, and parked consumer reader
/// inside `Core::build` while `Core` retains its stationary first `InitialChunk`.
#[allow(clippy::type_complexity, reason = "proof-only startup bundle")]
#[verifier::spinoff_prover]
pub(in crate::queues::core) proof fn prepare_mp_bounded_protocol<T, S: SlotStorage<T>>(
    head_loc: CellId,
    tail_loc: CellId,
    epoch_loc: CellId,
    head_chunk_id: CellId,
    tail_chunk_loc: CellId,
    capacity: usize,
    slots_len: usize,
    pointer: *mut Chunk<T, S>,
    slot_values: Seq<S>,
    tracked initialization: <S as crate::queues::chunk::sealed::Sealed>::Initialization,
    tracked initial_chunk: &InitialChunk<T, S>,
    tracked tickets: ProducerTickets,
    tracked head: HeadRight,
    tracked words_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
) -> (tracked out: (
    CoreMpProtocol<T, S>,
    MpStartBundle<T, S>,
    PhysicalReader,
    ViewSeen,
))
    requires
        0 < capacity < slots_len,
        2 <= slots_len <= MAX_SIZE,
        exists |shift: nat| shift <= 30 && slots_len == #[trigger] pow2(shift),
        pointer.addr() != 0,
        slot_values.len() == slots_len,
        S::slots_initialized(slot_values, initialization),
        initial_chunk.binds(head_chunk_id, tail_chunk_loc, pointer, slot_values),
        initial_chunk.seen() == allocation_seen@,
        ready_for_mp(tickets, head, words_seen@),
        head.valid(),
        head.word().loc() == head_loc,
        head.positions()[head.tip()] == 0,
        sees_latest(head.word(), words_seen@, head.tip()),
        tickets.valid(),
        tickets.owns_tail(),
        tickets.positions().bounded,
        tickets.positions().head == head_loc,
        tickets.tail_word().loc() == tail_loc,
        tickets.epoch_word().loc() == epoch_loc,
        tickets.positions().window as int == 2 * capacity as int,
        tickets.positions().tail == 0,
        tickets.positions().epoch == tickets.positions().window,
        tickets.positions().pending.is_none(),
        tickets.visible(words_seen@),
    ensures
        ({
            let (proto, bundle, reader, cover) = out;
            let key = proto.shared@.constant();
            &&& proto.shared@.namespace() == mp_live_namespace()
            &&& key.exchange_ns == mp_exchange_namespace()
            &&& key.observer.is_none()
            &&& key.words.bounded()
            &&& key.words.head() == head_loc
            &&& key.words.tail() == tail_loc
            &&& key.words.epoch() == epoch_loc
            &&& key.words.window() as int == 2 * capacity as int
            &&& key.chunk_loc == tail_chunk_loc
            &&& key.slots == slots_len
            &&& key.first_pointer == pointer
            &&& key.first_slots == slot_values
            &&& key.bounded_chunk == Some(initial_chunk.tail_word())
            &&& key.bounded_lease == Some(initial_chunk.lease())
            &&& key.ring.is_none()
            &&& key.take_id.is_none()
            &&& proto.ring.is_none()
            &&& proto.max_pooled == 0
            &&& proto.consumer_park.namespace() == mp_consumer_park_namespace()
            &&& proto.consumer_park.constant().live_key == key
            &&& proto.consumer_park.constant().head_chunk == head_chunk_id
            &&& proto.consumer_park.constant().reader_id == reader.id()
            &&& proto.reader_id == reader.id()
            &&& bundle.matches_protocol(proto)
            &&& !reader@.parked
            &&& reader@.at_published_head()
            &&& reader@.published == 0
            &&& !reader@.front_parked
            &&& reader@.seen == cover@
            &&& cover@.contains(reader@.seen)
        }),
{
    initial_chunk.expose_binds(head_chunk_id, tail_chunk_loc, pointer, slot_values);
    let ghost original = initial_chunk.lease();
    let ghost chunk_word = initial_chunk.tail_word();
    let ghost chunk_stamp = initial_chunk.tail_stamp();
    let tracked tail_view = initial_chunk.tail_view_copy();
    let tracked (tail, epoch, Ghost(words), progress, epochs) =
        producer_state_start(tickets, head, words_seen@);
    let tracked pre_life_seen = words_seen.join(allocation_seen).join(tail_view);
    let ghost pre_life = pre_life_seen@;
    state_later(progress, tail, epochs, epoch, head, words.window() as int, words_seen@, pre_life);
    let ghost stamp = tickets.positions().tail_stamp;
    assert(tail.hist().value(stamp) == 0);
    assert(0i64 & RESIZING == 0) by (compute);
    ThreadView::contains_trans(pre_life, allocation_seen@, original.initialized_at());
    let tracked ledger = ChunkGenerations::start_ghost(
        chunk_word, tail, chunk_stamp, stamp, pointer, tail_view@, pre_life, original,
    );
    chunk_word.get_timestamp_monotonic(pre_life, tail_view@);
    tail.get_timestamp_monotonic(pre_life, words_seen@);
    epoch.get_timestamp_monotonic(pre_life, words_seen@);
    head.word().get_timestamp_monotonic(pre_life, words_seen@);
    ThreadView::contains_trans(pre_life, words_seen@, head.word().hist().thread_view(head.tip()));
    ThreadView::contains_trans(
        pre_life,
        head.word().hist().thread_view(head.tip()),
        tail.hist().thread_view(stamp),
    );
    producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_life);

    let tracked vac_seen = S::vacancy_seen(&initialization);
    let tracked mut seen = pre_life_seen.join(vac_seen);
    let ghost post_vac_join = seen@;
    S::initial_vacancies(original.chunk_value().slot_values(), initialization);
    let tracked (life, consumer_share, reader_var, Ghost(key)) =
        S::begin_vacant_life::<LiveLease<T, S>>(
            original.chunk_value().slot_values(),
            initialization,
            (None, Ghost(original)),
            0,
            &mut seen,
        );
    ThreadView::contains_trans(seen@, post_vac_join, pre_life);
    ThreadView::contains_trans(seen@, pre_life, ledger.base());
    ThreadView::contains_trans(seen@, pre_life, original.initialized_at());
    ThreadView::contains_trans(seen@, pre_life, tail.hist().thread_view(progress.tip()));
    ThreadView::contains_trans(seen@, pre_life, head.word().hist().thread_view(head.tip()));
    tail.get_timestamp_monotonic(seen@, pre_life);
    epoch.get_timestamp_monotonic(seen@, pre_life);
    head.word().get_timestamp_monotonic(seen@, pre_life);
    chunk_word.get_timestamp_monotonic(seen@, pre_life);
    assert forall |i: usize| i < slots_len && #[trigger] life.vacated.contains_key(i) implies
        seen@.contains(life.vacated[i].seen) by {
        life.slot_words(i);
    };
    let tracked (live_shared, budget, observer, floor, consumer_tok, first_gen_receipt, _witness) =
        start_live_bounded(
            words,
            tail_chunk_loc,
            slots_len as nat,
            chunk_stamp,
            pointer,
            original.chunk_value().slot_values(),
            chunk_word,
            mp_exchange_namespace(),
            mp_live_namespace(),
            false,
            false,
            tail,
            progress,
            epoch,
            epochs,
            head,
            ledger,
            key,
            (None, Ghost(original)),
            consumer_share.id(),
            life,
            seen,
        );
    let ghost live_key = live_shared.constant();
    let tracked cursor = MpConsumerCursor {
        head_tok: consumer_tok,
        share: Some(consumer_share),
        reader: reader_var,
        entry: None,
        give: None,
        head_chunk: None,
        gen_receipt: first_gen_receipt,
        expected: None, vacancy: None,
    };
    assert(mp_consumer_active(live_key, head_chunk_id, cursor, None, seen@, false));
    let tracked (consumer_park, phys_reader, cover) =
        new_mp_consumer_park(live_key, head_chunk_id, cursor, seen);
    let tracked shared = Shared::new(live_shared);
    let tracked bundle_shared = Shared::clone(&shared);
    let ghost reader_id = phys_reader.id();
    let tracked proto = CoreMpProtocol {
        shared,
        ring: None,
        consumer_park,
        reader_id,
        max_pooled: 0,
    };
    let tracked bundle = MpStartBundle {
        shared: bundle_shared,
        ring: None,
        budget,
        observer,
        floor,
        seen,
    };
    (proto, bundle, phys_reader, cover)
}

} // verus!
