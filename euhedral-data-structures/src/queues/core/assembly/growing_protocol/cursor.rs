// verus: proven
//! Parked growing single-producer cursor custody, authenticated by `WriterState::cursor_park`.

use crate::queues::chunk::empty_slots::sealed::physical_cells;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::spsc_ops_types::{SpscTicketInstance, SpscWriterToken};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::storage::PointsTo;
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::chunk_window::SideRight;
use crate::queues::verus::entry_markers::{ActiveClaim, MarkerInvariant};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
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

/// Disjoint invariant namespace for the growing single-producer cursor parking cell.
pub(in crate::queues) open spec fn cursor_park_namespace() -> int {
    19
}

/// Immutable wiring linking a parked growing producer cursor to its Core and invariants.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct CursorParkKey<T, S: SlotStorage<T>> {
    pub phantom: core::marker::PhantomData<(T, S)>,
    pub head: CellId,
    pub tail_chunk: CellId,
    pub waiting_id: CellId,
    pub slots: usize,
    pub writer_meta: Loc,
    pub ring_head_owner: Loc,
    pub park_token: Loc,
    pub first_marker: (CellId, nat),
    pub entry_ns: int,
}

/// Exclusive growing-producer resources held while active and parked when idle.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct ProducerCursor<T, S: SlotStorage<T>> {
    pub tracked share: Frac<ChunkLease<T, S>>,
    pub tracked tail_word: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost tail_stamp: nat,
    pub tracked next_word: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost next_stamp: nat,
    pub tracked waiting: PointsTo<bool>,
    pub tracked marker: Shared<MarkerInvariant>,
    pub tracked active: ActiveClaim,
    pub tracked wmeta: SpscWriterToken<S>,
    pub tracked instance: SpscTicketInstance,
    pub tracked take: SideRight,
    pub ghost seen: ThreadView,
}

impl<T, S: SlotStorage<T>> ProducerCursor<T, S> {
    pub(in crate::queues) open spec fn valid_for(
        &self,
        key: CursorParkKey<T, S>,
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
        &&& self.waiting.id() == key.waiting_id
        &&& *self.waiting.value() == !wm.entered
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

    /// Strengthens the covering view of a valid cursor.
    pub(in crate::queues) proof fn valid_later(
        &self, key: CursorParkKey<T, S>, before: ThreadView, after: ThreadView,
    )
        requires self.valid_for(key, before), after.contains(before),
        ensures self.valid_for(key, after),
    {
        ThreadView::contains_trans(after, before, self.seen);
    }

    /// Ties the parked producer cursor to the handle's `EntryCache` across drop and re-checkout.
    pub(in crate::queues) open spec fn matches_entry(
        &self,
        key: CursorParkKey<T, S>,
        cache: EntryCache,
    ) -> bool {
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
}

pub(in crate::queues) type CursorParkState<T, S> = (
    GhostVarAuth<Option<(ThreadView, EntryCache)>>,
    Option<ViewAt<ProducerCursor<T, S>>>,
);

pub(in crate::queues) struct CursorParkPred;

impl<T, S: SlotStorage<T>> InvariantPredicate<CursorParkKey<T, S>, CursorParkState<T, S>>
    for CursorParkPred
{
    closed spec fn inv(key: CursorParkKey<T, S>, state: CursorParkState<T, S>) -> bool {
        let (auth, parked) = state;
        &&& auth.id() == key.park_token
        &&& auth@.is_some() == parked.is_some()
        &&& parked matches Some(wrapped) ==> {
            &&& auth@ matches Some((v, cache))
            &&& v == wrapped.thread_view()
            &&& wrapped.value().valid_for(key, wrapped.thread_view())
            &&& wrapped.value().matches_entry(key, cache)
        }
    }
}

pub(in crate::queues) type CursorParkInvariant<T, S> =
    ObjectiveInvariant<CursorParkKey<T, S>, CursorParkState<T, S>, CursorParkPred>;

/// The writer supplies the exact idle token for the final active chunk.
pub(in crate::queues) proof fn withdraw_producer<T, S: SlotStorage<T>>(
    tracked park: CursorParkInvariant<T, S>,
    tracked token: GhostVar<Option<(ThreadView, EntryCache)>>,
    tracked seen: ViewSeen,
) -> (tracked cursor: ProducerCursor<T, S>)
    requires
        token.id() == park.constant().park_token,
        token@ matches Some((pv, _)) && seen@.contains(pv),
    ensures cursor.valid_for(park.constant(), seen@),
    opens_invariants [park.namespace()]
{
    let key = park.constant();
    let tracked (auth, payload) = park.into_inner();
    auth.agree(&token);
    let tracked wrapped = payload.tracked_unwrap();
    let pv = wrapped.thread_view();
    let tracked cursor = wrapped.into_inner(seen);
    cursor.valid_later(key, pv, seen@);
    cursor
}

/// Creates the parked-cursor invariant from a pre-allocated park token authority.
pub(in crate::queues) proof fn new_cursor_park_with_token<T, S: SlotStorage<T>>(
    head: CellId,
    tail_chunk: CellId,
    waiting_id: CellId,
    slots: usize,
    writer_meta: Loc,
    ring_head_owner: Loc,
    first_marker: (CellId, nat),
    entry_ns: int,
    cache: EntryCache,
    tracked mut park_auth: GhostVarAuth<Option<(ThreadView, EntryCache)>>,
    tracked mut park_token: GhostVar<Option<(ThreadView, EntryCache)>>,
    tracked cursor: ProducerCursor<T, S>,
    tracked view: ViewSeen,
) -> (tracked out: (
    CursorParkInvariant<T, S>,
    GhostVar<Option<(ThreadView, EntryCache)>>,
    ViewSeen,
))
    requires
        park_auth.id() == park_token.id(),
        ({
            let key = CursorParkKey {
                phantom: core::marker::PhantomData,
                head, tail_chunk, waiting_id, slots, writer_meta, ring_head_owner,
                park_token: park_auth.id(), first_marker, entry_ns,
            };
            &&& cursor.valid_for(key, view@)
            &&& cursor.matches_entry(key, cache)
        }),
    ensures
        out.0.namespace() == cursor_park_namespace(),
        out.0.constant().head == head,
        out.0.constant().tail_chunk == tail_chunk,
        out.0.constant().waiting_id == waiting_id,
        out.0.constant().slots == slots,
        out.0.constant().writer_meta == writer_meta,
        out.0.constant().ring_head_owner == ring_head_owner,
        out.0.constant().first_marker == first_marker,
        out.0.constant().entry_ns == entry_ns,
        out.0.constant().park_token == park_auth.id(),
        out.1.id() == park_auth.id(),
        out.1@ == Some((out.2@, cache)),
        out.2@.contains(view@),
{
    let tracked (wrapped, seen) = ViewAt::new_incl(cursor, view);
    park_auth.update(&mut park_token, Some((wrapped.thread_view(), cache)));
    let ghost key = CursorParkKey::<T, S> {
        phantom: core::marker::PhantomData,
        head, tail_chunk, waiting_id, slots, writer_meta, ring_head_owner,
        park_token: park_auth.id(), first_marker, entry_ns,
    };
    ThreadView::contains_trans(seen@, view@, wrapped.value().seen);
    let tracked inv = CursorParkInvariant::new(key, (park_auth, Some(wrapped)), cursor_park_namespace());
    (inv, park_token, seen)
}

/// Unparks the exclusive growing producer cursor using the token from `WriterState::cursor_park`.
pub(in crate::queues) proof fn unpark_cursor<T, S: SlotStorage<T>>(
    tracked park: &CursorParkInvariant<T, S>,
    tracked token: &mut GhostVar<Option<(ThreadView, EntryCache)>>,
    tracked view: ViewSeen,
    tracked credit: OpenInvariantCredit,
) -> (tracked cursor: ProducerCursor<T, S>)
    requires
        old(token).id() == park.constant().park_token,
        old(token)@ matches Some((parked_view, _)) && view@.contains(parked_view),
    ensures
        final(token).id() == old(token).id(),
        final(token)@.is_none(),
        cursor.valid_for(park.constant(), view@),
        cursor.matches_entry(park.constant(), old(token)@.unwrap().1),
    opens_invariants [park.namespace()]
{
    let tracked mut wrapped_opt: Option<ViewAt<ProducerCursor<T, S>>> = None;
    open_atomic_invariant_in_proof!(credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        auth.agree(token);
        wrapped_opt = parked;
        auth.update(token, None);
        state = (auth, None);
    });
    let tracked wrapped = wrapped_opt.tracked_unwrap();
    let ghost wrapped_view = wrapped.thread_view();
    let tracked cursor = wrapped.into_inner(view);
    cursor.valid_later(park.constant(), wrapped_view, view@);
    cursor
}

/// Re-parks the exclusive growing producer cursor and updates `WriterState::cursor_park`.
pub(in crate::queues) proof fn park_cursor<T, S: SlotStorage<T>>(
    tracked park: &CursorParkInvariant<T, S>,
    tracked token: &mut GhostVar<Option<(ThreadView, EntryCache)>>,
    tracked cursor: ProducerCursor<T, S>,
    cache: EntryCache,
    tracked view: &mut ViewSeen,
    tracked credit: OpenInvariantCredit,
)
    requires
        old(token).id() == park.constant().park_token,
        old(token)@.is_none(),
        cursor.valid_for(park.constant(), old(view)@),
        cursor.matches_entry(park.constant(), cache),
    ensures
        final(token).id() == old(token).id(),
        final(token)@ == Some((final(view)@, cache)),
        final(view)@.contains(old(view)@),
    opens_invariants [park.namespace()]
{
    let ghost before = view@;
    let tracked (wrapped, next_seen) = ViewAt::new_incl(cursor, *view);
    *view = next_seen;
    wrapped.value().valid_later(park.constant(), before, next_seen@);
    open_atomic_invariant_in_proof!(credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        auth.agree(token);
        assert(parked.is_none());
        auth.update(token, Some((wrapped.thread_view(), cache)));
        state = (auth, Some(wrapped));
    });
}

} // verus!
