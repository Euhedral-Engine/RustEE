// verus: proven
//! Parked growing single-consumer cursor custody (namespace 24), coupled to `GrowingSpscParts`.

use crate::queues::chunk::empty_slots::sealed::physical_cells;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::spsc_consumer::proof::SpscHeldFront;
use crate::queues::chunk::spsc_ops_types::{SpscReaderToken, SpscShared, SpscTicketInstance};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::consumer_reader::FrontClaim;
use crate::queues::core::storage::PointsTo;
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
use crate::queues::verus::chunk_window::SideRight;
use crate::queues::verus::entry_markers::{EntrySeen, MarkerInvariant};
use crate::queues::verus::growing_spsc::consumer::{
    growing_park_consumer, growing_unpark_consumer,
};
use crate::queues::verus::growing_spsc::{
    GrowingSpscKey, GrowingSpscParts, growing_spsc_valid, spsc_growing, spsc_into_growing,
};
use crate::queues::verus::spsc_front_park::ParkedFrontEntry;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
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
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;

/// Disjoint invariant namespace for the growing single-consumer cursor parking cell.
pub(in crate::queues) open spec fn consumer_park_namespace() -> int {
    24
}

/// Immutable wiring linking a parked growing consumer cursor to its Core and invariants.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct ConsumerParkKey<T, S: SlotStorage<T>> {
    pub phantom: core::marker::PhantomData<(T, S)>,
    pub head: CellId,
    pub head_chunk: CellId,
    pub slots: usize,
    pub reader_meta: Loc,
    pub ring_tail_owner: Loc,
    pub park_token: Loc,
    pub entry_ns: int,
    pub registry: InstanceId,
}

/// Active SPSC consumer cursor + optional claimed front, bundled in a tracked struct for `&mut` mutation.
#[allow(
    dead_code,
    reason = "erased SPSC consumer front vanishes from native code"
)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpscActiveFront<T, S: SlotStorage<T>> {
    pub tracked cursor: Option<ConsumerCursor<T, S>>,
    pub tracked held: Option<SpscHeldFront<T, S>>,
}

/// Exclusive growing-consumer resources held while active and parked when idle.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct ConsumerCursor<T, S: SlotStorage<T>> {
    pub tracked head_chunk: PointsTo<*mut Chunk<T, S>>,
    pub tracked share: Frac<ChunkLease<T, S>>,
    pub tracked marker: Shared<MarkerInvariant>,
    pub tracked entry_seen: EntrySeen,
    pub tracked rmeta: SpscReaderToken<S>,
    pub tracked instance: SpscTicketInstance,
    pub tracked give: SideRight,
    pub ghost seen: ThreadView,
}

impl<T, S: SlotStorage<T>> ConsumerCursor<T, S> {
    pub(in crate::queues) open spec fn valid_for(
        &self,
        key: ConsumerParkKey<T, S>,
        cover: ThreadView,
    ) -> bool {
        let lease = self.share.resource();
        let slots = lease.chunk_value().slot_values();
        let rm = self.rmeta@;
        &&& self.share.frac() == (1 as real) / (2 as real)
        &&& self.share.id() == rm.share_id
        &&& lease.binds(lease.pointer())
        &&& lease.pointer().addr() != 0
        &&& lease.chunk_value().terminal_empty()
        &&& lease.chunk_value().recycle_view().is_none()
        &&& slots.len() == key.slots
        &&& self.head_chunk.id() == key.head_chunk
        &&& *self.head_chunk.value() == lease.pointer()
        &&& self.marker@.namespace() == key.entry_ns
        &&& self.marker@.constant().head == key.head
        &&& self.marker@.constant().claim == rm.marker_claim
        &&& self.marker@.constant().activation.0 == lease.chunk_value().entry_location()
        &&& self.marker@.constant().bound.is_some()
        &&& self.marker@.constant().bound_loc() == Some(rm.entry_bound)
        &&& self.marker@.constant().bound_start() == 2 * rm.life_key.first
        &&& self.marker@.constant().bound_initial_entered() == (rm.generation == 0)
        &&& self.entry_seen.of(self.marker@)
        &&& self.rmeta.id() == key.reader_meta
        &&& rm.instance == self.instance
        &&& rm.life_key.cells == physical_cells(slots, |s: S| s.link_location())
        &&& rm.life_key.vacant == S::spsc_vacant(slots)
        &&& rm.life_key.records == S::spsc_records(slots)
        &&& rm.life_key.link_records == S::spsc_link_records(slots)
        &&& self.give.id() == key.ring_tail_owner
        &&& !self.give@.pending
        &&& self.seen.contains(lease.initialized_at())
        &&& self.seen.contains(self.give@.view)
        &&& self.seen.contains(self.entry_seen@)
        &&& self.seen.contains(self.marker@.constant().bound_reset_seen())
        &&& self.seen.contains(rm.life_key.initial)
        &&& cover.contains(self.seen)
    }

    pub(in crate::queues) proof fn valid_later(
        &self, key: ConsumerParkKey<T, S>, before: ThreadView, after: ThreadView,
    )
        requires self.valid_for(key, before), after.contains(before),
        ensures self.valid_for(key, after),
    {
        ThreadView::contains_trans(after, before, self.seen);
    }
}

pub(in crate::queues) type ConsumerParkPayload<T, S> = (
    ConsumerCursor<T, S>,
    Option<ParkedFrontEntry<
        <S as crate::queues::chunk::front_selection::FrontWord>::FrontReadable,
        <S as crate::queues::chunk::front_selection::FrontWord>::Record,
        <S as crate::queues::chunk::LinkWord>::MarkerWord,
    >>,
);

pub(in crate::queues) type ConsumerParkState<T, S> = (
    GhostVarAuth<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    Option<ViewAt<ConsumerParkPayload<T, S>>>,
);

pub struct ConsumerParkPred;

impl<T, S: SlotStorage<T>> InvariantPredicate<ConsumerParkKey<T, S>, ConsumerParkState<T, S>>
    for ConsumerParkPred
{
    closed spec fn inv(key: ConsumerParkKey<T, S>, state: ConsumerParkState<T, S>) -> bool {
        let (auth, parked) = state;
        &&& auth.id() == key.park_token
        &&& auth@.is_some() == parked.is_some()
        &&& parked matches Some(wrapped) ==> {
            &&& auth@ matches Some((pv, parked_claim))
            &&& pv == wrapped.thread_view()
            &&& wrapped.value().0.valid_for(key, wrapped.thread_view())
            &&& wrapped.value().0.rmeta@.pending_handoff.is_none()
            &&& wrapped.value().0.rmeta@.taken_vacancy.is_none()
            &&& wrapped.value().1.is_some() == parked_claim.is_some()
            &&& match (wrapped.value().1, parked_claim) {
                (Some(entry), Some((t, fc))) => {
                    &&& entry.ticket == t
                    &&& S::spsc_parked_front_valid(
                        wrapped.value().0.share.resource().chunk_value().slot_values(),
                        key.registry, fc, wrapped.thread_view(), entry,
                    )
                }
                (None, None) => true,
                _ => false,
            }
        }
    }
}

pub(in crate::queues) type ConsumerParkInvariant<T, S> =
    ObjectiveInvariant<ConsumerParkKey<T, S>, ConsumerParkState<T, S>, ConsumerParkPred>;

/// The exclusive destructor takes both the cursor and any front claim
/// parked with it. The publication journal alone cannot supply that claim.
pub(in crate::queues) proof fn withdraw_consumer<T, S: SlotStorage<T>>(
    tracked park: ConsumerParkInvariant<T, S>,
    tracked token: GhostVar<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    tracked seen: ViewSeen,
) -> (tracked out: ConsumerParkPayload<T, S>)
    requires
        token.id() == park.constant().park_token,
        token@ matches Some((pv, _)) && seen@.contains(pv),
    ensures
        out.0.valid_for(park.constant(), seen@),
        match (token@.unwrap().1, out.1) {
            (Some((t, fc)), Some(entry)) => {
                &&& entry.ticket == t
                &&& S::spsc_parked_front_valid(
                    out.0.share.resource().chunk_value().slot_values(), park.constant().registry,
                    fc, seen@, entry,
                )
            },
            (None, None) => true,
            _ => false,
        },
    opens_invariants [park.namespace()]
{
    let key = park.constant();
    let tracked (auth, payload) = park.into_inner();
    auth.agree(&token);
    let tracked wrapped = payload.tracked_unwrap();
    let pv = wrapped.thread_view();
    let tracked out = wrapped.into_inner(seen);
    out.0.valid_later(key, pv, seen@);
    if out.1.is_some() {
        let ghost entry = out.1.unwrap();
        S::spsc_parked_front_valid_later(
            out.0.share.resource().chunk_value().slot_values(), key.registry, token@.unwrap().1.unwrap().1,
            pv, seen@, entry,
        );
    }
    out
}

/// Parks the initial growing consumer cursor and updates `GrowingSpscParts` + `PhysicalReader`
/// before sharing the invariants.
pub(in crate::queues) proof fn new_consumer_park_with_parts<T, S: SlotStorage<T>>(
    head: CellId,
    head_chunk: CellId,
    slots: usize,
    reader_meta: Loc,
    ring_tail_owner: Loc,
    entry_ns: int,
    registry: InstanceId,
    gkey: GrowingSpscKey<S::Record, S::MarkerWord>,
    tracked parts: GrowingSpscParts<S::Record, S::Vacancy, S::MarkerWord>,
    tracked reader: &mut PhysicalReader,
    tracked mut park_auth: GhostVarAuth<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    tracked cursor: ConsumerCursor<T, S>,
    tracked view: ViewSeen,
) -> (tracked out: (
    ConsumerParkInvariant<T, S>,
    GrowingSpscParts<S::Record, S::Vacancy, S::MarkerWord>,
    ViewSeen,
))
    requires
        growing_spsc_valid(gkey, parts),
        old(reader).id() == gkey.reader,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.claimed(),
        !old(reader)@.taken,
        old(reader)@.ticket == old(reader)@.published,
        park_auth.id() == gkey.consumer_park,
        view@.contains(old(reader)@.seen),
        cursor.rmeta@.pending_handoff.is_none(),
        cursor.rmeta@.taken_vacancy.is_none(),
        ({
            let key = ConsumerParkKey {
                phantom: core::marker::PhantomData,
                head, head_chunk, slots, reader_meta, ring_tail_owner,
                park_token: park_auth.id(), entry_ns, registry,
            };
            cursor.valid_for(key, view@)
        }),
    ensures
        out.0.namespace() == consumer_park_namespace(),
        out.0.constant().head == head,
        out.0.constant().head_chunk == head_chunk,
        out.0.constant().slots == slots,
        out.0.constant().reader_meta == reader_meta,
        out.0.constant().ring_tail_owner == ring_tail_owner,
        out.0.constant().park_token == park_auth.id(),
        out.0.constant().entry_ns == entry_ns,
        out.0.constant().registry == registry,
        growing_spsc_valid(gkey, out.1),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published,
            claim: None,
            loan_floor: None,
            front_parked: false,
            seen: out.2@,
            ..old(reader)@
        }),
        out.2@.contains(view@),
{
    let ghost before = view@;
    let tracked payload: ConsumerParkPayload<T, S> = (cursor, None);
    let tracked (wrapped, seen) = ViewAt::new_incl(payload, view);
    ThreadView::contains_trans(seen@, before, old(reader)@.seen);
    let ghost key = ConsumerParkKey::<T, S> {
        phantom: core::marker::PhantomData,
        head, head_chunk, slots, reader_meta, ring_tail_owner,
        park_token: park_auth.id(), entry_ns, registry,
    };
    wrapped.value().0.valid_later(key, before, seen@);
    let tracked next_parts = growing_park_consumer(gkey, parts, reader, &mut park_auth, seen@);
    assert(park_auth.id() == key.park_token);
    assert(park_auth@ == Some((seen@, None::<(int, FrontClaim)>)));
    assert(wrapped.thread_view() == seen@);
    assert(wrapped.value().0.valid_for(key, seen@));
    assert(wrapped.value().1.is_none());
    assert(ConsumerParkPred::inv(key, (park_auth, Some(wrapped))));
    let tracked inv = ConsumerParkInvariant::new(key, (park_auth, Some(wrapped)), consumer_park_namespace());
    (inv, next_parts, seen)
}

/// Unparks the exclusive growing consumer cursor and optional parked front (opens ns 24 outer -> ns 3 inner).
pub(in crate::queues) proof fn unpark_consumer_cursor<T, S: SlotStorage<T>>(
    tracked park: &ConsumerParkInvariant<T, S>,
    tracked shared: &SpscShared<S>,
    tracked reader: &mut PhysicalReader,
    tracked view: ViewSeen,
    tracked park_credit: OpenInvariantCredit,
    tracked shared_credit: OpenInvariantCredit,
) -> (tracked payload: ConsumerParkPayload<T, S>)
    requires
        !shared.is_bounded(),
        park.namespace() != shared.namespace(),
        park.constant().park_token == shared.growing_key().consumer_park,
        old(reader).id() == shared.growing_key().reader,
        !old(reader)@.loaned(),
        view@.contains(old(reader)@.seen),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@.claimed() == old(reader)@.front_parked,
        !final(reader)@.front_parked,
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published + (if old(reader)@.front_parked { 1int } else { 0int }),
            claim: final(reader)@.claim,
            loan_floor: Some((0, view@)),
            front_parked: false,
            seen: view@,
            ..old(reader)@
        }),
        payload.0.valid_for(park.constant(), view@),
        payload.0.rmeta@.pending_handoff.is_none(),
        payload.0.rmeta@.taken_vacancy.is_none(),
        payload.1.is_some() == old(reader)@.front_parked,
        payload.1 matches Some(entry) ==> {
            &&& entry.ticket == old(reader)@.published
            &&& S::spsc_parked_front_valid(
                payload.0.share.resource().chunk_value().slot_values(),
                park.constant().registry,
                final(reader)@.claim.unwrap(),
                view@,
                entry,
            )
        },
    opens_invariants [park.namespace(), shared.namespace()]
{
    let tracked mut wrapped_opt: Option<ViewAt<ConsumerParkPayload<T, S>>> = None;
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        open_atomic_invariant_in_proof!(shared_credit => shared.objective().inner() => spsc => {
            let tracked parts = spsc_into_growing(spsc, shared.spsc_key());
            let tracked next = growing_unpark_consumer(
                shared.growing_key(), parts, reader, &mut auth, view@,
            );
            spsc = spsc_growing(shared.growing_key(), next);
        });
        wrapped_opt = parked;
        state = (auth, None);
    });
    let tracked wrapped = wrapped_opt.tracked_unwrap();
    let ghost wrapped_view = wrapped.thread_view();
    let tracked (cursor, front_opt) = wrapped.into_inner(view);
    cursor.valid_later(park.constant(), wrapped_view, view@);
    if front_opt.is_some() {
        S::spsc_parked_front_valid_later(
            cursor.share.resource().chunk_value().slot_values(),
            park.constant().registry,
            reader@.claim.unwrap(),
            wrapped_view,
            view@,
            front_opt.unwrap(),
        );
    }
    (cursor, front_opt)
}

/// Re-parks the exclusive growing consumer cursor and optional claimed front (opens ns 24 outer -> ns 3 inner).
pub(in crate::queues) proof fn park_consumer_cursor<T, S: SlotStorage<T>>(
    tracked park: &ConsumerParkInvariant<T, S>,
    tracked shared: &SpscShared<S>,
    tracked reader: &mut PhysicalReader,
    tracked cursor: ConsumerCursor<T, S>,
    tracked front_opt: Option<ParkedFrontEntry<S::FrontReadable, S::Record, S::MarkerWord>>,
    tracked view: &mut ViewSeen,
    tracked park_credit: OpenInvariantCredit,
    tracked shared_credit: OpenInvariantCredit,
)
    requires
        !shared.is_bounded(),
        park.namespace() != shared.namespace(),
        park.constant().park_token == shared.growing_key().consumer_park,
        old(reader).id() == shared.growing_key().reader,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.taken,
        old(reader)@.claimed() == front_opt.is_some(),
        old(reader)@.ticket == old(reader)@.published + (if front_opt.is_some() { 1int } else { 0int }),
        old(view)@.contains(old(reader)@.seen),
        cursor.valid_for(park.constant(), old(view)@),
        cursor.rmeta@.pending_handoff.is_none(),
        cursor.rmeta@.taken_vacancy.is_none(),
        front_opt matches Some(entry) ==> {
            &&& entry.ticket == old(reader)@.published
            &&& S::spsc_parked_front_valid(
                cursor.share.resource().chunk_value().slot_values(),
                park.constant().registry,
                old(reader)@.claim.unwrap(),
                old(view)@,
                entry,
            )
        },
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published,
            claim: None,
            loan_floor: None,
            front_parked: front_opt.is_some(),
            seen: final(view)@,
            ..old(reader)@
        }),
        final(reader)@.at_published_head(),
        final(view)@.contains(old(view)@),
    opens_invariants [park.namespace(), shared.namespace()]
{
    let ghost before = view@;
    let ghost prior_claim = reader@.claim;
    let ghost prior_pub = reader@.published;
    let tracked payload: ConsumerParkPayload<T, S> = (cursor, front_opt);
    let tracked (wrapped, next_seen) = ViewAt::new_incl(payload, *view);
    *view = next_seen;
    wrapped.value().0.valid_later(park.constant(), before, next_seen@);
    if wrapped.value().1.is_some() {
        S::spsc_parked_front_valid_later(
            wrapped.value().0.share.resource().chunk_value().slot_values(),
            park.constant().registry,
            reader@.claim.unwrap(),
            before,
            next_seen@,
            wrapped.value().1.unwrap(),
        );
    }
    ThreadView::contains_trans(next_seen@, before, reader@.seen);
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        open_atomic_invariant_in_proof!(shared_credit => shared.objective().inner() => spsc => {
            let tracked parts = spsc_into_growing(spsc, shared.spsc_key());
            let tracked next = growing_park_consumer(
                shared.growing_key(), parts, reader, &mut auth, next_seen@,
            );
            spsc = spsc_growing(shared.growing_key(), next);
        });
        assert(parked.is_none());
        if let Some(fc) = prior_claim {
            assert(auth@ == Some((next_seen@, Some((prior_pub, fc)))));
            assert(wrapped.value().1.is_some());
        } else {
            assert(auth@ == Some((next_seen@, None::<(int, FrontClaim)>)));
            assert(wrapped.value().1.is_none());
        }
        assert(wrapped.thread_view() == next_seen@);
        assert(ConsumerParkPred::inv(park.constant(), (auth, Some(wrapped))));
        state = (auth, Some(wrapped));
    });
}

} // verus!
