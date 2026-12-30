// verus: proven
//! Physical assembly and projection of the shared queue core.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod activation;
pub(in crate::queues) mod arc_adoption;
pub(in crate::queues) mod bounded_admission;
mod bounded_free;
mod bounded_loan;
pub(super) use bounded_loan::BoundedMpCoreLoan;
mod bounded_protocol;
mod bounded_refresh;
mod bounded_retirement;
mod chunk_allocation;
pub(in crate::queues) mod chunk_link;
pub(in crate::queues) mod drain_guard;
mod growing_handoff;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod growing_protocol;
pub(super) mod growth;
pub(in crate::queues) mod mp_consume;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod mp_protocol;
pub(in crate::queues) mod mp_reserve;
mod mp_resize;
mod producer_credit;
mod producer_slot;
#[cfg(verus_keep_ghost)]
mod recycler;
mod single_consumer;
pub(in crate::queues) mod single_producer;
mod slot_selection;
#[cfg(verus_keep_ghost)]
use super::initial_chunk::CoreIdentity;
use super::initial_chunk::InitialChunk;
use super::{
    CachePadded, Chunk, ChunkPool, Config, ConsumerState, ProducerState, QueueClaim, QueueWord,
    RoleFlags, SlotStorage, TaggedSlot,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::DetachedChunk;
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::spsc_ops_types::{BoundedSpscMeta, GrowingSpscProtocol};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{SpscRegistry, SpscShared};
use crate::queues::erased_queue_types::{
    ErasedBoundedMpProtocol, ErasedCoreMpProtocol, ErasedInactiveBmpInv, ErasedInactiveMarkerInv,
    ErasedInactiveMpInv, ErasedInactiveSpscInv, ErasedRecyclerRing,
};

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::consumer_claim::Checkout;
use crate::queues::consumer_claim::{McClaimAttempt, McIdle};
use crate::queues::consumer_reader::ReaderEnrollment;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_slots;
use crate::queues::queue_utils::{MAX_SIZE, RingLayout};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::producer_writer::{WriterLease, WriterState};
#[cfg(verus_keep_ghost)]
use activation::{
    BoundedStart, BuildOut, GrowingBuildOut, GrowingDetached, GrowingStart, InitialQueueWords,
    RawBuildDetached, UnpackedInitialSlots, initial_entry_matches, unpacked_slots_valid,
};
use arc_adoption::ArcAdoption;
#[cfg(verus_keep_ghost)]
use arc_adoption::Unpublished;
#[cfg(verus_keep_ghost)]
use bounded_protocol::prepare_bounded_spmc_protocol;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use growing_protocol::prepare_growing_protocol;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use mp_protocol::UnifiedActiveFront as RawUnifiedActiveFront;
#[cfg(verus_keep_ghost)]
use mp_protocol::{
    CoreMpProtocol, MpStartBundle, inactive_bmp_namespace, mp_live_namespace,
    prepare_mp_bounded_protocol, prepare_mp_growing_protocol,
};
#[cfg(verus_keep_ghost)]
use recycler::RecyclerStart;
pub(in crate::queues) use slot_selection::UnifiedActiveFront;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use slot_selection::{
    SpscActiveFront, mp_cursor_after_head_commit, spsc_active_chunk_ptr, spsc_active_slots,
    spsc_consumer_active, spsc_consumer_active_later, unified_active_chunk_ptr,
    unified_active_slots, unified_consumer_active, unified_consumer_active_later,
    unified_front_ready, unified_front_ticket, unified_held_item, unified_held_some,
};
#[cfg(verus_keep_ghost)]
use std::ptr;
use std::sync::atomic::AtomicUsize;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::storage::PointsTo as HeadChunkPointsTo;
#[cfg(verus_keep_ghost)]
use super::storage::PointsTo;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use crate::queues::consumer_claim::{ConsumerRight, FlagReleased};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{belongs_to, claim_namespace};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::{RoleRight, initialized_for};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::ready_for_mp;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{capacity_fits, capacity_limit};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::RingInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared as GhostShared;

/// Written only occasionally: the pool at chunk boundaries, the role flags when a handle is made, and
/// the statistics. Kept off the hot lines so that traffic never invalidates them.
#[verus_verify]
pub(crate) struct Shared<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) pool: ChunkPool<T, S>,
    pub(super) chunks_allocated: AtomicUsize,
    pub(in crate::queues) roles: RoleFlags,
}

verus! {

/// The first three adjacent 128-byte groups hold the tail, the consumer's head and head chunk,
/// and the producer's epoch and tail chunk, in that order.
///
/// An ordinary offer reads the tail and epoch. The epoch caches a safe limit, so the producer
/// consults the head for reuse only when it needs to renew that limit. A fresh chunk can grant
/// a new limit directly. One renewal can grant room for several offers, so the epoch typically
/// changes less often than the tail.
///
/// Placing the head between the frequently sampled tail and epoch is intended to help hardware
/// prefetch it before a renewal needs it. Correctness is independent of cache residency.
#[repr(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct Core<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) tail: CachePadded<QueueWord>,
    pub(super) consumer: CachePadded<ConsumerState<Chunk<T, S>>>,
    pub(super) producer: CachePadded<ProducerState<Chunk<T, S>>>,
    pub(super) config: CachePadded<Config>,
    pub(crate) shared: CachePadded<Shared<T, S>>,
    /// Whether a consumer currently holds this multi-consumer queue.
    pub(super) mc_lock: CachePadded<QueueClaim>,
    #[allow(dead_code, reason = "the initial allocation right is erased")]
    bounded_chunk: Tracked<Option<InitialChunk<T, S>>>,
    #[allow(dead_code, reason = "the Arc adoption permission is erased")]
    adoption: Tracked<Option<ArcAdoption>>,
    #[allow(dead_code, reason = "the active bounded protocol is erased")]
    bounded_protocol: Tracked<Option<S::BoundedProtocol>>,
    #[allow(dead_code, reason = "the bounded SPSC metadata is erased")]
    bounded_meta: Ghost<Option<BoundedSpscMeta<T, S>>>,
    #[allow(dead_code, reason = "the active growing SPSC protocol is erased")]
    growing_protocol: Tracked<Option<GrowingSpscProtocol<T, S>>>,
    #[allow(dead_code, reason = "the active live multi-producer protocol is erased")]
    mp_protocol: Tracked<Option<ErasedCoreMpProtocol<T, S>>>,
    #[allow(dead_code, reason = "the stationary bounded multi-producer protocol is erased")]
    bounded_mp_protocol: Tracked<Option<ErasedBoundedMpProtocol<T, S>>>,
    #[allow(dead_code, reason = "the inactive SPSC invariant sentinel is erased")]
    inactive_spsc: Tracked<ErasedInactiveSpscInv<S>>,
    #[allow(dead_code, reason = "the inactive live-MP invariant sentinel is erased")]
    inactive_mp: Tracked<ErasedInactiveMpInv<T, S>>,
    #[allow(dead_code, reason = "the inactive stationary bounded-MP sentinel is erased")]
    inactive_bmp: Tracked<ErasedInactiveBmpInv<T, S>>,
    #[allow(dead_code, reason = "the inactive entry-marker sentinel is erased")]
    inactive_marker: Tracked<ErasedInactiveMarkerInv>,
    #[allow(
        dead_code,
        reason = "consumer enrollment is held by the adopted Core only in proofs"
    )]
    bounded_reader_enrollment: Tracked<Option<ReaderEnrollment>>,
    #[allow(dead_code, reason = "the bounded writer's enrollment is erased")]
    bounded_writer_enrollment: Tracked<Option<ReaderEnrollment>>,
    #[allow(dead_code, reason = "the multi-consumer claim checkout pass is erased")]
    mc_checkout: Tracked<Option<Checkout>>,
    #[allow(dead_code, reason = "the multi-consumer reader enrollment is erased")]
    mc_reader_enrollment: Tracked<Option<ReaderEnrollment>>,
    #[allow(dead_code, reason = "the chunk recycler invariant is erased")]
    recycler_ring: Tracked<ErasedRecyclerRing<T, S>>,
    #[allow(dead_code, reason = "the per-core identity is erased")]
    identity: Ghost<Loc>,
}

/// The binding is created from the raw box lease and the Core's actual head cell.
#[allow(dead_code, reason = "the first chunk binding exists only in proofs")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct FirstChunkBinding<T, S: SlotStorage<T>> {
    head_cell: CellId,
    chunk: *mut Chunk<T, S>,
    slots: Seq<S>,
}

impl<T, S: SlotStorage<T>> FirstChunkBinding<T, S> {
    pub(in crate::queues) closed spec fn pointer(&self) -> *mut Chunk<T, S> { self.chunk }

    pub(in crate::queues) closed spec fn slot_values(&self) -> Seq<S> { self.slots }
}

#[allow(dead_code, reason = "the constructor returns this witness only in proofs")]
pub(in crate::queues) type FirstChunkSlots<T, S> =
    (Ghost<FirstChunkBinding<T, S>>, <S as Sealed>::Initialization);

impl<T, S: SlotStorage<T>> Core<T, S> {
    #[verifier::type_invariant]
    closed spec fn consumer_flag_owns_head(&self) -> bool {
        let mc = padded_inner(self.mc_lock);
        &&& self.role_fields().consumer_flag().reader_head() == Some(self.head_counter().loc())
        &&& !mc.writer_role()
        &&& mc.namespace() == claim_namespace()
        &&& mc.ready() && mc.initial_reader_view().is_none()
        &&& mc.monotonic_reader() == mc.reader_role()
        &&& mc.reader_role() ==> {
            &&& mc.reader_head() == Some(self.head_counter().loc())
            &&& self.mc_checkout@ matches Some(pass) ==> pass.id() == mc.checkout_id() && pass@.is_none()
            &&& self.mc_reader_enrollment@ matches Some(receipt) && receipt.id() == mc.enrollment_id()
                && receipt.parking_id().is_none() && receipt@.is_some()
        }
        &&& !mc.reader_role() ==> self.mc_checkout@.is_none() && self.mc_reader_enrollment@.is_none()
        &&& padded_inner(self.shared).pool.ring_matches(self.recycler_ring@@)
        &&& self.recycler_ring@@.namespace() == 1
        &&& padded_inner(self.config).bounded_mode() ==> padded_inner(self.shared).pool.max_spec() == 0
        &&& padded_inner(self.config).bounded_mode() ==> self.growing_protocol@.is_none()
        &&& self.inactive_spsc@.constant().is_none()
        &&& self.inactive_mp@.constant().is_none()
        &&& self.inactive_bmp@.constant().is_none()
        &&& self.inactive_marker@.constant().is_none()
        &&& self.inactive_spsc@.namespace() != self.inactive_mp@.namespace()
        &&& self.inactive_spsc@.namespace() != self.inactive_bmp@.namespace()
        &&& self.inactive_mp@.namespace() != self.inactive_bmp@.namespace()
        &&& self.inactive_marker@.namespace() != self.inactive_spsc@.namespace()
        &&& (self.bounded_protocol@.is_some() || self.growing_protocol@.is_some())
            ==> self.mp_protocol@.is_none() && self.bounded_mp_protocol@.is_none()
        &&& self.mp_protocol@.is_some()
            ==> self.bounded_protocol@.is_none()
                && self.growing_protocol@.is_none()
                && self.bounded_mp_protocol@.is_none()
        &&& self.bounded_mp_protocol@ matches Some(bmp) ==> {
            &&& self.bounded_protocol@.is_none()
            &&& self.growing_protocol@.is_none()
            &&& self.mp_protocol@.is_none()
            &&& bmp@.namespace() != self.inactive_spsc@.namespace()
            &&& bmp@.namespace() != self.inactive_mp@.namespace()
        }
    }

    pub(in crate::queues) closed spec fn recycler_invariant(&self) -> RingInvariant<Chunk<T, S>> {
        self.recycler_ring@@
    }

    pub(in crate::queues) open spec fn recycler_namespace(&self) -> int {
        1
    }

    pub(in crate::queues) closed spec fn pool_limit(&self) -> usize {
        padded_inner(self.shared).pool.max_spec()
    }

    pub(in crate::queues) closed spec fn batch_limit(&self) -> u64 {
        padded_inner(self.config).batch_limit()
    }

    pub(in crate::queues) closed spec fn with_batch_limit(self, batch: u64) -> Self {
        Self {
            config: CachePadded(padded_inner(self.config).with_batch_limit(batch)),
            ..self
        }
    }

    pub(in crate::queues) closed spec fn mc_lock_spec(&self) -> QueueClaim {
        padded_inner(self.mc_lock)
    }

    pub(in crate::queues) closed spec fn shared_consumption(&self) -> bool {
        !self.mc_lock_spec().reader_role() || self.mc_checkout@.is_some()
    }

    pub(in crate::queues) open spec fn reserved_consumption(&self, idle: McIdle) -> bool {
        &&& self.mc_lock_spec().reader_role()
        &&& idle.valid(self.mc_lock_spec().checkout_id(), self.mc_lock_spec().release_history())
    }

    pub(in crate::queues) open spec fn permits_shared(&self, extra: Option<&Checkout>) -> bool {
        self.shared_consumption() || (extra matches Some(pass)
            && pass.id() == self.mc_lock_spec().checkout_id() && pass@.is_none())
    }

    pub(in crate::queues) proof fn share_consumption(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked idle: McIdle,
    ) -> (tracked shared: GhostShared<Checkout>)
        requires self.reserved_consumption(idle),
        ensures self.permits_shared(Some(&shared@)),
        opens_invariants [claim_namespace()]
    {
        use_type_invariant(self);
        self.mc_lock.0.share_consumption(credit, idle)
    }

    pub(in crate::queues) closed spec fn claim_history(&self) -> vstd::tokens::InstanceId {
        padded_inner(self.mc_lock).release_history()
    }

    pub(in crate::queues) proof fn expose_pool_limit(tracked &self)
        ensures
            self.pool_limit() == self.growing_recycler().max_spec(),
            self.bounded_capacity().is_some() ==> self.pool_limit() == 0,
    {
        use_type_invariant(self);
        self.expose_growing_recycler();
    }

    pub(in crate::queues) proof fn with_batch_limit_preserves(&self, batch: u64)
        requires batch > 0,
        ensures
            self.with_batch_limit(batch).batch_limit() == batch,
            self.with_batch_limit(batch).identity() == self.identity(),
            self.with_batch_limit(batch).claim_flag() == self.claim_flag(),
            self.with_batch_limit(batch).claim_cell() == self.claim_cell(),
            self.with_batch_limit(batch).claim_history() == self.claim_history(),
            self.with_batch_limit(batch).mc_lock_spec() == self.mc_lock_spec(),
            self.with_batch_limit(batch).shared_consumption() == self.shared_consumption(),
            self.with_batch_limit(batch).bounded_capacity() == self.bounded_capacity(),
            self.with_batch_limit(batch).ring_layout() == self.ring_layout(),
            self.with_batch_limit(batch).pool_limit() == self.pool_limit(),
            self.with_batch_limit(batch).growing_recycler() == self.growing_recycler(),
            self.with_batch_limit(batch).recycler_invariant() == self.recycler_invariant(),
            self.with_batch_limit(batch).role_fields() == self.role_fields(),
            self.with_batch_limit(batch).head_counter() == self.head_counter(),
            self.with_batch_limit(batch).tail_counter() == self.tail_counter(),
            self.with_batch_limit(batch).epoch_counter() == self.epoch_counter(),
            self.with_batch_limit(batch).head_chunk_id() == self.head_chunk_id(),
            self.with_batch_limit(batch).tail_chunk_loc() == self.tail_chunk_loc(),
            self.with_batch_limit(batch).entry_cache_id() == self.entry_cache_id(),
            self.with_batch_limit(batch).configuration() == self.configuration().with_batch_limit(batch),
            self.with_batch_limit(batch).growing_protocol_opt() == self.growing_protocol_opt(),
            self.with_batch_limit(batch).bounded_meta_opt() == self.bounded_meta_opt(),
            self.with_batch_limit(batch).mp_protocol_opt() == self.mp_protocol_opt(),
            self.with_batch_limit(batch).bounded_mp_protocol_opt() == self.bounded_mp_protocol_opt(),
            self.with_batch_limit(batch).inactive_spsc_ns() == self.inactive_spsc_ns(),
            self.with_batch_limit(batch).inactive_mp_ns() == self.inactive_mp_ns(),
            self.with_batch_limit(batch).inactive_bmp_ns() == self.inactive_bmp_ns(),
            self.with_batch_limit(batch).inactive_marker_ns() == self.inactive_marker_ns(),
            self.with_batch_limit(batch).default_sentinel_namespaces() == self.default_sentinel_namespaces(),
            self.with_batch_limit(batch).without_bounded_protocol() == self.without_bounded_protocol(),
            self.with_batch_limit(batch).without_mp_protocols() == self.without_mp_protocols(),
            self.with_batch_limit(batch).without_mc_reader_enrollment() == self.without_mc_reader_enrollment(),
            self.with_batch_limit(batch).has_bounded_chunk() == self.has_bounded_chunk(),
            self.with_batch_limit(batch).initial_allocation_view() == self.initial_allocation_view(),
            !self.without_bounded_protocol() ==> self.with_batch_limit(batch).bounded_state() == self.bounded_state(),
            self.with_batch_limit(batch).reader_parking_id() == self.reader_parking_id(),
            forall |id: Loc| #[trigger] self.with_batch_limit(batch).reader_enrolled(id) == self.reader_enrolled(id),
            forall |id: Loc| #[trigger] self.with_batch_limit(batch).mc_reader_enrolled(id) == self.mc_reader_enrolled(id),
            forall |id: Loc| #[trigger] self.with_batch_limit(batch).writer_enrolled(id) == self.writer_enrolled(id),
            self.with_batch_limit(batch).spsc_attached() == self.spsc_attached(),
            self.spsc_attached() ==> {
                &&& self.with_batch_limit(batch).spsc_reader_id() == self.spsc_reader_id()
                &&& self.with_batch_limit(batch).spsc_writer_id() == self.spsc_writer_id()
                &&& self.with_batch_limit(batch).spsc_registry_id() == self.spsc_registry_id()
            },
            self.with_batch_limit(batch).mp_attached() == self.mp_attached(),
            self.mp_attached() ==> {
                &&& self.with_batch_limit(batch).mp_reader_id() == self.mp_reader_id()
                &&& self.with_batch_limit(batch).mp_live_shared() == self.mp_live_shared()
                &&& self.with_batch_limit(batch).mp_live_ring() == self.mp_live_ring()
            },
            self.with_batch_limit(batch).bounded_mp_attached() == self.bounded_mp_attached(),
            self.bounded_mp_attached() ==> self.with_batch_limit(batch).bmp_reader_id() == self.bmp_reader_id(),
            self.with_batch_limit(batch).has_mc_consumer_protocol() == self.has_mc_consumer_protocol(),
            self.with_batch_limit(batch).bounded_spsc_attached() == self.bounded_spsc_attached(),
            forall |cap: u64| #[trigger] self.with_batch_limit(batch).bounded_mp_live_ready(cap) == self.bounded_mp_live_ready(cap),
            forall |max: usize| #[trigger] self.with_batch_limit(batch).growing_mp_ready(max) == self.growing_mp_ready(max),
            forall |max: usize| #[trigger] self.with_batch_limit(batch).growing_spsc_ready(max) == self.growing_spsc_ready(max),
            forall |mp: bool, max: usize, start: GrowingStart<T, S>|
                start.detached.is_none() ==>
                #[trigger] self.with_batch_limit(batch).starts_growing(mp, max, start) == self.starts_growing(mp, max, start),
    {
        padded_inner(self.config).with_batch_limit_fields(batch);
        self.expose_growing_recycler();
        self.with_batch_limit(batch).expose_growing_recycler();
        self.expose_bounded_state();
        self.with_batch_limit(batch).expose_bounded_state();
        self.preserve_reader_enrollment_with_batch(batch);
        assert forall |p: *mut Chunk<T, S>, s: Seq<S>| #[trigger] self.with_batch_limit(batch).retains_first_chunk(p, s)
            == self.retains_first_chunk(p, s) by {};
        if self.has_bounded_chunk() {
            assert(self.with_batch_limit(batch).bounded_lease() == self.bounded_lease());
            assert(self.with_batch_limit(batch).bounded_tail_word() == self.bounded_tail_word());
        }
    }

    pub(super) proof fn borrow_recycler_ring(tracked &self) -> (tracked ring: &RingInvariant<Chunk<T, S>>)
        ensures
            *ring == self.recycler_invariant(),
            self.growing_recycler().ring_matches(*ring),
            ring.namespace() == self.recycler_namespace(),
            self.growing_recycler().max_spec() == self.pool_limit(),
            self.bounded_capacity().is_some() ==> self.pool_limit() == 0,
    {
        use_type_invariant(self);
        self.expose_growing_recycler();
        self.recycler_ring.borrow().borrow()
    }

    pub(super) proof fn borrow_mc_lock_parts(tracked &self)
        -> (tracked out: (Option<&Checkout>, Option<&ReaderEnrollment>))
        ensures
            !self.mc_lock_spec().writer_role(),
            self.mc_lock_spec().ready(),
            self.mc_lock_spec().initial_reader_view().is_none(),
            self.mc_lock_spec().namespace() == claim_namespace(),
            self.mc_lock_spec().id() == self.claim_flag(),
            self.mc_lock_spec().loc() == self.claim_cell(),
            self.mc_lock_spec().release_history() == self.claim_history(),
            self.mc_lock_spec().monotonic_reader() == self.mc_lock_spec().reader_role(),
            self.mc_lock_spec().reader_role() ==> {
                &&& self.mc_lock_spec().reader_head() == Some(self.head_counter().loc())
                &&& out.0.is_some() == self.shared_consumption()
                &&& out.0 matches Some(pass) ==> pass.id() == self.mc_lock_spec().checkout_id() && pass@.is_none()
                &&& out.1 matches Some(receipt) && receipt.id() == self.mc_lock_spec().enrollment_id()
                    && receipt.parking_id().is_none() && receipt@.is_some()
            },
            !self.mc_lock_spec().reader_role() ==> out.0.is_none() && out.1.is_none(),
            forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> (
                out.1 matches Some(receipt) && receipt@ == Some(id)
                && self.mc_lock_spec().reader_head() == Some(self.head_counter().loc())
            ),
    {
        use_type_invariant(self);
        let tracked shared = match self.mc_checkout.borrow() {
            Some(pass) => Some(pass),
            None => None,
        };
        let tracked receipt = match self.mc_reader_enrollment.borrow() {
            Some(enrollment) => Some(enrollment),
            None => None,
        };
        (shared, receipt)
    }

    #[inline(always)]
    pub(super) fn pool_ref(&self) -> (pool: &ChunkPool<T, S>)
        ensures *pool == self.growing_recycler(),
        opens_invariants none
        no_unwind
    {
        proof { self.expose_growing_recycler(); }
        &padded_get(&self.shared).pool
    }

    #[inline(always)]
    pub(super) fn chunks_allocated_ref(&self) -> (allocated: &AtomicUsize)
        opens_invariants none
        no_unwind
    {
        &padded_get(&self.shared).chunks_allocated
    }

    #[inline(always)]
    pub(super) fn config_ref(&self) -> (config: &Config)
        ensures
            *config == self.configuration(),
            config.batch_limit() == self.batch_limit(),
        opens_invariants none
        no_unwind
    {
        padded_get(&self.config)
    }

    #[inline(always)]
    pub(super) fn mc_lock_ref(&self) -> (claim: &QueueClaim)
        ensures *claim == self.mc_lock_spec(),
        opens_invariants none
        no_unwind
    {
        padded_get(&self.mc_lock)
    }

    #[inline(always)]
    pub(super) fn set_batch_config(&mut self, batch: u64)
        requires batch > 0,
        ensures
            *final(self) == (*old(self)).with_batch_limit(batch),
            final(self).batch_limit() == batch,
        opens_invariants none
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            old(self).with_batch_limit_preserves(batch);
        }
        self.config.0.set_max_consume_batch(batch);
    }

    /// The unique ghost identity of this Core allocation.
    pub(in crate::queues) closed spec fn identity(&self) -> Loc {
        self.identity@
    }

    pub(in crate::queues) closed spec fn growing_protocol_opt(&self) -> Option<GrowingSpscProtocol<T, S>> {
        self.growing_protocol@
    }

    pub(in crate::queues) closed spec fn bounded_meta_opt(&self) -> Option<BoundedSpscMeta<T, S>> {
        self.bounded_meta@
    }

    pub(in crate::queues) closed spec fn mp_protocol_opt(&self) -> Option<CoreMpProtocol<T, S>> {
        self.mp_protocol@
    }

    pub(in crate::queues) closed spec fn bounded_mp_protocol_opt(
        &self,
    ) -> Option<GhostShared<crate::queues::verus::bounded_mp::BoundedMpAccess<T, S>>> {
        self.bounded_mp_protocol@
    }

    pub(in crate::queues) closed spec fn without_mp_protocols(&self) -> bool {
        self.mp_protocol@.is_none() && self.bounded_mp_protocol@.is_none()
    }

    pub(in crate::queues) closed spec fn inactive_spsc_ns(&self) -> int {
        self.inactive_spsc@.namespace()
    }

    pub(in crate::queues) closed spec fn inactive_mp_ns(&self) -> int {
        self.inactive_mp@.namespace()
    }

    pub(in crate::queues) closed spec fn inactive_bmp_ns(&self) -> int {
        self.inactive_bmp@.namespace()
    }

    pub(in crate::queues) closed spec fn inactive_marker_ns(&self) -> int {
        self.inactive_marker@.namespace()
    }

    pub(in crate::queues) open spec fn default_sentinel_namespaces(&self) -> bool {
        &&& self.inactive_spsc_ns() == activation::bounded_slot_namespace()
        &&& self.inactive_mp_ns() == mp_live_namespace()
        &&& self.inactive_bmp_ns() == inactive_bmp_namespace()
        &&& self.inactive_marker_ns() == growing_protocol::entry_marker_namespace()
    }

    pub(in crate::queues) open spec fn custom_bmp_sentinel_namespaces(&self, ns: int) -> bool {
        &&& self.inactive_spsc_ns() == ns + 1
        &&& self.inactive_mp_ns() == ns + 2
        &&& self.inactive_marker_ns() == ns + 3
        &&& self.inactive_bmp_ns() == ns + 4
    }

    pub(in crate::queues) proof fn borrow_mp_protocol<'a>(
        tracked &'a self,
    ) -> (tracked proto: &'a CoreMpProtocol<T, S>)
        requires self.mp_attached(),
        ensures
            *proto == self.mp_protocol_opt().unwrap(),
            proto.matches_core(self),
    {
        self.mp_protocol.borrow().tracked_borrow()
    }

    pub(in crate::queues) proof fn borrow_bounded_mp_protocol<'a>(
        tracked &'a self,
    ) -> (tracked bmp: &'a crate::queues::verus::bounded_mp::BoundedMpAccess<T, S>)
        requires self.bounded_mp_attached(),
        ensures
            *bmp == self.bounded_mp_protocol_opt().unwrap()@,
            bmp.matches_core(self),
    {
        self.bounded_mp_protocol.borrow().tracked_borrow().borrow()
    }

    /// Borrows the three unified consumer protocol invariants plus the inactive entry-marker
    /// sentinel (and active SPSC shared invariant/registry when SPSC is attached), guaranteeing
    /// pairwise-distinct namespaces for zero-branch consumer operations.
    pub(in crate::queues) proof fn borrow_unified_invs<'a>(
        tracked &'a self,
    ) -> (tracked out: (
        &'a ErasedInactiveSpscInv<S>,
        &'a ErasedInactiveMpInv<T, S>,
        &'a ErasedInactiveBmpInv<T, S>,
        &'a ErasedInactiveMarkerInv,
        Option<&'a SpscShared<S>>,
        Option<&'a SpscRegistry>,
    ))
        requires
            self.spsc_attached() || self.mp_attached() || self.bounded_mp_attached(),
        ensures
            out.0.namespace() != out.1.namespace(),
            out.0.namespace() != out.2.namespace(),
            out.1.namespace() != out.2.namespace(),
            out.3.constant().is_none(),
            out.3.namespace() != out.0.namespace(),
            self.spsc_attached() ==> {
                &&& !self.mp_attached()
                &&& !self.bounded_mp_attached()
                &&& out.4 matches Some(sh) && out.5 matches Some(reg) && {
                    &&& out.0.constant() == Some(sh.spsc_key())
                    &&& out.0.namespace() == activation::bounded_slot_namespace()
                    &&& sh.is_bounded() == self.configuration().bounded_mode()
                    &&& sh.namespace() == activation::bounded_slot_namespace()
                    &&& sh.spsc_key().head() == self.head_counter().loc()
                    &&& sh.spsc_key().tail() == self.tail_counter().loc()
                    &&& sh.spsc_key().epoch() == self.epoch_counter().loc()
                    &&& sh.spsc_key().writer() == self.spsc_writer_id()
                    &&& sh.spsc_key().reader() == self.spsc_reader_id()
                    &&& sh.spsc_key().slots() == self.ring_layout().slots() as int
                    &&& sh.spsc_key().registry() == Some(reg.id())
                    &&& reg.id() == self.spsc_registry_id()
                    &&& (self.configuration().bounded_mode() ==> {
                        let meta = self.bounded_meta_opt().unwrap();
                        let skey = out.0.constant().unwrap();
                        &&& skey.is_bounded()
                        &&& skey matches crate::queues::verus::growing_spsc::SpscKey::Bounded(bkey) && {
                            &&& bkey.window == meta.key
                            &&& bkey.initial == meta.initial
                            &&& bkey.vacancy == S::link_vacancy()
                            &&& bkey.payload == S::spsc_payload_word()
                            &&& bkey.claim_history == S::spsc_claim_history()
                            &&& bkey.same_item == S::spsc_same_item()
                            &&& S::spsc_bounded_key_typed(bkey, meta.binding.slot_values())
                        }
                        &&& sh.constant().window == meta.key
                        &&& sh.constant().initial == meta.initial
                        &&& sh.constant().vacancy == S::link_vacancy()
                        &&& sh.constant().payload == S::spsc_payload_word()
                        &&& sh.constant().claim_history == S::spsc_claim_history()
                        &&& sh.constant().same_item == S::spsc_same_item()
                        &&& S::spsc_bounded_key_typed(sh.constant(), meta.binding.slot_values())
                    })
                    &&& (!self.configuration().bounded_mode() ==> {
                        let proto = self.growing_protocol_opt().unwrap();
                        &&& *sh == proto.shared
                        &&& *reg == proto.registry
                        &&& out.0.constant() == Some(proto.shared.spsc_key())
                        &&& out.0.namespace() == proto.shared.namespace()
                    })
                }
                &&& out.1.constant().is_none()
                &&& out.2.constant().is_none()
            },
            self.mp_attached() ==> {
                let proto = self.mp_protocol_opt().unwrap();
                &&& !self.spsc_attached()
                &&& !self.bounded_mp_attached()
                &&& out.0.constant().is_none()
                &&& out.1.constant() == Some(proto.shared@.constant())
                &&& out.1.namespace() == proto.shared@.namespace()
                &&& out.2.constant().is_none()
                &&& out.4.is_none()
                &&& out.5.is_none()
            },
            self.bounded_mp_attached() ==> {
                let bmp = self.bounded_mp_protocol_opt().unwrap();
                &&& !self.spsc_attached()
                &&& !self.mp_attached()
                &&& out.0.constant().is_none()
                &&& out.1.constant().is_none()
                &&& out.2.constant() == Some(bmp@.key())
                &&& out.2.namespace() == bmp@.namespace()
                &&& out.4.is_none()
                &&& out.5.is_none()
            },
    {
        use_type_invariant(self);
        if self.spsc_attached() {
            let tracked (shared, reg) = self.borrow_spsc_invariant();
            (
                shared.objective(),
                self.inactive_mp.borrow(),
                self.inactive_bmp.borrow(),
                self.inactive_marker.borrow(),
                Some(shared),
                Some(reg),
            )
        } else if self.mp_attached() {
            let tracked proto = self.borrow_mp_protocol();
            (
                self.inactive_spsc.borrow(),
                proto.shared.borrow().objective(),
                self.inactive_bmp.borrow(),
                self.inactive_marker.borrow(),
                None,
                None,
            )
        } else {
            let tracked bmp = self.borrow_bounded_mp_protocol();
            (
                self.inactive_spsc.borrow(),
                self.inactive_mp.borrow(),
                bmp.inner_invariant(),
                self.inactive_marker.borrow(),
                None,
                None,
            )
        }
    }

    proof fn expose_bounded_meta(&self)
        ensures self.bounded_meta_opt() == self.bounded_meta@,
    {}

    proof fn expose_growing_protocol(&self)
        ensures self.growing_protocol_opt() == self.growing_protocol@,
    {}

    /// The identity of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_flag(&self) -> Loc { padded_inner(self.mc_lock).id() }

    /// The atomic cell of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_cell(&self) -> CellId { padded_inner(self.mc_lock).loc() }

    pub(in crate::queues) closed spec fn mc_reader_enrolled(&self, id: Loc) -> bool {
        self.mc_reader_enrollment@ matches Some(receipt) && receipt@ == Some(id)
    }

    pub(in crate::queues) proof fn mc_reader_enrollment_unique(&self, a: Loc, b: Loc)
        requires self.mc_reader_enrolled(a), self.mc_reader_enrolled(b),
        ensures a == b,
    {}

    pub(in crate::queues) closed spec fn without_mc_reader_enrollment(&self) -> bool {
        self.mc_reader_enrollment@.is_none()
    }

    pub(in crate::queues) proof fn without_mc_excludes_mc_enrolled(&self, id: Loc)
        requires self.without_mc_reader_enrollment(),
        ensures !self.mc_reader_enrolled(id),
    {}

    /// The most retired chunks the growing recycler keeps.
    pub(in crate::queues) fn max_pooled_chunks(&self) -> (max: usize)
        ensures max == self.growing_recycler().max_spec(),
    {
        proof { self.expose_growing_recycler(); }
        padded_get(&self.shared).pool.max()
    }

    /// Takes the multi-consumer claim, or returns the refusal of the claim flag's load.
    #[inline(always)]
    pub(in crate::queues) fn try_take_claim(
        &self,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(start): Tracked<ViewSeen>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(peer): Tracked<crate::queues::consumer_claim::HeldClaim<'_>>,
    )
        -> ((acquired, right, refused, exclusive): McClaimAttempt)
        requires
            peer matches Some(other) ==> other.id() == self.claim_flag() && other@.1,
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> self.reserved_consumption(token),
        ensures
            peer.is_some() ==> !acquired,
            exclusive@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& acquired
                &&& exclusive@.unwrap().id() == self.mc_lock_spec().checkout_id()
                &&& exclusive@.unwrap()@.is_none()
                &&& self.mc_lock_spec().reader_role()
                &&& right@.unwrap().2 matches Some(lease)
                &&& lease.physical()@.published == token.published()
            },
            acquired ==> right@.unwrap().1@.contains(start@),
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.claim_flag()),
            acquired ==> (forall|id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> {
                &&& right@.unwrap().2 matches Some(lease)
                &&& lease.physical().id() == id
                &&& lease.head() == self.head_counter().loc()
            }),
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.claim_flag()
                && refusal.cell() == self.claim_cell()),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked shared = match self.mc_checkout.borrow() {
            Some(pass) => Some(pass),
            None => extra,
        };
        let tracked receipt = match self.mc_reader_enrollment.borrow() {
            Some(enrollment) => Some(enrollment),
            None => None,
        };
        let tracked mut view = start;
        padded_get(&self.mc_lock).try_take_with_at(
            Tracked(&mut view), Tracked(shared), Tracked(receipt), Tracked(idle),
            Tracked(None), Tracked(peer),
        )
    }

    /// Builds an unwind guard for an already-acquired multi-consumer claim.
    #[inline(always)]
    pub(in crate::queues) fn guard_consumer_claim(&self) -> (guard: super::ConsumerLock<'_>)
        ensures
            !guard.active(),
            guard.id() == self.claim_flag(),
            guard.flag_cell() == self.claim_cell(),
            guard.namespace() == claim_namespace(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        padded_get(&self.mc_lock).lock_guard()
    }

    /// Releases the multi-consumer claim taken from this core.
    #[inline(always)]
    pub(in crate::queues) fn release_claim_right(
        &self,
        Tracked(right): Tracked<ConsumerRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    )
        -> (released: Tracked<FlagReleased>)
        requires
            *old(exclusive) matches Some(pass) ==> self.mc_lock_spec().reader_role()
                && pass.id() == self.mc_lock_spec().checkout_id() && pass@.is_none(),
            old(view)@ == right.1@,
            belongs_to(right, self.claim_flag()),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == self.mc_lock_spec().checkout_id()
                && pass@ == Some((released@.store().timestamp, final(view)@)),
            final(view)@.contains(old(view)@),
            released@.history() == self.mc_lock_spec().release_history(),
            right.2 matches Some(lease) ==> released@.spsc_progress() matches Some(p)
                && p.0 == lease.physical()@.published,
            released@.flag() == self.claim_flag(), released@.cell() == self.claim_cell(),
            released@.acquired() == right.0@.0,
            released@.store().timestamp > right.0@.0,
            released@.store().order == Ordering::Release,
            released@.store().message_view.contains(right.1@),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        padded_get(&self.mc_lock).release_right_with_view(Tracked(right), Tracked(view), Tracked(exclusive))
    }

    pub(in crate::queues) closed spec fn configuration(&self) -> Config { padded_inner(self.config) }

    pub(in crate::queues) closed spec fn without_bounded_protocol(&self) -> bool {
        self.bounded_protocol@.is_none()
    }

    pub(in crate::queues) closed spec fn growing_first_chunk_matches(
        &self, first: FirstChunkBinding<T, S>, owner: InitialChunk<T, S>,
    ) -> bool {
        &&& !self.configuration().bounded_mode()
        &&& first.head_cell == self.head_chunk_id()
        &&& owner.binds(self.head_chunk_id(), self.tail_chunk_loc(), first.pointer(), first.slot_values())
    }

    pub(in crate::queues) proof fn first_owner_head(&self, first: FirstChunkBinding<T, S>, owner: InitialChunk<T, S>)
        requires self.growing_first_chunk_matches(first, owner),
        ensures owner.head_cell() == self.head_chunk_id(),
    {
        owner.bound_head(self.head_chunk_id(), self.tail_chunk_loc(), first.pointer(), first.slot_values());
    }

    pub(in crate::queues) closed spec fn retains_first_chunk(
        &self, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> bool {
        &&& padded_inner(self.config).bounded_mode()
        &&& self.bounded_chunk@.is_some()
        &&& self.bounded_chunk@.unwrap().binds(self.head_chunk_id(), self.tail_chunk_loc(), pointer, slots)
    }

    pub(in crate::queues) closed spec fn without_reader_enrollment(&self) -> bool {
        self.bounded_reader_enrollment@.is_none()
    }

    pub(in crate::queues) closed spec fn without_writer_enrollment(&self) -> bool {
        self.bounded_writer_enrollment@.is_none()
    }

    pub(in crate::queues) closed spec fn binding_for_slots(&self, slots: Seq<S>) -> FirstChunkBinding<T, S> {
        FirstChunkBinding {
            head_cell: self.head_chunk_id(),
            chunk: self.bounded_chunk@.unwrap().pointer(),
            slots,
        }
    }

    pub(in crate::queues) open spec fn retains_slot_values(&self, slots: Seq<S>) -> bool {
        let binding = self.binding_for_slots(slots);
        &&& binding.slot_values() == slots
        &&& self.retains_first_chunk(binding.pointer(), slots)
    }

    pub(in crate::queues) proof fn bind_original_slots(&self, pointer: *mut Chunk<T, S>, slots: Seq<S>)
        requires self.retains_first_chunk(pointer, slots),
        ensures
            self.retains_slot_values(slots),
            self.binding_for_slots(slots).pointer() == pointer,
    {
        self.bounded_chunk@.unwrap().bound_pointer(self.head_chunk_id(), self.tail_chunk_loc(), pointer, slots);
    }

    pub(in crate::queues) closed spec fn starts_bounded(
        &self, capacity: u64, start: BoundedStart<T, S>,
    ) -> bool {
        &&& self.bounded_capacity() == Some(capacity)
        &&& self.ring_layout().slots() == rounded_slots((capacity + 1) as u64)
        &&& self.ring_layout().slots() > capacity
        &&& self.configuration().bounded_mode()
        &&& self.configuration().credit_window() as int == 2 * capacity as int
        &&& start.raw_init matches Some(init)
        &&& start.unpacked.is_none()
        &&& self.owns_first_chunk_slots((Ghost(start.binding), init))
        &&& self.retains_first_chunk(start.binding.pointer(), start.binding.slot_values())
        &&& self.bounded_chunk@.unwrap().seen() == start.allocation_seen@
        &&& self.bounded_chunk@.unwrap().tail_view() == start.tail_view@
        &&& start.words.matches(self.configuration(), self.tail_counter(), self.head_counter(),
            self.epoch_counter())
        &&& start.words.epoch_view().contains(start.allocation_seen@)
        &&& start.words.epoch_view().contains(S::vacancy_view(init))
        &&& start.words.seen@.contains(start.allocation_seen@)
        &&& start.words.seen@.contains(S::vacancy_view(init))
        &&& start.reader_auth matches Some(auth) ==> {
            &&& auth@ == (ReaderProgress {
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                seen: start.words.seen@, taken: false, republished: false, front_parked: false,
            })
        }
    }

    pub(in crate::queues) closed spec fn starts_bounded_unpacked(
        &self, capacity: u64, start: BoundedStart<T, S>,
    ) -> bool {
        &&& self.bounded_capacity() == Some(capacity)
        &&& self.ring_layout().slots() == rounded_slots((capacity + 1) as u64)
        &&& self.ring_layout().slots() > capacity
        &&& self.configuration().bounded_mode()
        &&& self.configuration().credit_window() as int == 2 * capacity as int
        &&& start.raw_init.is_none()
        &&& start.unpacked matches Some(unpacked)
        &&& self.head_chunk_id() == start.binding.head_cell
        &&& start.binding.pointer().addr() != 0
        &&& start.binding.slot_values().len() == self.ring_slots()
        &&& unpacked_slots_valid(start.binding.slot_values(), unpacked)
        &&& self.retains_first_chunk(start.binding.pointer(), start.binding.slot_values())
        &&& self.bounded_chunk@.unwrap().seen() == start.allocation_seen@
        &&& self.bounded_chunk@.unwrap().tail_view() == start.tail_view@
        &&& start.words.matches(self.configuration(), self.tail_counter(), self.head_counter(),
            self.epoch_counter())
        &&& start.words.epoch_view().contains(start.allocation_seen@)
        &&& start.words.epoch_view().contains(unpacked.3@)
        &&& start.words.seen@.contains(start.allocation_seen@)
        &&& start.words.seen@.contains(unpacked.3@)
        &&& start.reader_auth matches Some(auth) ==> {
            &&& auth@ == (ReaderProgress {
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                seen: start.words.seen@, taken: false, republished: false, front_parked: false,
            })
        }
    }

    proof fn starts_bounded_slot_mode(&self, capacity: u64, start: BoundedStart<T, S>)
        ensures
            self.starts_bounded(capacity, start) ==> !start.has_unpacked_slots(),
            self.starts_bounded_unpacked(capacity, start) ==> start.has_unpacked_slots(),
    {
        start.entry_is_original();
    }

    proof fn preserve_starts_bounded(
        &self, prior: &Self, capacity: u64, old_start: BoundedStart<T, S>, new_start: BoundedStart<T, S>,
    )
        requires
            self.config == prior.config,
            self.bounded_chunk == prior.bounded_chunk,
            self.tail == prior.tail,
            self.consumer == prior.consumer,
            self.producer == prior.producer,
            new_start.binding == old_start.binding,
            new_start.raw_init == old_start.raw_init,
            new_start.unpacked == old_start.unpacked,
            new_start.words == old_start.words,
            new_start.allocation_seen == old_start.allocation_seen,
            new_start.tail_view == old_start.tail_view,
            new_start.reader_auth matches Some(auth) ==> auth@ == (ReaderProgress {
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                seen: old_start.words.seen@, taken: false, republished: false, front_parked: false,
            }),
        ensures
            prior.starts_bounded(capacity, old_start) ==> self.starts_bounded(capacity, new_start),
            prior.starts_bounded_unpacked(capacity, old_start) ==> self.starts_bounded_unpacked(capacity, new_start),
            new_start.has_unpacked_slots() == old_start.has_unpacked_slots(),
    {
        old_start.entry_is_original();
        new_start.entry_is_original();
    }

    pub(in crate::queues) closed spec fn initial_allocation_view(&self) -> Option<ThreadView> {
        if self.bounded_chunk@ is Some { Some(self.bounded_chunk@.unwrap().seen()) } else { None }
    }

    pub(in crate::queues) closed spec fn bounded_lease(&self) -> ChunkLease<T, S> {
        self.bounded_chunk@.unwrap().lease()
    }

    pub(in crate::queues) closed spec fn bounded_tail_word(&self) -> AtomicPointsTo<*mut Chunk<T, S>> {
        self.bounded_chunk@.unwrap().tail_word()
    }

    pub(in crate::queues) closed spec fn bounded_tail_stamp(&self) -> nat {
        self.bounded_chunk@.unwrap().tail_stamp()
    }

    pub(in crate::queues) closed spec fn bounded_tail_view(&self) -> ThreadView {
        self.bounded_chunk@.unwrap().tail_view()
    }

    pub(in crate::queues) closed spec fn has_bounded_chunk(&self) -> bool {
        self.bounded_chunk@.is_some()
    }

    pub(in crate::queues) proof fn retains_implies_bounded_chunk(&self, pointer: *mut Chunk<T, S>, slots: Seq<S>)
        requires self.retains_first_chunk(pointer, slots),
        ensures self.has_bounded_chunk(),
    {}

    pub(in crate::queues) proof fn borrow_bounded_lease_ref<'a>(tracked &'a self)
        -> (tracked lease: &'a ChunkLease<T, S>)
        requires self.has_bounded_chunk(),
        ensures *lease == self.bounded_lease(),
    {
        self.bounded_chunk.borrow().tracked_borrow().lease_ref()
    }

    pub(in crate::queues) proof fn borrow_bounded_tail_word_ref<'a>(tracked &'a self)
        -> (tracked word: &'a AtomicPointsTo<*mut Chunk<T, S>>)
        requires self.has_bounded_chunk(),
        ensures *word == self.bounded_tail_word(),
    {
        self.bounded_chunk.borrow().tracked_borrow().tail_word_ref()
    }

    /// The writer addresses the cells owned by the first allocation. Its
    /// chunk pointer still has exactly the write made at construction.
    pub(in crate::queues) closed spec fn fixed_writer_ring(&self) -> bool {
        &&& self.bounded_spsc_attached()
        &&& self.has_bounded_chunk()
        &&& self.bounded_meta_opt() matches Some(meta)
        && self.bounded_lease().binds(meta.binding.pointer())
        && self.bounded_lease().chunk_value().slot_values() == meta.binding.slot_values()
        && self.bounded_tail_word().loc() == self.tail_chunk_loc()
        && self.bounded_tail_word().hist().is_singleton(
            self.bounded_tail_stamp(), (meta.binding.pointer(), self.bounded_tail_view()),
        )
    }

    pub(in crate::queues) proof fn establish_fixed_writer_ring(&self)
        requires self.spsc_attached(), self.bounded_capacity().is_some(),
        ensures self.fixed_writer_ring(),
    {
        let meta = self.bounded_meta_opt().unwrap();
        self.expose_bounded_tail(meta.binding.pointer(), meta.binding.slot_values());
    }

    pub(in crate::queues) proof fn expose_bounded_tail(
        &self, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    )
        requires self.retains_first_chunk(pointer, slots),
        ensures
            self.has_bounded_chunk(),
            self.bounded_lease().binds(pointer),
            self.bounded_lease().chunk_value().slot_values() == slots,
            self.initial_allocation_view() matches Some(v) && v.contains(self.bounded_lease().initialized_at()),
            self.bounded_tail_word().loc() == self.tail_chunk_loc(),
            self.bounded_tail_word().hist().is_singleton(
                self.bounded_tail_stamp(), (pointer, self.bounded_tail_view()),
            ),
            self.bounded_tail_word().get_timestamp(self.bounded_tail_view()) == Some(self.bounded_tail_stamp()),
    {
        self.bounded_chunk@.unwrap().expose_binds(self.head_chunk_id(), self.tail_chunk_loc(), pointer, slots);
    }

    pub(in crate::queues) proof fn borrow_bounded_tail_loan<'a>(
        tracked &'a self, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (&'a ChunkLease<T, S>, &'a AtomicPointsTo<*mut Chunk<T, S>>, &'a ViewSeen, Ghost<nat>))
        requires self.retains_first_chunk(pointer, slots),
        ensures
            *out.0 == self.bounded_lease(),
            *out.1 == self.bounded_tail_word(),
            out.2@ == self.bounded_tail_view(),
            out.3@ == self.bounded_tail_stamp(),
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            self.initial_allocation_view() matches Some(v) && v.contains(out.0.initialized_at()),
            out.1.loc() == self.tail_chunk_loc(),
            out.1.hist().is_singleton(out.3@, (pointer, out.2@)),
            out.1.get_timestamp(out.2@) == Some(out.3@),
            out.1.hist().contains_timestamp(out.3@),
            out.1.hist().value(out.3@) == pointer,
            forall |stamp: nat| #[trigger] out.1.hist().contains_timestamp(stamp) ==> stamp == out.3@,
    {
        let tracked initial = self.bounded_chunk.borrow().tracked_borrow();
        initial.tail_loan_full(self.head_chunk_id(), self.tail_chunk_loc(), pointer, slots)
    }

    pub(in crate::queues) proof fn borrow_bounded_lease<'a>(
        tracked &'a self, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked lease: &'a ChunkLease<T, S>)
        requires self.retains_first_chunk(pointer, slots),
        ensures
            *lease == self.bounded_lease(),
            lease.binds(pointer), lease.chunk_value().slot_values() == slots,
    {
        let tracked (lease, _, _, _) = self.borrow_bounded_tail_loan(pointer, slots);
        lease
    }

    pub(in crate::queues) proof fn into_bounded_start(
        &self, capacity: u64, tracked start: BoundedStart<T, S>,
    ) -> (tracked parts: (FirstChunkSlots<T, S>, ProducerTickets, HeadRight, EntryCache, ViewSeen, ViewSeen))
        requires self.starts_bounded(capacity, start),
        ensures
            self.owns_first_chunk_slots(parts.0),
            parts.0.0@ == start.binding(),
            self.retains_first_chunk(parts.0.0@.pointer(), parts.0.0@.slot_values()),
            self.initial_allocation_view() == Some(parts.5@),
            self.bounded_capacity() == Some(capacity),
            self.ring_layout().slots() == rounded_slots((capacity + 1) as u64),
            self.ring_layout().slots() > capacity,
            self.configuration().bounded_mode(),
            self.configuration().credit_window() as int == 2 * capacity as int,
            ready_for_mp(parts.1, parts.2, parts.4@),
            parts.1.epoch_word().hist().thread_view(parts.1.positions().epoch_stamp).contains(parts.5@),
            parts.1.epoch_word().hist().thread_view(parts.1.positions().epoch_stamp).contains(S::vacancy_view(parts.0.1)),
            parts.4@.contains(parts.5@),
            parts.4@.contains(S::vacancy_view(parts.0.1)),
            parts.1.valid(), parts.1.owns_tail(), parts.2.valid(),
            parts.2.word().loc() == self.head_counter().loc(),
            parts.2.positions()[parts.2.tip()] == 0,
            crate::queues::verus::sp_credit::sees_latest(parts.2.word(), parts.4@, parts.2.tip()),
            parts.1.tail_word().loc() == self.tail_counter().loc(),
            parts.1.epoch_word().loc() == self.epoch_counter().loc(),
            parts.1.positions().head == self.head_counter().loc(),
            parts.1.positions().bounded,
            parts.1.positions().window as int == 2 * capacity as int,
            parts.1.positions().tail == 0,
            parts.1.positions().epoch == parts.1.positions().window,
            parts.1.visible(parts.4@),
            parts.3.current_for(parts.1), parts.3.entered(parts.2),
            parts.3.start() == 0, parts.3.floor() == Some(parts.3.origin()),
            parts.3.origin().position == 0,
            crate::queues::verus::bounded_reuse_view::covers_head_message(parts.2, parts.3.origin()),
            parts.4@.contains(parts.3.origin().seen),
            parts.3 == start.entry_cache(),
    {
        start.entry_is_original();
        let tracked BoundedStart {
            binding, raw_init, unpacked: _, words, allocation_seen, reader_auth: _, tail_view: _,
        } = start;
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        ((Ghost(binding), raw_init.tracked_unwrap()), producer, head, entry, seen, allocation_seen)
    }

    pub(in crate::queues) proof fn into_bounded_mp_start(
        &self, capacity: u64, tracked start: BoundedStart<T, S>,
    ) -> (tracked parts: (
        Ghost<FirstChunkBinding<T, S>>, UnpackedInitialSlots<S>, ProducerTickets, HeadRight,
        EntryCache, ViewSeen, ViewSeen, GhostVarAuth<ReaderProgress>,
    ))
        requires self.starts_bounded_unpacked(capacity, start), start.reader_authority().is_some(),
        ensures
            parts.0@ == start.binding(),
            parts.0@.pointer().addr() != 0,
            parts.0@.slot_values().len() == self.ring_layout().slots(),
            unpacked_slots_valid(parts.0@.slot_values(), parts.1),
            self.retains_first_chunk(parts.0@.pointer(), parts.0@.slot_values()),
            self.initial_allocation_view() == Some(parts.6@),
            self.bounded_capacity() == Some(capacity),
            self.ring_layout().slots() == rounded_slots((capacity + 1) as u64),
            self.ring_layout().slots() > capacity,
            ready_for_mp(parts.2, parts.3, parts.5@),
            parts.2.epoch_word().hist().thread_view(parts.2.positions().epoch_stamp).contains(parts.6@),
            parts.2.epoch_word().hist().thread_view(parts.2.positions().epoch_stamp).contains(parts.1.3@),
            parts.5@.contains(parts.6@),
            parts.5@.contains(parts.1.3@),
            parts.2.valid(), parts.3.valid(),
            parts.3.word().loc() == self.head_counter().loc(),
            parts.3.positions()[parts.3.tip()] == 0,
            crate::queues::verus::sp_credit::sees_latest(parts.3.word(), parts.5@, parts.3.tip()),
            parts.2.tail_word().loc() == self.tail_counter().loc(),
            parts.2.epoch_word().loc() == self.epoch_counter().loc(),
            parts.2.positions().head == self.head_counter().loc(),
            parts.2.positions().bounded,
            parts.2.positions().window as int == 2 * capacity as int,
            parts.2.positions().tail == 0,
            parts.2.positions().epoch == parts.2.positions().window,
            parts.2.visible(parts.5@),
            parts.4.current_for(parts.2), parts.4.entered(parts.3),
            parts.4.start() == 0, parts.4.floor() == Some(parts.4.origin()),
            parts.4.origin().position == 0,
            crate::queues::verus::bounded_reuse_view::covers_head_message(parts.3, parts.4.origin()),
            parts.5@.contains(parts.4.origin().seen),
            parts.4 == start.entry_cache(),
            Some(parts.7) == start.reader_authority(),
            parts.7@ == (ReaderProgress {
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                seen: parts.5@, taken: false, republished: false, front_parked: false,
            }),
    {
        start.entry_is_original();
        let tracked BoundedStart {
            binding, raw_init: _, unpacked, words, allocation_seen, reader_auth, tail_view: _,
        } = start;
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        (Ghost(binding), unpacked.tracked_unwrap(), producer, head, entry, seen, allocation_seen, reader_auth.tracked_unwrap())
    }

    pub(in crate::queues) proof fn into_bounded_start_with_tail_view(
        &self, capacity: u64, tracked start: BoundedStart<T, S>,
    ) -> (tracked parts: (FirstChunkSlots<T, S>, ProducerTickets, HeadRight, EntryCache, ViewSeen, ViewSeen, ViewSeen))
        requires self.starts_bounded(capacity, start) || self.starts_bounded_unpacked(capacity, start),
        ensures
            self.owns_first_chunk_slots(parts.0),
            parts.0.0@ == start.binding(),
            self.retains_first_chunk(parts.0.0@.pointer(), parts.0.0@.slot_values()),
            self.initial_allocation_view() == Some(parts.5@),
            self.bounded_tail_view() == parts.6@,
            self.bounded_capacity() == Some(capacity),
            self.ring_layout().slots() == rounded_slots((capacity + 1) as u64),
            self.ring_layout().slots() > capacity,
            self.configuration().bounded_mode(),
            self.configuration().credit_window() as int == 2 * capacity as int,
            ready_for_mp(parts.1, parts.2, parts.4@),
            parts.1.valid(), parts.2.valid(),
            parts.2.word().loc() == self.head_counter().loc(),
            parts.2.positions()[parts.2.tip()] == 0,
            crate::queues::verus::sp_credit::sees_latest(parts.2.word(), parts.4@, parts.2.tip()),
            parts.1.tail_word().loc() == self.tail_counter().loc(),
            parts.1.epoch_word().loc() == self.epoch_counter().loc(),
            parts.1.positions().head == self.head_counter().loc(),
            parts.1.positions().bounded,
            parts.1.positions().window as int == 2 * capacity as int,
            parts.1.positions().tail == 0,
            parts.1.positions().epoch == parts.1.positions().window,
            parts.1.visible(parts.4@),
            parts.3.current_for(parts.1), parts.3.entered(parts.2),
            parts.3.start() == 0, parts.3.floor() == Some(parts.3.origin()),
            parts.3.origin().position == 0,
            crate::queues::verus::bounded_reuse_view::covers_head_message(parts.2, parts.3.origin()),
            parts.4@.contains(parts.3.origin().seen),
            parts.3 == start.entry_cache(),
    {
        start.entry_is_original();
        let tracked BoundedStart {
            binding, raw_init, unpacked, words, allocation_seen, reader_auth: _, tail_view,
        } = start;
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        let tracked init = if raw_init.is_some() {
            raw_init.tracked_unwrap()
        } else {
            let tracked (cells, points, Ghost(empties), init_seen) = unpacked.tracked_unwrap();
            S::repack_initial_slots(binding.slot_values(), cells, points, empties, init_seen)
        };
        ((Ghost(binding), init), producer, head, entry, seen, allocation_seen, tail_view)
    }

    pub(in crate::queues) closed spec fn ring_layout(&self) -> RingLayout {
        padded_inner(self.config).ring_layout()
    }

    pub(crate) closed spec fn bounded_capacity(&self) -> Option<u64> {
        let config = padded_inner(self.config);
        if config.bounded_mode() { Some(config.configured_capacity()) } else { None }
    }

    #[inline]
    pub(crate) fn capacity(&self) -> (capacity: u64)
        ensures capacity == match self.bounded_capacity() {
            Some(requested) => requested,
            None => u64::MAX,
        },
        opens_invariants none
        no_unwind
    {
        padded_get(&self.config).capacity()
    }

    pub(in crate::queues) closed spec fn ring_slots(&self) -> usize {
        padded_inner(self.config).ring_layout().slots()
    }

    pub(in crate::queues) closed spec fn owns_first_chunk_slots(&self, slots: FirstChunkSlots<T, S>) -> bool {
        &&& self.head_chunk_id() == slots.0@.head_cell
        &&& slots.0@.pointer().addr() != 0
        &&& slots.0@.slot_values().len() == self.ring_slots()
        &&& S::slots_initialized(slots.0@.slot_values(), slots.1)
    }

    pub(in crate::queues) proof fn first_slot_custody(&self, slots: FirstChunkSlots<T, S>)
        requires self.owns_first_chunk_slots(slots),
        ensures
            slots.0@.pointer().addr() != 0,
            slots.0@.slot_values().len() == self.ring_layout().slots(),
            S::slots_initialized(slots.0@.slot_values(), slots.1),
    {}

    pub(in crate::queues) closed spec fn role_fields(&self) -> RoleFlags {
        padded_inner(self.shared).roles
    }

    pub(in crate::queues) closed spec fn head_counter(&self) -> QueueWord {
        padded_inner(self.consumer).head_word()
    }

    pub(in crate::queues) closed spec fn epoch_counter(&self) -> QueueWord {
        padded_inner(self.producer).epoch_word()
    }

    pub(in crate::queues) closed spec fn tail_counter(&self) -> QueueWord {
        padded_inner(self.tail)
    }

    pub(in crate::queues) closed spec fn head_chunk_id(&self) -> CellId {
        padded_inner(self.consumer).head_chunk_id()
    }

    pub(in crate::queues) closed spec fn tail_chunk_loc(&self) -> CellId {
        padded_inner(self.producer).tail_chunk_loc()
    }

    pub(in crate::queues) closed spec fn entry_cache_id(&self) -> CellId {
        padded_inner(self.producer).waiting_id()
    }
}

}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// An unbounded queue with the configured chunk and recycler sizes (unattached low-level Core).
    #[verus_spec(core =>
        with Ghost(mp): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<FirstChunkSlots<T, S>>, Tracked<Unpublished>, Tracked<InitialQueueWords>, Tracked<InitialChunk<T, S>>, Tracked<(EntryRight, PointsTo<bool>)>, Tracked<RecyclerStart<T, S>>, Tracked<Checkout>)
        requires capacity_fits(max_pooled_chunks),
        ensures
            core.bounded_capacity().is_none(),
            !core.configuration().bounded_mode(), core.configuration().valid_credit_window(),
            core.ring_layout().slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            core.configuration().credit_window() == 2 * (core.ring_layout().slots() as int - 1),
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.owns_first_chunk_slots(roles.4@),
            core.accepts_adoption(roles.5@),
            roles.10@.id() == core.role_fields().consumer_flag().checkout_id(), roles.10@@.is_none(),
            core.has_adoption_phase(),
            core.has_growing_start_words(roles.6@),
            core.growing_first_chunk_matches(roles.4@.0@, roles.7@),
            initial_entry_matches(core, roles.6@, roles.8@),
            roles.7@.entry_location() == roles.8@.0.word().loc(),
            core.starts_recycler(mp, max_pooled_chunks, roles.9@),
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    #[allow(dead_code, reason = "used by Verus unit proof clients")]
    pub(in crate::queues) fn new(
        chunk_size: usize,
        max_pooled_chunks: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked _reader_lease;
            let tracked _writer_lease;
            let tracked detached;
            let tracked _mp_bundle;
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked _identity;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { Ghost(false), Ghost(false), Ghost(mp), Ghost(false), Ghost(false), Ghost(None), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(detached), Tracked(_mp_bundle), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity), _) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked (binding, raw_init, _unpacked, words, owner, initial_entry, recycler, _mc_auth) = detached.tracked_unwrap();
            let tracked first_slots = (binding, raw_init.tracked_unwrap());
            core.bind_growing_start_words(words);
            let tracked first_chunk = owner.tracked_unwrap();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots), Tracked(pending), Tracked(words), Tracked(first_chunk), Tracked(initial_entry), Tracked(recycler), Tracked(access)) }
        core
    }

    /// An unbounded queue core for `Queue` constructors, attaching the growing SPSC or live MP protocol when `attach`.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(mp): Ghost<bool>, Ghost(attach): Ghost<bool>, Ghost(mc_reader): Ghost<bool>, Ghost(reserve): Ghost<bool> -> roles: GrowingBuildOut<T, S>
        requires
            reserve ==> mc_reader && attach,
            capacity_fits(max_pooled_chunks),
            attach && !mp ==> (if mc_reader { !consumer_held } else { producer_held == consumer_held }),
            attach && mp ==> !producer_held && (mc_reader ==> !consumer_held),
            !attach ==> !mc_reader,
        ensures
            core.shared_consumption() == !reserve,
            roles.9@.is_some() == reserve,
            roles.9@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            core.bounded_capacity().is_none(),
            !core.configuration().bounded_mode(), core.configuration().valid_credit_window(),
            core.ring_layout().slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            core.configuration().credit_window() == 2 * (core.ring_layout().slots() as int - 1),
            core.growing_recycler().max_spec() == max_pooled_chunks,
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            producer_held == roles.0@.is_some(),
            producer_held ==> {
                let right = roles.0@.unwrap();
                &&& right.matches(&core.role_fields().producer_flag())
                &&& roles.1@@.contains(right.required_view())
                &&& right.writer_id() == WriterLease::writer_id(roles.5@)
            },
            consumer_held == roles.2@.is_some(),
            consumer_held ==> {
                let right = roles.2@.unwrap();
                &&& right.matches(&core.role_fields().consumer_flag())
                &&& roles.3@@.contains(right.required_view())
                &&& right.reader_id() == ReaderLease::reader_id(roles.4@)
            },
            roles.4@.is_some() == (attach && consumer_held),
            roles.5@.is_some() == (attach && !mp && producer_held),
            attach && consumer_held ==> {
                let right = roles.2@.unwrap();
                let lease = roles.4@.unwrap();
                &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                &&& lease.head() == core.head_counter().loc()
                &&& lease.at_published_head() && lease.ready_to_return()
                &&& lease.parking_id() == right.parking_id() && lease.parking_id().is_none()
                &&& roles.3@@.contains(lease.required_view())
                &&& core.reader_enrolled(lease.physical().id())
                &&& lease.physical().id() == (if mp { core.mp_reader_id() } else { core.spsc_reader_id() })
                &&& lease.physical()@.published == 0 && !lease.physical()@.front_parked
            },
            attach && !mp && producer_held ==> {
                let right = roles.0@.unwrap();
                let lease = roles.5@.unwrap();
                &&& lease.matches(core.role_fields().producer_flag().id(), right.stamp())
                &&& core.role_fields().producer_flag().writer_head() == Some(lease.progress().head())
                &&& roles.1@@.contains(lease.progress().required_view())
                &&& core.writer_enrolled(lease.progress().writer().id())
                &&& lease.progress().writer().id() == core.spsc_writer_id()
                &&& lease.progress().writer()@.end == 0
            },
            core.accepts_adoption(roles.7@), core.has_adoption_phase(),
            roles.8@.id() == core.role_fields().consumer_flag().checkout_id(), roles.8@@.is_none(),
            core.starts_growing(mp, max_pooled_chunks, roles.6@),
            roles.6@.detached.is_none() == attach,
            attach && !mp ==> core.growing_spsc_ready(max_pooled_chunks) && core.spsc_attached(),
            attach && !mp && mc_reader ==> core.mc_reader_enrolled(core.spsc_reader_id()) && core.has_mc_consumer_protocol(),
            attach && mp ==> core.growing_mp_ready(max_pooled_chunks) && core.mp_attached(),
            attach && mp && mc_reader ==> core.mc_reader_enrolled(core.mp_reader_id()) && core.has_mc_consumer_protocol(),
            attach && mp && !mc_reader ==> core.reader_enrolled(core.mp_reader_id()) && core.reader_parking_id().is_none(),
            !mc_reader ==> core.without_mc_reader_enrollment(),
    )]
    pub(in crate::queues) fn new_growing(
        chunk_size: usize,
        max_pooled_chunks: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            crate::queues::verus::queue_utils::rounded_slots_is_power_of_two(
                if chunk_size < 2 { 2 } else { chunk_size as u64 },
            );
            let ghost defer_free = attach && !mc_reader && !consumer_held;
            let ghost writer_role = attach && !mp;
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader_lease;
            let tracked writer_lease;
            let tracked detached;
            let tracked mp_bundle;
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked idle;
            let tracked identity;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(mp), Ghost(attach), Ghost(mc_reader), Ghost(None), Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(detached), Tracked(mp_bundle), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(identity), Tracked(idle)) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked start = if attach {
                GrowingStart { detached: None, mp_bundle, identity }
            } else {
                let tracked (binding, raw_init, _unpacked, words, owner, initial_entry, recycler, _mc_auth) = detached.tracked_unwrap();
                let tracked first_slots = (binding, raw_init.tracked_unwrap());
                core.bind_growing_start_words(words);
                let tracked first_chunk = owner.tracked_unwrap();
                core.first_owner_head(first_slots.0@, first_chunk);
                GrowingStart {
                    detached: Some(GrowingDetached {
                        slots: first_slots, owner: first_chunk, words, entry: initial_entry, recycler,
                    }),
                    mp_bundle: None,
                    identity,
                }
            };
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(start), Tracked(pending), Tracked(access), Tracked(idle)) }
        core
    }

    /// A queue that never exceeds the requested capacity.
    #[verus_spec(core =>
        with Ghost(writer_role): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.starts_bounded(capacity as u64, roles.4@),
            roles.4@.reader_authority().is_none(),
            core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_mp_protocols(), core.default_sentinel_namespaces(),
            core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    #[allow(dead_code, reason = "used by bounded queue tests and proof callers")]
    pub(in crate::queues) fn bounded(
        capacity: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(writer_role), Ghost(false), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Self::bounded_for_handles(capacity, producer_held, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    /// A bounded queue with optional multi-consumer reader enrollment on `mc_lock`.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(writer_role): Ghost<bool>, Ghost(mc_reader): Ghost<bool>, Ghost(unpack_mp): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>)
        requires 1 <= capacity < MAX_SIZE, mc_reader ==> unpack_mp,
        ensures
            core.shared_consumption(),
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            if unpack_mp { core.starts_bounded_unpacked(capacity as u64, roles.4@) } else { core.starts_bounded(capacity as u64, roles.4@) },
            roles.4@.has_unpacked_slots() == unpack_mp,
            roles.4@.reader_authority().is_some() == mc_reader,
            mc_reader ==> core.mc_reader_enrolled(roles.4@.reader_authority().unwrap().id()),
            !mc_reader ==> core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_mp_protocols(), core.default_sentinel_namespaces(),
            core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    pub(in crate::queues) fn bounded_for_handles(
        capacity: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(false), Ghost(writer_role), Ghost(mc_reader), Ghost(unpack_mp), Ghost(None), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access), _) }
            Self::bounded_with_role_start_and_mc(capacity, producer_held, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    /// A bounded core prepared for `Queue::bounded_mp_pair` with custom inactive sentinel namespaces
    /// disjoint from caller-supplied `namespace`.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(mc_reader): Ghost<bool>, Ghost(namespace): Ghost<int>, Ghost(reserve): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>, Tracked<Option<McIdle>>)
        requires reserve ==> mc_reader, 1 <= capacity < MAX_SIZE,
        ensures
            core.shared_consumption() == !reserve,
            roles.7@.is_some() == reserve,
            roles.7@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), false),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head().is_none(),
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.starts_bounded_unpacked(capacity as u64, roles.4@),
            roles.4@.has_unpacked_slots(),
            roles.4@.reader_authority().is_some() == mc_reader,
            mc_reader ==> core.mc_reader_enrolled(roles.4@.reader_authority().unwrap().id()),
            !mc_reader ==> core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_mp_protocols(),
            core.custom_bmp_sentinel_namespaces(namespace),
            core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    pub(in crate::queues) fn bounded_for_mp_pair(capacity: usize, consumer_held: bool) -> Self {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
            let tracked idle;
        }
        let core = {
            proof_with! { Ghost(false), Ghost(false), Ghost(mc_reader), Ghost(true), Ghost(Some(namespace)), Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access), Tracked(idle)) }
            Self::bounded_with_role_start_and_mc(capacity, false, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access), Tracked(idle)) }
        core
    }

    /// Prepares the original flags for constructor-owned bounded roles.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>)
        requires 1 <= capacity < MAX_SIZE, defer_free ==> !consumer_held && (writer_role ==> !producer_held),
        ensures
            core.shared_consumption(),
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready() == !defer_free,
            core.role_fields().consumer_flag().needs_initial_reader() == defer_free,
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready() == !(defer_free && writer_role),
            core.role_fields().producer_flag().needs_initial_writer() == (defer_free && writer_role),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().initial_writer_start().is_none(),
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.starts_bounded(capacity as u64, roles.4@),
            roles.4@.reader_authority().is_none(),
            core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_mp_protocols(), core.default_sentinel_namespaces(),
            core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    pub(in crate::queues) fn bounded_with_role_start(
        capacity: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(false), Ghost(false), Ghost(None), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access), _) }
            Self::bounded_with_role_start_and_mc(capacity, producer_held, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool>, Ghost(mc_reader): Ghost<bool>, Ghost(unpack_mp): Ghost<bool>, Ghost(custom_bmp_ns): Ghost<Option<int>>, Ghost(reserve): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>, Tracked<Option<McIdle>>)
        requires reserve ==> mc_reader && custom_bmp_ns.is_some(), 1 <= capacity < MAX_SIZE, defer_free ==> !consumer_held && (writer_role ==> !producer_held), mc_reader ==> unpack_mp,
        ensures
            core.shared_consumption() == !reserve,
            roles.7@.is_some() == reserve,
            roles.7@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.role_fields().consumer_flag().ready() == !defer_free,
            core.role_fields().consumer_flag().needs_initial_reader() == defer_free,
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready() == !(defer_free && writer_role),
            core.role_fields().producer_flag().needs_initial_writer() == (defer_free && writer_role),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().initial_writer_start().is_none(),
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            if unpack_mp { core.starts_bounded_unpacked(capacity as u64, roles.4@) } else { core.starts_bounded(capacity as u64, roles.4@) },
            roles.4@.has_unpacked_slots() == unpack_mp,
            roles.4@.reader_authority().is_some() == mc_reader,
            mc_reader ==> core.mc_reader_enrolled(roles.4@.reader_authority().unwrap().id()),
            !mc_reader ==> core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_mp_protocols(),
            match custom_bmp_ns {
                Some(ns) => core.custom_bmp_sentinel_namespaces(ns),
                None => core.default_sentinel_namespaces(),
            },
            core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    fn bounded_with_role_start_and_mc(
        capacity: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        assert!(capacity > 0, "capacity must be positive");
        assert!(
            (capacity as u64) < MAX_SIZE,
            "capacity must be below {MAX_SIZE}"
        );
        proof_decl! {
            capacity_limit();
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked _reader_lease;
            let tracked _writer_lease;
            let tracked detached;
            let tracked _mp_bundle;
            let tracked allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked idle;
            let tracked _identity;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(unpack_mp), Ghost(false), Ghost(mc_reader), Ghost(custom_bmp_ns), Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(detached), Tracked(_mp_bundle), Tracked(allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity), Tracked(idle)) }
            Self::build(config, 0, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked (binding, raw_init, unpacked, words, _growing_owner, _initial_entry, _recycler, mc_reader_auth) = detached.tracked_unwrap();
            let tracked tail_view = core.bounded_chunk.borrow().tracked_borrow().tail_view_copy();
            let tracked start = BoundedStart {
                binding: binding@, raw_init, unpacked, words, allocation_seen, reader_auth: mc_reader_auth, tail_view,
            };
            start.entry_is_original();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access), Tracked(idle)) }
        core
    }

    /// A bounded SPMC core that attaches the bounded SPSC protocol directly onto `mc_lock` and `producer_flag`.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(reserve): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<WriterLease>>, Tracked<Unpublished>, Tracked<Checkout>, Tracked<Option<McIdle>>)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            core.shared_consumption() == !reserve,
            roles.5@.is_some() == reserve,
            roles.5@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.bounded_spsc_attached(),
            core.spsc_attached(),
            core.mc_reader_enrolled(core.spsc_reader_id()),
            core.has_mc_consumer_protocol(),
            core.writer_enrolled(core.spsc_writer_id()),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head() == Some(core.head_counter().loc()),
            producer_held == roles.0@.is_some(),
            producer_held == roles.2@.is_some(),
            producer_held ==> {
                let right = roles.0@.unwrap();
                let lease = roles.2@.unwrap();
                &&& right.matches(&core.role_fields().producer_flag())
                &&& roles.1@@.contains(right.required_view())
                &&& right.writer_id() == WriterLease::writer_id(roles.2@)
                &&& lease.matches(core.role_fields().producer_flag().id(), right.stamp())
                &&& core.role_fields().producer_flag().writer_head() == Some(lease.progress().head())
                &&& roles.1@@.contains(lease.progress().required_view())
                &&& lease.progress().writer().id() == core.spsc_writer_id()
                &&& lease.progress().writer()@.end == 0
                &&& lease.progress().writer()@.floor.position == 0
            },
            core.accepts_adoption(roles.3@), core.has_adoption_phase(),
            roles.4@.id() == core.role_fields().consumer_flag().checkout_id(), roles.4@@.is_none(),
    )]
    pub(in crate::queues) fn bounded_spmc(capacity: usize, producer_held: bool) -> Self {
        assert!(capacity > 0, "capacity must be positive");
        assert!(
            (capacity as u64) < MAX_SIZE,
            "capacity must be below {MAX_SIZE}"
        );
        proof_decl! {
            capacity_limit();
            let tracked producer;
            let tracked producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked _reader_lease;
            let tracked writer_lease;
            let tracked _detached;
            let tracked _mp_bundle;
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked idle;
            let tracked _identity;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { Ghost(false), Ghost(true), Ghost(false), Ghost(false), Ghost(true), Ghost(None), Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(_reader_lease), Tracked(writer_lease), Tracked(_detached), Tracked(_mp_bundle), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity), Tracked(idle)) }
            Self::build(config, 0, (producer_held, false))
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(writer_lease), Tracked(pending), Tracked(access), Tracked(idle)) }
        core
    }

    /// A bounded multi-producer core attaching `CoreMpProtocol` directly onto `mc_lock` (MPMC)
    /// or `consumer_flag` (MPSC).
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(mc_reader): Ghost<bool>, Ghost(reserve): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<ReaderLease>>, Tracked<MpStartBundle<T, S>>, Tracked<Unpublished>, Tracked<Checkout>, Tracked<Option<McIdle>>)
        requires
            1 <= capacity < MAX_SIZE,
            mc_reader ==> !consumer_held,
            reserve ==> mc_reader,
        ensures
            core.shared_consumption() == !reserve,
            roles.6@.is_some() == reserve,
            roles.6@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.bounded_mp_live_ready(capacity as u64),
            core.mp_attached(),
            roles.3@.matches_protocol(core.mp_protocol_opt().unwrap()),
            mc_reader ==> core.mc_reader_enrolled(core.mp_reader_id()) && core.has_mc_consumer_protocol(),
            !mc_reader ==> core.reader_enrolled(core.mp_reader_id()) && core.reader_parking_id().is_none()
                && core.without_mc_reader_enrollment(),
            core.role_fields().consumer_flag().ready(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            consumer_held == roles.0@.is_some(),
            consumer_held == roles.2@.is_some(),
            consumer_held ==> {
                let right = roles.0@.unwrap();
                let lease = roles.2@.unwrap();
                &&& right.matches(&core.role_fields().consumer_flag())
                &&& roles.1@@.contains(right.required_view())
                &&& right.reader_id() == ReaderLease::reader_id(roles.2@)
                &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                &&& lease.head() == core.head_counter().loc()
                &&& lease.at_published_head() && lease.ready_to_return()
                &&& lease.parking_id() == right.parking_id() && lease.parking_id().is_none()
                &&& roles.1@@.contains(lease.required_view())
                &&& core.reader_enrolled(lease.physical().id())
                &&& lease.physical().id() == core.mp_reader_id()
                &&& lease.physical()@.published == 0 && !lease.physical()@.front_parked
            },
            core.accepts_adoption(roles.4@), core.has_adoption_phase(),
            roles.5@.id() == core.role_fields().consumer_flag().checkout_id(), roles.5@@.is_none(),
    )]
    pub(in crate::queues) fn bounded_mp(capacity: usize, consumer_held: bool) -> Self {
        assert!(capacity > 0, "capacity must be positive");
        assert!(
            (capacity as u64) < MAX_SIZE,
            "capacity must be below {MAX_SIZE}"
        );
        proof_decl! {
            capacity_limit();
            crate::queues::verus::queue_utils::rounded_slots_is_power_of_two((capacity as u64 + 1) as u64);
            let ghost defer_free = !mc_reader && !consumer_held;
            let tracked _producer;
            let tracked _producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader_lease;
            let tracked _writer_lease;
            let tracked _detached;
            let tracked mp_bundle;
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked idle;
            let tracked _identity;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(false), Ghost(true), Ghost(true), Ghost(mc_reader), Ghost(None), Ghost(reserve) => (Tracked(_producer), Tracked(_producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(_writer_lease), Tracked(_detached), Tracked(mp_bundle), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity), Tracked(idle)) }
            Self::build(config, 0, (false, consumer_held))
        };
        proof_decl! {
            let tracked bundle = mp_bundle.tracked_unwrap();
        }
        proof_with! { |= (Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(bundle), Tracked(pending), Tracked(access), Tracked(idle)) }
        core
    }

    /// Installs a stationary `BoundedMpAccess` protocol on this uniquely owned `Core` before sharing.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the stationary bounded-MP attachment exists only in proofs"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<usize>, Ghost(namespace): Ghost<int>,
            Tracked(start): Tracked<BoundedStart<T, S>>, Tracked(pending): Tracked<&Unpublished>
            -> out: (
                Tracked<GhostShared<crate::queues::verus::bounded_mp::BoundedMpAccess<T, S>>>,
                Tracked<crate::queues::chunk::bounded_mp_types::QueueFresh>,
            )
        requires
            0 < capacity <= usize::MAX,
            !S::spsc_needs_word_loan(),
            old(self).without_bounded_protocol(),
            old(self).without_mp_protocols(),
            old(self).custom_bmp_sentinel_namespaces(namespace),
            old(self).accepts_adoption(*pending),
            old(self).starts_bounded_unpacked(capacity as u64, start),
            start.reader_authority().is_some(),
            old(self).reader_enrolled(start.reader_authority().unwrap().id())
                || old(self).mc_reader_enrolled(start.reader_authority().unwrap().id()),
            old(self).reader_enrolled(start.reader_authority().unwrap().id())
                ==> old(self).reader_parking_id().is_none(),
        ensures
            final(self).shared_consumption() == old(self).shared_consumption(),
            final(self).mc_lock_spec() == old(self).mc_lock_spec(),
            out.0@@.queue_id() == final(self).claim_flag(),
            out.0@@.capacity() == capacity,
            out.0@@.namespace() == namespace,
            out.0@@.credential_id() == out.1@.id(),
            out.0@@.consumer_id() == start.reader_authority().unwrap().id(),
            start.reader_authority().unwrap()@.published == 0,
            out.0@@.matches_core(final(self)),
            final(self).bounded_mp_attached(),
            final(self).bmp_reader_id() == out.0@@.consumer_id(),
            old(self).mc_reader_enrolled(start.reader_authority().unwrap().id())
                ==> final(self).has_mc_consumer_protocol(),
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).head_counter() == old(self).head_counter(),
            final(self).tail_counter() == old(self).tail_counter(),
            final(self).epoch_counter() == old(self).epoch_counter(),
            final(self).claim_flag() == old(self).claim_flag(),
            final(self).claim_cell() == old(self).claim_cell(),
            final(self).reader_parking_id() == old(self).reader_parking_id(),
            forall |id: Loc| #[trigger] final(self).reader_enrolled(id) == old(self).reader_enrolled(id),
            forall |id: Loc| #[trigger] final(self).mc_reader_enrolled(id) == old(self).mc_reader_enrolled(id),
            final(self).without_mc_reader_enrollment() == old(self).without_mc_reader_enrollment(),
            final(self).accepts_adoption(*pending),
            final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn attach_bounded_mp_access(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let tracked (access, fresh) = crate::queues::verus::bounded_mp::BoundedMpAccess::from_start(
                &*self, capacity, self.claim_flag(), namespace, start,
            );
            let tracked shared = GhostShared::new(access);
            let tracked copy = GhostShared::clone(&shared);
            *self.bounded_mp_protocol.borrow_mut() = Some(shared);
            self.retain_pending_adoption(&prior, pending);
            self.preserve_reader_enrollment_same(&prior);
            assert forall |p: *mut Chunk<T, S>, s: Seq<S>| #[trigger] self.retains_first_chunk(p, s)
                == prior.retains_first_chunk(p, s) by {};
            assert forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) == prior.mc_reader_enrolled(id) by {};
        }
        proof_with! { |= (Tracked(copy), Tracked(fresh)) }
        ()
    }

    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool>, Ghost(mp): Ghost<bool>, Ghost(attach): Ghost<bool>, Ghost(mc_reader): Ghost<bool>, Ghost(custom_bmp_ns): Ghost<Option<int>>, Ghost(reserve): Ghost<bool> -> initial: BuildOut<T, S>
        requires
            reserve ==> mc_reader,
            config.valid_credit_window(), capacity_fits(max_pooled_chunks),
            config.bounded_mode() ==> max_pooled_chunks == 0,
            defer_free ==> !held.1 && (writer_role ==> !held.0),
            (attach && !mp) ==> !config.bounded_mode() && writer_role && custom_bmp_ns.is_none()
                && config.credit_window() == 2 * (config.ring_layout().slots() as int - 1)
                && (if mc_reader { !held.1 && !defer_free } else { defer_free == !held.1 && held.0 == held.1 }),
            (config.bounded_mode() && !mp && mc_reader) ==> !attach && !held.1 && writer_role && !defer_free && custom_bmp_ns.is_none()
                && 0 < config.configured_capacity() < config.ring_layout().slots()
                && config.credit_window() as int == 2 * config.configured_capacity() as int,
            (attach && mp) ==> !writer_role && !held.0 && custom_bmp_ns.is_none()
                && 2 <= config.ring_layout().slots() <= MAX_SIZE
                && (exists |shift: nat| shift <= 30 && config.ring_layout().slots() == #[trigger] vstd::arithmetic::power2::pow2(shift))
                && (if mc_reader { !held.1 && !defer_free } else { defer_free == !held.1 })
                && (!config.bounded_mode() ==> config.credit_window() == 2 * (config.ring_layout().slots() as int - 1))
                && (config.bounded_mode() ==> 0 < config.configured_capacity() < config.ring_layout().slots()
                    && config.credit_window() as int == 2 * config.configured_capacity() as int),
        ensures
            core.shared_consumption() == !reserve,
            initial.12@.is_some() == reserve,
            initial.12@ matches Some(idle) ==> core.reserved_consumption(idle) && idle.published() == 0,
            core.configuration() == config,
            core.ring_layout() == config.ring_layout(),
            core.bounded_capacity() == if config.bounded_mode() { Some(config.configured_capacity()) } else { None },
            core.growing_recycler().max_spec() == max_pooled_chunks,
            core.accepts_adoption(initial.9@), core.has_adoption_phase(),
            initial.10@.id() == core.role_fields().consumer_flag().checkout_id(), initial.10@@.is_none(),
            initial.11@.valid(), initial.11@.id() == core.identity(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            match custom_bmp_ns {
                Some(ns) => core.custom_bmp_sentinel_namespaces(ns),
                None => core.default_sentinel_namespaces(),
            },
            initial.6@.is_some() == !(attach || (config.bounded_mode() && !mp && mc_reader)),
            initial.7@.is_some() == (attach && mp),
            initial.4@.is_some() == ((attach && !mc_reader) && held.1),
            initial.5@.is_some() == (((attach && !mp) || (config.bounded_mode() && !mp && mc_reader)) && held.0),
            !mc_reader ==> core.without_mc_reader_enrollment(),
            if (attach && !mp) || (config.bounded_mode() && !mp && mc_reader) {
                &&& (attach ==> core.growing_spsc_ready(max_pooled_chunks) && core.without_bounded_protocol())
                &&& (!attach ==> core.bounded_spsc_attached())
                &&& core.spsc_attached()
                &&& core.without_mp_protocols()
                &&& core.role_fields().consumer_flag().ready()
                &&& core.role_fields().producer_flag().ready()
                &&& core.writer_enrolled(core.spsc_writer_id())
                &&& (mc_reader ==> core.mc_reader_enrolled(core.spsc_reader_id()) && core.has_mc_consumer_protocol())
                &&& held.0 == initial.0@.is_some()
                &&& held.0 ==> {
                    let right = initial.0@.unwrap();
                    let lease = initial.5@.unwrap();
                    &&& right.matches(&core.role_fields().producer_flag())
                    &&& initial.1@@.contains(right.required_view())
                    &&& right.writer_id() == WriterLease::writer_id(initial.5@)
                    &&& lease.matches(core.role_fields().producer_flag().id(), right.stamp())
                    &&& core.role_fields().producer_flag().writer_head() == Some(lease.progress().head())
                    &&& initial.1@@.contains(lease.progress().required_view())
                    &&& core.writer_enrolled(lease.progress().writer().id())
                    &&& lease.progress().writer().id() == core.spsc_writer_id()
                    &&& lease.progress().writer()@.end == 0
                    &&& !attach ==> lease.progress().writer()@.floor.position == 0
                }
                &&& held.1 == initial.2@.is_some()
                &&& held.1 ==> {
                    let right = initial.2@.unwrap();
                    let lease = initial.4@.unwrap();
                    &&& right.matches(&core.role_fields().consumer_flag())
                    &&& initial.3@@.contains(right.required_view())
                    &&& right.reader_id() == ReaderLease::reader_id(initial.4@)
                    &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                    &&& lease.head() == core.head_counter().loc()
                    &&& lease.at_published_head() && lease.ready_to_return()
                    &&& lease.parking_id() == right.parking_id() && lease.parking_id().is_none()
                    &&& initial.3@@.contains(lease.required_view())
                    &&& core.reader_enrolled(lease.physical().id())
                    &&& lease.physical().id() == core.spsc_reader_id()
                    &&& lease.physical()@.published == 0 && !lease.physical()@.front_parked
                }
            } else if attach && mp {
                &&& core.mp_attached()
                &&& (!config.bounded_mode() ==> core.growing_mp_ready(max_pooled_chunks))
                &&& (config.bounded_mode() ==> core.bounded_mp_live_ready(config.configured_capacity()))
                &&& core.without_bounded_protocol()
                &&& core.without_writer_enrollment()
                &&& core.role_fields().consumer_flag().ready()
                &&& core.role_fields().producer_flag().ready()
                &&& initial.0@.is_none()
                &&& (mc_reader ==> core.mc_reader_enrolled(core.mp_reader_id()) && core.has_mc_consumer_protocol())
                &&& (!mc_reader ==> core.reader_enrolled(core.mp_reader_id()) && core.reader_parking_id().is_none())
                &&& initial.7@ matches Some(bundle) && bundle.matches_protocol(core.mp_protocol_opt().unwrap())
                &&& held.1 == initial.2@.is_some()
                &&& held.1 ==> {
                    let right = initial.2@.unwrap();
                    let lease = initial.4@.unwrap();
                    &&& right.matches(&core.role_fields().consumer_flag())
                    &&& initial.3@@.contains(right.required_view())
                    &&& right.reader_id() == ReaderLease::reader_id(initial.4@)
                    &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                    &&& lease.head() == core.head_counter().loc()
                    &&& lease.at_published_head() && lease.ready_to_return()
                    &&& lease.parking_id() == right.parking_id() && lease.parking_id().is_none()
                    &&& initial.3@@.contains(lease.required_view())
                    &&& core.reader_enrolled(lease.physical().id())
                    &&& lease.physical().id() == core.mp_reader_id()
                    &&& lease.physical()@.published == 0 && !lease.physical()@.front_parked
                }
            } else {
                let d = initial.6@.unwrap();
                &&& core.without_mp_protocols()
                &&& initialized_for(&core.role_fields().producer_flag(), (initial.0, initial.1), held.0)
                &&& initialized_for(&core.role_fields().consumer_flag(), (initial.2, initial.3), held.1)
                &&& core.role_fields().consumer_flag().ready() == !defer_free
                &&& core.role_fields().consumer_flag().needs_initial_reader() == defer_free
                &&& core.role_fields().producer_flag().ready() == !(defer_free && writer_role)
                &&& core.role_fields().producer_flag().needs_initial_writer() == (defer_free && writer_role)
                &&& core.role_fields().producer_flag().initial_writer_start().is_none()
                &&& core.head_chunk_id() == d.0@.head_cell
                &&& d.0@.pointer().addr() != 0
                &&& d.0@.slot_values().len() == core.ring_slots()
                &&& d.1.is_some() == !(config.bounded_mode() && mp)
                &&& d.2.is_some() == (config.bounded_mode() && mp)
                &&& d.1 matches Some(raw) ==> {
                    &&& core.owns_first_chunk_slots((d.0, raw))
                    &&& d.3.epoch_view().contains(S::vacancy_view(raw))
                    &&& d.3.words_seen_view().contains(S::vacancy_view(raw))
                }
                &&& d.2 matches Some(unpacked) ==> {
                    &&& unpacked_slots_valid(d.0@.slot_values(), unpacked)
                    &&& d.3.epoch_view().contains(unpacked.3@)
                    &&& d.3.words_seen_view().contains(unpacked.3@)
                }
                &&& d.3.matches(config, core.tail_counter(), core.head_counter(), core.epoch_counter())
                &&& config.bounded_mode() ==> d.3.epoch_view().contains(initial.8@@)
                &&& config.bounded_mode() ==> d.3.words_seen_view().contains(initial.8@@)
                &&& d.7.is_some() == mc_reader
                &&& d.7 matches Some(auth) ==> {
                    &&& core.mc_reader_enrolled(auth.id())
                    &&& auth@ == (ReaderProgress {
                        ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                        seen: d.3.words_seen_view(), taken: false, republished: false, front_parked: false,
                    })
                }
                &&& d.4.is_some() == !config.bounded_mode()
                &&& d.4 matches Some(owner) ==> {
                    &&& core.growing_first_chunk_matches(d.0@, owner)
                    &&& owner.entry_location() == d.5.0.word().loc()
                }
                &&& initial_entry_matches(core, d.3, d.5)
                &&& core.starts_recycler(mp, max_pooled_chunks, d.6)
                &&& core.without_bounded_protocol() && core.without_reader_enrollment() && core.without_writer_enrollment()
                &&& (config.bounded_mode() ==> core.bounded_chunk@.unwrap().seen() == initial.8@@)
                &&& (config.bounded_mode() ==> core.retains_first_chunk(d.0@.pointer(), d.0@.slot_values()))
            },
    )]
    fn build(config: Config, max_pooled_chunks: usize, held: (bool, bool)) -> Self {
        proof_decl! {
            let tracked mut entry;
            let tracked entry_seen;
            let tracked slot_custody;
            let tracked next;
            let tracked next_ready;
            let ghost next_stamp;
            let tracked recycler;
            let tracked ready;
            let tracked lease;
        }
        let first = {
            proof_with! { => (Tracked(entry), Tracked(entry_seen), Tracked(slot_custody), Tracked(next), Tracked(next_ready), Ghost(next_stamp)) }
            Chunk::new(config.ring().len())
        };
        proof_decl! {
            let ghost initial_chunk = *first;
            let ghost attach_mp = attach && mp;
            let ghost unpack_mp_slots = config.bounded_mode() && mp && !attach_mp;
            let tracked (raw_init, unpacked_init, slots_seen) = if unpack_mp_slots {
                let tracked unpacked = S::unpack_initial_slots(initial_chunk.slot_values(), slot_custody);
                let tracked seen = unpacked.3;
                (None, Some(unpacked), seen)
            } else {
                let tracked seen = S::vacancy_seen(&slot_custody);
                (Some(slot_custody), None, seen)
            };
            let tracked credits;
            let tracked head_right;
            let tracked entry_cache;
            let tracked words_seen;
            let tracked head_initial;
            let tracked tail_initial;
            let tracked tail_view;
            let ghost tail_stamp;
            let tracked waiting;
            let ghost startup_view;
        }
        let (first_ptr, (tail, head, epoch), pool) = if config.is_bounded() {
            let owner = {
                proof_with! { => Tracked(ready) }
                DetachedChunk::from_box(first)
            };
            let first_ptr = {
                proof_with! { => Tracked(lease) }
                owner.into_raw_parts()
            };
            proof_decl! {
                let tracked startup_seen = entry_seen.join(ready).join(next_ready).join(slots_seen);
                startup_view = startup_seen@;
                euhedral_weak_memory::thread_view::ThreadView::join_contains(entry_seen@, ready@);
                euhedral_weak_memory::thread_view::ThreadView::join_contains(entry_seen@.join(ready@), next_ready@);
                euhedral_weak_memory::thread_view::ThreadView::join_contains(entry_seen@.join(ready@).join(next_ready@), slots_seen@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(ready@).join(next_ready@), entry_seen@.join(ready@));
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(ready@), entry_seen@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(ready@), ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(ready@).join(next_ready@), next_ready@);
            }
            let tickets = {
                proof_with! { Tracked(&mut entry), Tracked(startup_seen) => (Tracked(credits), Tracked(head_right), Tracked(entry_cache), Tracked(words_seen)) }
                QueueWord::new_tickets(&config)
            };
            // The recycler keys on the head counter, so it is built once the tickets exist.
            let pool = {
                proof_with! { Ghost(live_accepts::<T, S>(mp, config.ring_layout().slots(), tickets.1.loc())), Ghost(live_required_view::<T, S>()), Ghost(1) => Tracked(recycler) }
                ChunkPool::new(max_pooled_chunks)
            };
            (first_ptr, tickets, pool)
        } else {
            proof_decl! {
                let tracked startup_seen = entry_seen.join(next_ready).join(slots_seen);
                startup_view = startup_seen@;
                euhedral_weak_memory::thread_view::ThreadView::join_contains(entry_seen@, next_ready@);
                euhedral_weak_memory::thread_view::ThreadView::join_contains(entry_seen@.join(next_ready@), slots_seen@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(next_ready@), entry_seen@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(startup_view, entry_seen@.join(next_ready@), next_ready@);
            }
            let tickets = {
                proof_with! { Tracked(&mut entry), Tracked(startup_seen) => (Tracked(credits), Tracked(head_right), Tracked(entry_cache), Tracked(words_seen)) }
                QueueWord::new_tickets(&config)
            };
            // Keep `first` boxed across the fallible chunk pool allocation so unwind cannot leak it.
            let pool = {
                proof_with! { Ghost(live_accepts::<T, S>(mp, config.ring_layout().slots(), tickets.1.loc())), Ghost(live_required_view::<T, S>()), Ghost(1) => Tracked(recycler) }
                ChunkPool::new(max_pooled_chunks)
            };
            let owner = {
                proof_with! { => Tracked(ready) }
                DetachedChunk::from_box(first)
            };
            let first_ptr = {
                proof_with! { => Tracked(lease) }
                owner.into_raw_parts()
            };
            (first_ptr, tickets, pool)
        };
        let allocated = AtomicUsize::new(0);
        let consumer_state = {
            proof_with! { => Tracked(head_initial) }
            ConsumerState::new(head, first_ptr)
        };
        let producer_state = {
            proof_with! { => (Tracked(tail_initial), Tracked(tail_view), Ghost(tail_stamp), Tracked(waiting)) }
            ProducerState::new(epoch, first_ptr)
        };
        proof_decl! {
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(ready@);
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(entry_cache.origin().seen);
            let ghost ep_view = credits.epoch_word().hist().thread_view(credits.positions().epoch_stamp);
            let ghost tail_word_view = credits.tail_word().hist().thread_view(credits.positions().tail_stamp);
            let ghost head_word_view = head_right.word().hist().thread_view(head_right.tip());
            if config.bounded_mode() {
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(ep_view, startup_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(tail_word_view, ep_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(head_word_view, tail_word_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(words_seen@, head_word_view, ready@);
            }
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(ep_view, startup_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(tail_word_view, ep_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(head_word_view, tail_word_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(words_seen@, head_word_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(ep_view, startup_view, entry_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(tail_word_view, ep_view, entry_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(head_word_view, tail_word_view, entry_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(words_seen@, head_word_view, entry_seen@);
            let ghost head_loc = consumer_state.head_word().loc();
            let ghost tail_loc = tail.loc();
            let ghost epoch_loc = producer_state.epoch_word().loc();
            let ghost head_chunk_id = consumer_state.head_chunk_id();
            let ghost tail_chunk_loc = producer_state.tail_chunk_loc();
            let ghost waiting_id = producer_state.waiting_id();
            let ghost first_slots_seq = lease.chunk_value().slot_values();
            let ghost attach_growing = attach && !mp;
            let ghost attach_bounded_spmc = config.bounded_mode() && !mp && mc_reader;
            let ghost attach_spsc_any = attach_growing || attach_bounded_spmc;
            let ghost attach_mc_proto = (attach_growing && mc_reader) || attach_bounded_spmc || (attach_mp && mc_reader);
            let ghost attach_single_reader = (attach_growing || attach_mp) && !mc_reader;
            let ghost defer_consumer = if attach_mc_proto { false } else { defer_free };
            let ghost defer_writer = if attach_spsc_any { !held.0 } else { defer_free && writer_role };
            let tracked (adoption, pending) = arc_adoption::new(head_chunk_id);
            let tracked identity = CoreIdentity::new();
            let tracked initial_chunk = InitialChunk::new(lease, ready, next, next_stamp, next_ready,
                head_initial, tail_initial, tail_stamp, tail_view);
            let tracked (raw_ring, rec_take, rec_give, rec_seen) = recycler;
            let tracked shared_ring = GhostShared::new(raw_ring);
            let tracked core_ring = GhostShared::clone(&shared_ring);
            let tracked recycler = (shared_ring, rec_take, rec_give, rec_seen);
            let ghost (ns_spsc, ns_mp, ns_bmp, ns_marker) = match custom_bmp_ns {
                Some(ns) => (ns + 1, ns + 2, ns + 4, ns + 3),
                None => (
                    activation::bounded_slot_namespace(),
                    mp_live_namespace(),
                    inactive_bmp_namespace(),
                    growing_protocol::entry_marker_namespace(),
                ),
            };
            let tracked inactive_spsc = crate::queues::verus::growing_spsc::inactive_spsc_inv(ns_spsc);
            let tracked inactive_mp = crate::queues::sp_access::verus::multi_producer::live::inactive_live_inv(ns_mp);
            let tracked inactive_bmp = crate::queues::verus::bounded_mp::inactive_bounded_mp_inv(ns_bmp);
            let tracked inactive_marker = crate::queues::verus::entry_markers::inactive_marker_inv(ns_marker);
            let tracked (
                growing_proto, bounded_proto, bounded_meta_val, mp_proto, mp_bundle_out, init_reader,
                init_writer_state, init_parked_writer, cover_seen,
                bounded_chunk, detached_out, mc_reader_initial, mc_init_seen,
            ) = if attach_growing {
                let tracked (proto, reader, writer_opt, parked_opt, cover) = prepare_growing_protocol::<T, S>(
                    head_loc, tail_loc, epoch_loc, head_chunk_id, tail_chunk_loc, waiting_id,
                    config.ring_layout().slots(), max_pooled_chunks, first_ptr, first_slots_seq,
                    raw_init.tracked_unwrap(), initial_chunk, credits, head_right, entry_cache, words_seen,
                    entry, waiting, recycler, defer_writer,
                );
                let tracked (r_role, r_mc) = if mc_reader { (None, Some(reader)) } else { (Some(reader), None) };
                (Some(proto), None, Ghost(None), None, None, r_role, writer_opt, parked_opt, cover, None, None, r_mc, cover)
            } else if attach_bounded_spmc {
                let tracked (bproto, bmeta, reader, writer_opt, parked_opt, cover) = prepare_bounded_spmc_protocol::<T, S>(
                    head_loc, tail_loc, epoch_loc, head_chunk_id, tail_chunk_loc,
                    config.configured_capacity() as usize, first_ptr, first_slots_seq,
                    raw_init.tracked_unwrap(), credits, head_right, entry_cache, words_seen, ready,
                    defer_writer,
                );
                (None, Some(bproto), Ghost(Some(bmeta@)), None, None, None, writer_opt, parked_opt, cover, Some(initial_chunk), None, Some(reader), cover)
            } else if attach_mp {
                if !config.bounded_mode() {
                    let tracked (mproto, bundle, reader, cover) = prepare_mp_growing_protocol::<T, S>(
                        head_loc, tail_loc, epoch_loc, head_chunk_id, tail_chunk_loc,
                        config.ring_layout().slots(), max_pooled_chunks, first_ptr, first_slots_seq,
                        raw_init.tracked_unwrap(), initial_chunk, credits, head_right, words_seen,
                        entry, recycler,
                    );
                    let tracked (r_role, r_mc) = if mc_reader { (None, Some(reader)) } else { (Some(reader), None) };
                    (None, None, Ghost(None), Some(mproto), Some(bundle), r_role, None, None, cover, None, None, r_mc, cover)
                } else {
                    let tracked (mproto, bundle, reader, cover) = prepare_mp_bounded_protocol::<T, S>(
                        head_loc, tail_loc, epoch_loc, head_chunk_id, tail_chunk_loc,
                        config.configured_capacity() as usize, config.ring_layout().slots(),
                        first_ptr, first_slots_seq, raw_init.tracked_unwrap(), &initial_chunk,
                        credits, head_right, words_seen, ready,
                    );
                    let tracked (r_role, r_mc) = if mc_reader { (None, Some(reader)) } else { (Some(reader), None) };
                    (None, None, Ghost(None), Some(mproto), Some(bundle), r_role, None, None, cover, Some(initial_chunk), None, r_mc, cover)
                }
            } else {
                let tracked (mc_reader_auth, mc_r_init) = if mc_reader {
                    let tracked (auth, reader) = GhostVarAuth::new(ReaderProgress {
                        ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                        seen: words_seen@, taken: false, republished: false, front_parked: false,
                    });
                    (Some(auth), Some(reader))
                } else {
                    (None, None)
                };
                assert(head_right.word().hist().get(head_right.tip()) == Some((0, entry_cache.origin().seen)));
                let tracked initial_words = InitialQueueWords {
                    producer: credits, head: head_right, entry: entry_cache, seen: words_seen,
                };
                initial_words.expose_snapshot();
                let ghost binding = FirstChunkBinding {
                    head_cell: head_chunk_id,
                    chunk: first_ptr,
                    slots: first_slots_seq,
                };
                if unpack_mp_slots {
                    let ghost unpacked = unpacked_init.unwrap();
                    assert(unpacked_slots_valid(binding.slot_values(), unpacked));
                    assert(initial_words.epoch_view().contains(unpacked.3@));
                    assert(initial_words.words_seen_view().contains(unpacked.3@));
                }
                let tracked (bc, go) = if config.bounded_mode() {
                    (Some(initial_chunk), None)
                } else {
                    (None, Some(initial_chunk))
                };
                (
                    None, None, Ghost(None), None, None, None, None, None, ViewSeen::new(), bc,
                    Some((Ghost(binding), raw_init, unpacked_init, initial_words, go, (entry, waiting), recycler, mc_reader_auth)),
                    mc_r_init, words_seen,
                )
            };
            let ghost mc_head = if mc_reader { Some(head_loc) } else { None };
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(mc_init_seen@);
        }
        let (claim, _mc_checkout, _mc_enrollment, _idle) = verus_exec_expr! {
            QueueClaim::new_for_mc(Ghost(mc_head), Tracked(mc_init_seen), Tracked(mc_reader_initial), Ghost(reserve))
        };
        let (mut roles, (_producer, _consumer), _checkout) = verus_exec_expr! {
            RoleFlags::with_covered_role_start(held.0, held.1, Ghost(head_loc), Ghost(writer_role),
                Ghost(defer_consumer), Ghost(defer_writer), Tracked(cover_seen))
        };
        proof_decl! {
            let tracked idle = _idle.get();
            let tracked producer_right = _producer.0.get();
            let tracked producer_seen = _producer.1.get();
            let tracked consumer_right = _consumer.0.get();
            let tracked consumer_seen = _consumer.1.get();
            let tracked (free_reader_in, held_reader_req, detached_consumer_right) = if attach_single_reader && held.1 {
                let tracked right = consumer_right.tracked_unwrap();
                let tracked reader = init_reader.tracked_unwrap();
                let tracked lease = ReaderLease::bind(head_loc, roles.consumer_flag().id(), right.stamp(), None, reader).with_idle(None);
                (None, Some((right, lease)), None)
            } else if attach_single_reader && !held.1 {
                (init_reader, None, consumer_right)
            } else {
                (None, None, consumer_right)
            };
            let tracked (free_writer_in, held_writer_req, detached_producer_right) = if attach_spsc_any && held.0 {
                let tracked right = producer_right.tracked_unwrap();
                let tracked ws = init_writer_state.tracked_unwrap();
                let tracked lease = WriterLease::bind(roles.producer_flag().id(), right.stamp(), ws);
                (None, Some((right, lease)), None)
            } else if attach_spsc_any && !held.0 {
                (init_parked_writer, None, producer_right)
            } else {
                (None, None, producer_right)
            };
            if let Some(reader) = &free_reader_in {
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                    roles.consumer_flag().initial_free_view().unwrap(),
                    cover_seen@,
                    reader@.seen,
                );
            }
            if let Some(writer) = &free_writer_in {
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                    roles.producer_flag().initial_free_view().unwrap(),
                    cover_seen@,
                    writer.thread_view(),
                );
            }
        }
        let _free_r_receipt = verus_exec_expr! {
            roles.prepare_free_reader_covered(Ghost(head_loc), Tracked(free_reader_in))
        };
        let _free_w_receipt = verus_exec_expr! {
            roles.prepare_free_writer_covered(Tracked(free_writer_in))
        };
        proof_decl! {
            let tracked held_r_enrolled;
            let tracked held_w_enrolled;
        }
        {
            let flag = roles.consumer();
            proof_with! { Tracked(held_reader_req) => Tracked(held_r_enrolled) }
            flag.enroll_initial_held_reader();
        }
        {
            let flag = roles.producer();
            proof_with! { Tracked(held_writer_req) => Tracked(held_w_enrolled) }
            flag.enroll_initial_held_writer();
        }
        proof_decl! {
            let tracked (final_consumer_right, final_reader_lease, reader_enrollment) = if attach_single_reader && held.1 {
                let tracked (r, l, e) = held_r_enrolled.tracked_unwrap();
                (Some(r), Some(l), Some(e))
            } else if attach_single_reader && !held.1 {
                (detached_consumer_right, None, _free_r_receipt.get())
            } else {
                (detached_consumer_right, None, None)
            };
            let tracked (final_producer_right, final_writer_lease, writer_enrollment) = if attach_spsc_any && held.0 {
                let tracked (r, l, e) = held_w_enrolled.tracked_unwrap();
                (Some(r), Some(l), Some(e))
            } else if attach_spsc_any && !held.0 {
                (detached_producer_right, None, _free_w_receipt.get())
            } else {
                (detached_producer_right, None, None)
            };
            let ghost id_loc = identity.id();
        }
        let core = Self {
            tail: CachePadded::new(tail),
            consumer: CachePadded::new(consumer_state),
            producer: CachePadded::new(producer_state),
            shared: CachePadded::new(Shared {
                pool,
                chunks_allocated: allocated,
                roles,
            }),
            config: CachePadded::new(config),
            mc_lock: CachePadded::new(claim),
            bounded_chunk: verus_exec_expr! { Tracked(bounded_chunk) },
            adoption: verus_exec_expr! { Tracked(Some(adoption)) },
            bounded_protocol: verus_exec_expr! { Tracked(bounded_proto) },
            bounded_meta: verus_exec_expr! { Ghost(bounded_meta_val@) },
            growing_protocol: verus_exec_expr! { Tracked(growing_proto) },
            mp_protocol: verus_exec_expr! { Tracked(mp_proto) },
            bounded_mp_protocol: verus_exec_expr! { Tracked(None) },
            inactive_spsc: verus_exec_expr! { Tracked(inactive_spsc) },
            inactive_mp: verus_exec_expr! { Tracked(inactive_mp) },
            inactive_bmp: verus_exec_expr! { Tracked(inactive_bmp) },
            inactive_marker: verus_exec_expr! { Tracked(inactive_marker) },
            bounded_reader_enrollment: verus_exec_expr! { Tracked(reader_enrollment) },
            bounded_writer_enrollment: verus_exec_expr! { Tracked(writer_enrollment) },
            mc_checkout: verus_exec_expr! { _mc_checkout },
            mc_reader_enrollment: verus_exec_expr! { _mc_enrollment },
            recycler_ring: verus_exec_expr! { Tracked(core_ring) },
            identity: verus_exec_expr! { Ghost(id_loc) },
        };
        proof! {
            core.unpublished_here(&pending);
            core.expose_growing_recycler();
            if attach_growing {
                let ghost proto = core.growing_protocol_opt().unwrap();
                if !mc_reader {
                    core.bind_reader_enrollment(proto.reader_id, None);
                } else {
                    core.expose_reader_enrollment_none();
                }
                core.bind_writer_enrollment(proto.writer_id);
                if held.0 {
                    let ghost lease = final_writer_lease.unwrap();
                    euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                        producer_seen@, cover_seen@, lease.progress().required_view(),
                    );
                }
                if held.1 {
                    let ghost lease = final_reader_lease.unwrap();
                    euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                        consumer_seen@, cover_seen@, lease.required_view(),
                    );
                }
            } else if attach_bounded_spmc {
                core.expose_bounded_meta();
                core.expose_bounded_state();
                core.expose_reader_enrollment_none();
                let ghost meta = core.bounded_meta_opt().unwrap();
                core.bind_writer_enrollment(meta.writer);
                assert(meta.binding.pointer() == first_ptr);
                assert(meta.binding.slot_values() == first_slots_seq);
                assert(core.retains_first_chunk(first_ptr, first_slots_seq));
                assert(core.bounded_spsc_attached());
                if held.0 {
                    let ghost lease = final_writer_lease.unwrap();
                    euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                        producer_seen@, cover_seen@, lease.progress().required_view(),
                    );
                }
            } else if attach_mp {
                let ghost proto = core.mp_protocol_opt().unwrap();
                if !mc_reader {
                    core.bind_reader_enrollment(proto.reader_id, None);
                } else {
                    core.expose_reader_enrollment_none();
                }
                if held.1 {
                    let ghost lease = final_reader_lease.unwrap();
                    euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                        consumer_seen@, cover_seen@, lease.required_view(),
                    );
                }
                assert(core.mp_attached());
            }
        }
        proof_with! { |= (Tracked(final_producer_right), Tracked(producer_seen), Tracked(final_consumer_right), Tracked(consumer_seen), Tracked(final_reader_lease), Tracked(final_writer_lease), Tracked(detached_out), Tracked(mp_bundle_out), Tracked(ready), Tracked(pending), _checkout, Tracked(identity), Tracked(idle)) }
        core
    }

    #[inline(always)]
    #[verus_spec(ring =>
        ensures *ring == self.ring_layout(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn ring_config(&self) -> &RingLayout {
        crate::atomics::padding::padded_get(&self.config).ring()
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "shared proof clients read the native bounded credit width"
    )]
    #[verus_spec(window =>
        requires self.bounded_capacity().is_some(),
        ensures window as int == 2 * self.bounded_capacity().unwrap(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn bounded_offer_window(&self) -> i64 {
        let config = crate::atomics::padding::padded_get(&self.config);
        config.window()
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified clients project the actual queue counter"
    )]
    #[verus_spec(counter =>
        ensures *counter == self.head_counter(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn head_word(&self) -> &QueueWord {
        crate::atomics::padding::padded_get(&self.consumer).head_word_ref()
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified clients project the actual queue counter"
    )]
    #[verus_spec(counter =>
        ensures *counter == self.epoch_counter(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn epoch_word(&self) -> &QueueWord {
        self.producer_cursor().epoch_word_ref()
    }

    #[inline(always)]
    #[verus_spec(cursor =>
        ensures cursor.tail_chunk_loc() == self.tail_chunk_loc(), cursor.epoch_word() == self.epoch_counter(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn producer_cursor(&self) -> &ProducerState<Chunk<T, S>> {
        padded_get(&self.producer)
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified clients project the actual queue counter"
    )]
    #[verus_spec(counter =>
        ensures *counter == self.tail_counter(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn tail_word(&self) -> &QueueWord {
        crate::atomics::padding::padded_get(&self.tail)
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified role clients project the actual Core fields"
    )]
    #[verus_spec(roles =>
        ensures *roles == self.role_fields(),
            roles.consumer_flag().reader_head() == Some(self.head_counter().loc()),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn role_flags(&self) -> &RoleFlags {
        proof! { use_type_invariant(self); }
        &crate::atomics::padding::padded_get(&self.shared).roles
    }
}
