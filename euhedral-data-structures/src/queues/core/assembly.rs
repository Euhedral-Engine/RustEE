// verus: proven
//! Physical assembly and projection of the shared queue core.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod activation;
pub(in crate::queues) mod arc_adoption;
pub(in crate::queues) mod bounded_admission;
mod bounded_free;
mod bounded_loan;
mod bounded_protocol;
mod bounded_refresh;
mod bounded_retirement;
mod chunk_allocation;
pub(in crate::queues) mod chunk_link;
mod growing_handoff;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod growing_protocol;
pub(super) mod growth;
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
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::Checkout;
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
    RawBuildDetached, initial_entry_matches,
};
use arc_adoption::ArcAdoption;
#[cfg(verus_keep_ghost)]
use arc_adoption::Unpublished;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use growing_protocol::prepare_growing_protocol;
#[cfg(verus_keep_ghost)]
use recycler::RecyclerStart;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use slot_selection::{
    SpscActiveFront, spsc_active_chunk_ptr, spsc_active_slots, spsc_consumer_active,
    spsc_consumer_active_later,
};
#[cfg(verus_keep_ghost)]
use std::ptr;
use std::sync::atomic::AtomicUsize;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::storage::PointsTo as HeadChunkPointsTo;
#[cfg(verus_keep_ghost)]
use super::storage::PointsTo;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use crate::queues::consumer_claim::{ConsumerRight, FlagRefused, FlagReleased};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{belongs_to, claim_namespace};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::{RoleRight, initialized_for};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{capacity_fits, capacity_limit};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::resource::Loc;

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
    #[allow(
        dead_code,
        reason = "consumer enrollment is held by the adopted Core only in proofs"
    )]
    bounded_reader_enrollment: Tracked<Option<ReaderEnrollment>>,
    #[allow(dead_code, reason = "the bounded writer's enrollment is erased")]
    bounded_writer_enrollment: Tracked<Option<ReaderEnrollment>>,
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
        &&& self.role_fields().consumer_flag().reader_head() == Some(self.head_counter().loc())
        &&& !padded_inner(self.mc_lock).reader_role() && !padded_inner(self.mc_lock).writer_role()
        &&& padded_inner(self.mc_lock).namespace() == claim_namespace()
        &&& padded_inner(self.mc_lock).ready() && padded_inner(self.mc_lock).initial_reader_view().is_none()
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

    proof fn expose_bounded_meta(&self)
        ensures self.bounded_meta_opt() == self.bounded_meta@,
    {}

    proof fn expose_growing_protocol(&self)
        ensures self.growing_protocol_opt() == self.growing_protocol@,
    {}

    proof fn borrow_bounded_tail_loan<'a>(
        tracked &'a self,
        pointer: *mut Chunk<T, S>,
        slots: Seq<S>,
    ) -> (tracked out: (&'a ChunkLease<T, S>, &'a AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>))
        requires self.retains_first_chunk(pointer, slots),
        ensures
            out.0.binds(pointer),
            out.0.chunk_value().slot_values() == slots,
            self.initial_allocation_view() matches Some(seen) && seen.contains(out.0.initialized_at()),
            out.1.loc() == self.tail_chunk_loc(),
            out.1.hist().contains_timestamp(out.2@),
            out.1.hist().value(out.2@) == pointer,
            forall |stamp: nat| #[trigger] out.1.hist().contains_timestamp(stamp) ==> stamp == out.2@,
    {
        self.bounded_chunk.borrow().tracked_borrow().tail_loan(
            self.head_chunk_id(), self.tail_chunk_loc(), pointer, slots,
        )
    }

    /// The identity of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_flag(&self) -> Loc { padded_inner(self.mc_lock).id() }

    /// The atomic cell of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_cell(&self) -> CellId { padded_inner(self.mc_lock).loc() }

    /// The most retired chunks the growing recycler keeps.
    pub(in crate::queues) fn max_pooled_chunks(&self) -> (max: usize)
        ensures max == self.growing_recycler().max_spec(),
    {
        proof { self.expose_growing_recycler(); }
        padded_get(&self.shared).pool.max()
    }

    /// Takes the multi-consumer claim, or returns the refusal of the claim flag's load.
    #[inline(always)]
    pub(in crate::queues) fn try_take_claim(&self)
        -> ((acquired, right, refused): (bool, Tracked<Option<ConsumerRight>>, Tracked<Option<FlagRefused>>))
        ensures
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.claim_flag()),
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.claim_flag()
                && refusal.cell() == self.claim_cell()),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        padded_get(&self.mc_lock).try_take()
    }

    /// Releases the multi-consumer claim taken from this core.
    #[inline(always)]
    pub(in crate::queues) fn release_claim_right(&self, Tracked(right): Tracked<ConsumerRight>)
        -> (released: Tracked<FlagReleased>)
        requires belongs_to(right, self.claim_flag()),
        ensures
            released@.flag() == self.claim_flag(), released@.cell() == self.claim_cell(),
            released@.acquired() == right.0@.0,
            released@.store().timestamp > right.0@.0,
            released@.store().order == Ordering::Release,
            released@.store().message_view.contains(right.1@),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        padded_get(&self.mc_lock).release_right(Tracked(right))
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
        &&& self.owns_first_chunk_slots(start.slots)
        &&& self.retains_first_chunk(start.slots.0@.pointer(), start.slots.0@.slot_values())
        &&& self.bounded_chunk@.unwrap().seen() == start.allocation_seen@
        &&& start.words.matches(self.configuration(), self.tail_counter(), self.head_counter(),
            self.epoch_counter())
    }

    pub(in crate::queues) closed spec fn initial_allocation_view(&self) -> Option<ThreadView> {
        if self.bounded_chunk@ is Some { Some(self.bounded_chunk@.unwrap().seen()) } else { None }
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
        let tracked BoundedStart { slots, words, allocation_seen } = start;
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        (slots, producer, head, entry, seen, allocation_seen)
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
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked _identity;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { Ghost(false), Ghost(false), Ghost(mp), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(detached), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity)) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked (first_slots, words, owner, initial_entry, recycler) = detached.tracked_unwrap();
            core.bind_growing_start_words(words);
            let tracked first_chunk = owner.tracked_unwrap();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots), Tracked(pending), Tracked(words), Tracked(first_chunk), Tracked(initial_entry), Tracked(recycler), Tracked(access)) }
        core
    }

    /// An unbounded queue core for `Queue` constructors, attaching the SPSC growing protocol when `!mp && attach`.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(mp): Ghost<bool>, Ghost(attach): Ghost<bool> -> roles: GrowingBuildOut<T, S>
        requires
            capacity_fits(max_pooled_chunks),
            attach ==> !mp && producer_held == consumer_held,
        ensures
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
            roles.5@.is_some() == (attach && producer_held),
            attach && consumer_held ==> {
                let right = roles.2@.unwrap();
                let lease = roles.4@.unwrap();
                &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                &&& lease.head() == core.head_counter().loc()
                &&& lease.at_published_head() && lease.ready_to_return()
                &&& lease.parking_id() == right.parking_id() && lease.parking_id().is_none()
                &&& roles.3@@.contains(lease.required_view())
                &&& core.reader_enrolled(lease.physical().id())
                &&& lease.physical().id() == core.spsc_reader_id()
                &&& lease.physical()@.published == 0 && !lease.physical()@.front_parked
            },
            attach && producer_held ==> {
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
            attach ==> core.growing_spsc_ready(max_pooled_chunks) && core.spsc_attached(),
    )]
    pub(in crate::queues) fn new_growing(
        chunk_size: usize,
        max_pooled_chunks: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        proof_decl! {
            let ghost defer_free = attach && !consumer_held;
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader_lease;
            let tracked writer_lease;
            let tracked detached;
            let tracked _allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked identity;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(attach), Ghost(mp), Ghost(attach) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(detached), Tracked(_allocation_seen), Tracked(pending), Tracked(access), Tracked(identity)) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked start = if attach {
                GrowingStart { detached: None, identity }
            } else {
                let tracked (first_slots, words, owner, initial_entry, recycler) = detached.tracked_unwrap();
                core.bind_growing_start_words(words);
                let tracked first_chunk = owner.tracked_unwrap();
                core.first_owner_head(first_slots.0@, first_chunk);
                GrowingStart {
                    detached: Some(GrowingDetached {
                        slots: first_slots, owner: first_chunk, words, entry: initial_entry, recycler,
                    }),
                    identity,
                }
            };
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(start), Tracked(pending), Tracked(access)) }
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
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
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
            proof_with! { Ghost(false), Ghost(writer_role) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Self::bounded_with_role_start(capacity, producer_held, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    /// Prepares the original flags for constructor-owned bounded roles.
    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>)
        requires 1 <= capacity < MAX_SIZE, defer_free ==> !consumer_held && (writer_role ==> !producer_held),
        ensures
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
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
    )]
    pub(in crate::queues) fn bounded_with_role_start(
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
            let tracked allocation_seen;
            let tracked pending;
            let tracked access;
            let tracked _identity;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(false), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(detached), Tracked(allocation_seen), Tracked(pending), Tracked(access), Tracked(_identity)) }
            Self::build(config, 0, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked (first_slots, words, _growing_owner, _initial_entry, _recycler) = detached.tracked_unwrap();
            let tracked start = BoundedStart { slots: first_slots, words, allocation_seen };
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool>, Ghost(mp): Ghost<bool>, Ghost(attach_growing): Ghost<bool> -> initial: BuildOut<T, S>
        requires
            config.valid_credit_window(), capacity_fits(max_pooled_chunks),
            defer_free ==> !held.1 && (writer_role ==> !held.0),
            attach_growing ==> !config.bounded_mode() && !mp && writer_role && defer_free == !held.1 && held.0 == held.1
                && config.credit_window() == 2 * (config.ring_layout().slots() as int - 1),
        ensures
            core.configuration() == config,
            core.ring_layout() == config.ring_layout(),
            core.bounded_capacity() == if config.bounded_mode() { Some(config.configured_capacity()) } else { None },
            core.growing_recycler().max_spec() == max_pooled_chunks,
            core.accepts_adoption(initial.8@), core.has_adoption_phase(),
            initial.9@.id() == core.role_fields().consumer_flag().checkout_id(), initial.9@@.is_none(),
            initial.10@.valid(), initial.10@.id() == core.identity(),
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            initial.6@.is_some() == !attach_growing,
            initial.4@.is_some() == (attach_growing && held.1),
            initial.5@.is_some() == (attach_growing && held.0),
            if attach_growing {
                &&& core.growing_spsc_ready(max_pooled_chunks)
                &&& core.spsc_attached()
                &&& core.without_bounded_protocol()
                &&& core.role_fields().consumer_flag().ready()
                &&& core.role_fields().producer_flag().ready()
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
            } else {
                let d = initial.6@.unwrap();
                &&& initialized_for(&core.role_fields().producer_flag(), (initial.0, initial.1), held.0)
                &&& initialized_for(&core.role_fields().consumer_flag(), (initial.2, initial.3), held.1)
                &&& core.role_fields().consumer_flag().ready() == !defer_free
                &&& core.role_fields().consumer_flag().needs_initial_reader() == defer_free
                &&& core.role_fields().producer_flag().ready() == !(defer_free && writer_role)
                &&& core.role_fields().producer_flag().needs_initial_writer() == (defer_free && writer_role)
                &&& core.role_fields().producer_flag().initial_writer_start().is_none()
                &&& core.owns_first_chunk_slots(d.0)
                &&& d.1.matches(config, core.tail_counter(), core.head_counter(), core.epoch_counter())
                &&& d.2.is_some() == !config.bounded_mode()
                &&& d.2 matches Some(owner) ==> {
                    &&& core.growing_first_chunk_matches(d.0.0@, owner)
                    &&& owner.entry_location() == d.3.0.word().loc()
                }
                &&& initial_entry_matches(core, d.1, d.3)
                &&& core.starts_recycler(mp, max_pooled_chunks, d.4)
                &&& core.without_bounded_protocol() && core.without_reader_enrollment() && core.without_writer_enrollment()
                &&& (config.bounded_mode() ==> core.bounded_chunk@.unwrap().seen() == initial.7@@)
                &&& (config.bounded_mode() ==> core.retains_first_chunk(d.0.0@.pointer(), d.0.0@.slot_values()))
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
        }
        let first = {
            proof_with! { => (Tracked(entry), Tracked(entry_seen), Tracked(slot_custody), Tracked(next), Tracked(next_ready), Ghost(next_stamp)) }
            Chunk::new(config.ring().len())
        };
        proof_decl! {
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(entry_seen@);
            let tracked credits;
            let tracked head_right;
            let tracked entry_cache;
            let tracked words_seen;
            let tracked ready;
            let tracked lease;
            let tracked head_initial;
            let tracked tail_initial;
            let tracked tail_view;
            let ghost tail_stamp;
            let tracked waiting;
        }
        let (tail, head, epoch) = {
            proof_with! { Tracked(&mut entry), Tracked(entry_seen) => (Tracked(credits), Tracked(head_right), Tracked(entry_cache), Tracked(words_seen)) }
            QueueWord::new_tickets(&config)
        };
        // The recycler keys on the head counter, so it is built once the tickets exist.
        let pool = {
            proof_with! { Ghost(live_accepts::<T, S>(mp, config.ring_layout().slots(), head.loc())), Ghost(live_required_view::<T, S>()), Ghost(1) => Tracked(recycler) }
            ChunkPool::new(max_pooled_chunks)
        };
        let claim = QueueClaim::new();
        let allocated = AtomicUsize::new(0);
        let owner = {
            proof_with! { => Tracked(ready) }
            DetachedChunk::from_box(first)
        };
        let first_ptr = {
            proof_with! { => Tracked(lease) }
            owner.into_raw_parts()
        };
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
            let ghost head_loc = consumer_state.head_word().loc();
            let ghost tail_loc = tail.loc();
            let ghost epoch_loc = producer_state.epoch_word().loc();
            let ghost head_chunk_id = consumer_state.head_chunk_id();
            let ghost tail_chunk_loc = producer_state.tail_chunk_loc();
            let ghost waiting_id = producer_state.waiting_id();
            let ghost first_slots_seq = lease.chunk_value().slot_values();
            let ghost defer_writer = defer_free && writer_role;
            let tracked (adoption, pending) = arc_adoption::new(head_chunk_id);
            let tracked identity = CoreIdentity::new();
            let tracked initial_chunk = InitialChunk::new(lease, ready, next, next_stamp, next_ready,
                head_initial, tail_initial, tail_stamp, tail_view);
            let tracked (
                growing_proto, init_reader, init_writer_state, init_parked_writer, cover_seen,
                bounded_chunk, detached_out,
            ) = if attach_growing {
                let tracked (proto, reader, writer_opt, parked_opt, cover) = prepare_growing_protocol::<T, S>(
                    head_loc, tail_loc, epoch_loc, head_chunk_id, tail_chunk_loc, waiting_id,
                    config.ring_layout().slots(), max_pooled_chunks, first_ptr, first_slots_seq,
                    slot_custody, initial_chunk, credits, head_right, entry_cache, words_seen,
                    entry, waiting, recycler, defer_writer,
                );
                (Some(proto), Some(reader), writer_opt, parked_opt, cover, None, None)
            } else {
                assert(head_right.word().hist().get(head_right.tip()) == Some((0, entry_cache.origin().seen)));
                let tracked initial_words = InitialQueueWords {
                    producer: credits, head: head_right, entry: entry_cache, seen: words_seen,
                };
                initial_words.expose_snapshot();
                let tracked first_slots = (
                    Ghost(FirstChunkBinding {
                        head_cell: head_chunk_id,
                        chunk: first_ptr,
                        slots: first_slots_seq,
                    }),
                    slot_custody,
                );
                let tracked (bc, go) = if config.bounded_mode() {
                    (Some(initial_chunk), None)
                } else {
                    (None, Some(initial_chunk))
                };
                (None, None, None, None, ViewSeen::new(), bc, Some((first_slots, initial_words, go, (entry, waiting), recycler)))
            };
        }
        let (mut roles, (_producer, _consumer), _checkout) = verus_exec_expr! {
            RoleFlags::with_covered_role_start(held.0, held.1, Ghost(head_loc), Ghost(writer_role),
                Ghost(defer_free), Ghost(defer_writer), Tracked(cover_seen))
        };
        proof_decl! {
            let tracked producer_right = _producer.0.get();
            let tracked producer_seen = _producer.1.get();
            let tracked consumer_right = _consumer.0.get();
            let tracked consumer_seen = _consumer.1.get();
            let tracked (free_reader_in, held_reader_req, detached_consumer_right) = if attach_growing && held.1 {
                let tracked right = consumer_right.tracked_unwrap();
                let tracked reader = init_reader.tracked_unwrap();
                let tracked lease = ReaderLease::bind(head_loc, roles.consumer_flag().id(), right.stamp(), None, reader).with_idle(None);
                (None, Some((right, lease)), None)
            } else if attach_growing && !held.1 {
                (init_reader, None, consumer_right)
            } else {
                (None, None, consumer_right)
            };
            let tracked (free_writer_in, held_writer_req, detached_producer_right) = if attach_growing && held.0 {
                let tracked right = producer_right.tracked_unwrap();
                let tracked ws = init_writer_state.tracked_unwrap();
                let tracked lease = WriterLease::bind(roles.producer_flag().id(), right.stamp(), ws);
                (None, Some((right, lease)), None)
            } else if attach_growing && !held.0 {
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
            let tracked (final_consumer_right, final_reader_lease, reader_enrollment) = if attach_growing && held.1 {
                let tracked (r, l, e) = held_r_enrolled.tracked_unwrap();
                (Some(r), Some(l), Some(e))
            } else if attach_growing && !held.1 {
                (detached_consumer_right, None, _free_r_receipt.get())
            } else {
                (detached_consumer_right, None, None)
            };
            let tracked (final_producer_right, final_writer_lease, writer_enrollment) = if attach_growing && held.0 {
                let tracked (r, l, e) = held_w_enrolled.tracked_unwrap();
                (Some(r), Some(l), Some(e))
            } else if attach_growing && !held.0 {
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
            bounded_protocol: verus_exec_expr! { Tracked(None) },
            bounded_meta: verus_exec_expr! { Ghost(None) },
            growing_protocol: verus_exec_expr! { Tracked(growing_proto) },
            bounded_reader_enrollment: verus_exec_expr! { Tracked(reader_enrollment) },
            bounded_writer_enrollment: verus_exec_expr! { Tracked(writer_enrollment) },
            identity: verus_exec_expr! { Ghost(id_loc) },
        };
        proof! {
            core.unpublished_here(&pending);
            core.expose_growing_recycler();
            if attach_growing {
                let ghost proto = core.growing_protocol_opt().unwrap();
                core.bind_reader_enrollment(proto.reader_id, None);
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
            }
        }
        proof_with! { |= (Tracked(final_producer_right), Tracked(producer_seen), Tracked(final_consumer_right), Tracked(consumer_seen), Tracked(final_reader_lease), Tracked(final_writer_lease), Tracked(detached_out), Tracked(ready), Tracked(pending), _checkout, Tracked(identity)) }
        core
    }

    #[inline(always)]
    #[verus_spec(ring =>
        ensures *ring == self.ring_layout(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn ring_config(&self) -> &RingLayout {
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
    fn bounded_offer_window(&self) -> i64 {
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
