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
mod growing_handoff;
pub(super) mod growth;
pub(in crate::queues) mod mp_consume;
pub(in crate::queues) mod mp_reserve;
mod mp_resize;
mod producer_credit;
mod producer_slot;
#[cfg(verus_keep_ghost)]
mod recycler;
mod slot_selection;
use super::initial_chunk::InitialChunk;
use super::{
    CachePadded, Chunk, ChunkPool, Config, ConsumerState, ProducerState, QueueClaim, QueueWord,
    RoleFlags, SlotStorage, TaggedSlot,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::DetachedChunk;
use crate::queues::chunk::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::consumer_claim::Checkout;
use crate::queues::consumer_reader::ReaderEnrollment;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_slots;
use crate::queues::queue_utils::{MAX_SIZE, RingLayout};
#[cfg(verus_keep_ghost)]
use activation::{BoundedStart, InitialQueueWords, initial_entry_matches};
#[cfg(verus_keep_ghost)]
use activation::{UnpackedInitialSlots, unpacked_slots_valid};
use arc_adoption::ArcAdoption;
#[cfg(verus_keep_ghost)]
use arc_adoption::Unpublished;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use recycler::RecyclerStart;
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
use crate::queues::sp_access::verus::multi_producer::ready_for_mp;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, EntryRight, HeadRight, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{capacity_fits, capacity_limit};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

/// Written only occasionally: the pool at chunk boundaries, the role flags when a handle is made, and
/// the statistics. Kept off the hot lines so that traffic never invalidates them.
#[verus_verify]
pub(crate) struct Shared<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) pool: ChunkPool<T, S>,
    pub(super) chunks_allocated: AtomicUsize,
    pub(in crate::queues) roles: RoleFlags,
}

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
#[verus_verify]
pub(crate) struct Core<T, S: SlotStorage<T> = TaggedSlot<T>> {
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
}

verus! {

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
        &&& mc.reader_role() ==> {
            &&& mc.reader_head() == Some(self.head_counter().loc())
            &&& self.mc_checkout@ matches Some(pass) && pass.id() == mc.checkout_id() && pass@.is_none()
            &&& self.mc_reader_enrollment@ matches Some(receipt) && receipt.id() == mc.enrollment_id()
                && receipt.parking_id().is_none() && receipt@.is_some()
        }
        &&& !mc.reader_role() ==> self.mc_checkout@.is_none() && self.mc_reader_enrollment@.is_none()
    }

    /// The identity of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_flag(&self) -> Loc { padded_inner(self.mc_lock).id() }

    /// The atomic cell of the multi-consumer claim flag.
    pub(in crate::queues) closed spec fn claim_cell(&self) -> CellId { padded_inner(self.mc_lock).loc() }

    pub(in crate::queues) closed spec fn mc_reader_enrolled(&self, id: Loc) -> bool {
        self.mc_reader_enrollment@ matches Some(receipt) && receipt@ == Some(id)
    }

    pub(in crate::queues) closed spec fn without_mc_reader_enrollment(&self) -> bool {
        self.mc_reader_enrollment@.is_none()
    }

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
            None => None,
        };
        let tracked receipt = match self.mc_reader_enrollment.borrow() {
            Some(enrollment) => Some(enrollment),
            None => None,
        };
        padded_get(&self.mc_lock).try_take_with(Tracked(shared), Tracked(receipt))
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
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: start.words.seen@,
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
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: start.words.seen@,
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
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: old_start.words.seen@,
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
                ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: parts.5@,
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
    /// An unbounded queue with the configured chunk and recycler sizes.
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
            let ghost binding;
            let tracked raw_init;
            let tracked _unpacked;
            let tracked pending;
            let tracked access;
            let tracked words;
            let tracked _allocation_seen;
            let tracked owner;
            let tracked initial_entry;
            let tracked recycler;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { Ghost(false), Ghost(false), Ghost(mp), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Ghost(binding), Tracked(raw_init), Tracked(_unpacked), Tracked(words), Tracked(_allocation_seen), Tracked(pending), Tracked(owner), Tracked(initial_entry), Tracked(recycler), Tracked(access), _) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_decl! {
            core.bind_growing_start_words(words);
            let tracked first_chunk = owner.tracked_unwrap();
            let tracked first_slots = (Ghost(binding), raw_init.tracked_unwrap());
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots), Tracked(pending), Tracked(words), Tracked(first_chunk), Tracked(initial_entry), Tracked(recycler), Tracked(access)) }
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
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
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
            if unpack_mp { core.starts_bounded_unpacked(capacity as u64, roles.4@) } else { core.starts_bounded(capacity as u64, roles.4@) },
            roles.4@.has_unpacked_slots() == unpack_mp,
            roles.4@.reader_authority().is_some() == mc_reader,
            mc_reader ==> core.mc_reader_enrolled(roles.4@.reader_authority().unwrap().id()),
            !mc_reader ==> core.without_mc_reader_enrollment(),
            core.accepts_adoption(roles.5@),
            roles.6@.id() == core.role_fields().consumer_flag().checkout_id(), roles.6@@.is_none(),
            core.has_adoption_phase(),
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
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
            proof_with! { Ghost(false), Ghost(writer_role), Ghost(mc_reader), Ghost(unpack_mp) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Self::bounded_with_role_start_and_mc(capacity, producer_held, consumer_held)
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
            core.bounded_capacity() == Some(capacity as u64),
            core.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            core.ring_layout().slots() > capacity,
            core.starts_bounded(capacity as u64, roles.4@),
            roles.4@.reader_authority().is_none(),
            core.without_mc_reader_enrollment(),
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
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(false), Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Self::bounded_with_role_start_and_mc(capacity, producer_held, consumer_held)
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    #[inline(always)]
    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool>, Ghost(mc_reader): Ghost<bool>, Ghost(unpack_mp): Ghost<bool> -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<BoundedStart<T, S>>, Tracked<Unpublished>, Tracked<Checkout>)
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
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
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
            let ghost binding;
            let tracked raw_init;
            let tracked unpacked;
            let tracked pending;
            let tracked access;
            let tracked words;
            let tracked allocation_seen;
            let tracked _growing_owner;
            let tracked _initial_entry;
            let tracked mc_reader_auth;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { Ghost(defer_free), Ghost(writer_role), Ghost(unpack_mp), Ghost(mc_reader) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Ghost(binding), Tracked(raw_init), Tracked(unpacked), Tracked(words), Tracked(allocation_seen), Tracked(pending), Tracked(_growing_owner), Tracked(_initial_entry), _, Tracked(access), Tracked(mc_reader_auth)) }
            Self::build(config, 0, (producer_held, consumer_held))
        };
        proof_decl! {
            let tracked tail_view = core.bounded_chunk.borrow().tracked_borrow().tail_view_copy();
            let tracked start = BoundedStart {
                binding, raw_init, unpacked, words, allocation_seen, reader_auth: mc_reader_auth, tail_view,
            };
            start.entry_is_original();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
        core
    }

    #[verus_spec(core =>
        with Ghost(defer_free): Ghost<bool>, Ghost(writer_role): Ghost<bool>, Ghost(mp): Ghost<bool>, Ghost(mc_reader): Ghost<bool> -> initial: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Ghost<FirstChunkBinding<T, S>>, Tracked<Option<S::Initialization>>, Tracked<Option<UnpackedInitialSlots<S>>>, Tracked<InitialQueueWords>, Tracked<ViewSeen>, Tracked<Unpublished>, Tracked<Option<InitialChunk<T, S>>>, Tracked<(EntryRight, PointsTo<bool>)>, Tracked<RecyclerStart<T, S>>, Tracked<Checkout>, Tracked<Option<GhostVarAuth<ReaderProgress>>>)
        requires config.valid_credit_window(), capacity_fits(max_pooled_chunks), defer_free ==> !held.1 && (writer_role ==> !held.0),
        ensures
            initialized_for(&core.role_fields().producer_flag(), (initial.0, initial.1), held.0),
            initialized_for(&core.role_fields().consumer_flag(), (initial.2, initial.3), held.1),
            core.role_fields().consumer_flag().ready() == !defer_free,
            core.role_fields().consumer_flag().needs_initial_reader() == defer_free,
            core.role_fields().consumer_flag().initial_reader_view().is_none(),
            core.role_fields().producer_flag().ready() == !(defer_free && writer_role),
            core.role_fields().producer_flag().needs_initial_writer() == (defer_free && writer_role),
            core.role_fields().producer_flag().writer_head() == if writer_role { Some(core.head_counter().loc()) } else { None },
            core.role_fields().producer_flag().initial_reader_view().is_none(),
            core.head_chunk_id() == initial.4@.head_cell,
            initial.4@.pointer().addr() != 0,
            initial.4@.slot_values().len() == core.ring_slots(),
            initial.5@.is_some() == !(config.bounded_mode() && mp),
            initial.6@.is_some() == (config.bounded_mode() && mp),
            initial.5@ matches Some(raw) ==> {
                &&& core.owns_first_chunk_slots((initial.4, raw))
                &&& initial.7@.epoch_view().contains(S::vacancy_view(raw))
                &&& initial.7@.words_seen_view().contains(S::vacancy_view(raw))
            },
            initial.6@ matches Some(unpacked) ==> {
                &&& unpacked_slots_valid(initial.4@.slot_values(), unpacked)
                &&& initial.7@.epoch_view().contains(unpacked.3@)
                &&& initial.7@.words_seen_view().contains(unpacked.3@)
            },
            core.configuration() == config,
            core.ring_layout() == config.ring_layout(),
            core.bounded_capacity() == if config.bounded_mode() { Some(config.configured_capacity()) } else { None },
            initial.7@.matches(config, core.tail_counter(), core.head_counter(), core.epoch_counter()),
            config.bounded_mode() ==> initial.7@.epoch_view().contains(initial.8@@),
            config.bounded_mode() ==> initial.7@.words_seen_view().contains(initial.8@@),
            initial.14@.is_some() == mc_reader,
            initial.14@ matches Some(auth) ==> {
                &&& core.mc_reader_enrolled(auth.id())
                &&& auth@ == (ReaderProgress {
                    ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial.7@.words_seen_view(),
                })
            },
            !mc_reader ==> core.without_mc_reader_enrollment(),
            core.accepts_adoption(initial.9@),
            initial.13@.id() == core.role_fields().consumer_flag().checkout_id(), initial.13@@.is_none(),
            core.has_adoption_phase(),
            initial.10@.is_some() == !config.bounded_mode(),
            initial.10@ matches Some(owner) ==> {
                &&& core.growing_first_chunk_matches(initial.4@, owner)
                &&& owner.entry_location() == initial.11@.0.word().loc()
            },
            initial_entry_matches(core, initial.7@, initial.11@),
            core.starts_recycler(mp, max_pooled_chunks, initial.12@),
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
            config.bounded_mode() ==> core.bounded_chunk@.unwrap().seen() == initial.8@@,
            config.bounded_mode() ==> core.retains_first_chunk(initial.4@.pointer(), initial.4@.slot_values()),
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
            let tracked (raw_init, unpacked_init, slots_seen) = if config.bounded_mode() && mp {
                let tracked unpacked = S::unpack_initial_slots(initial_chunk.slot_values(), slot_custody);
                let tracked seen = unpacked.3;
                (None, Some(unpacked), seen)
            } else {
                let tracked seen = S::vacancy_seen(&slot_custody);
                (Some(slot_custody), None, seen)
            };
            let tracked credits;
            let tracked head;
            let tracked entry_cache;
            let tracked words_seen;
            let tracked waiting;
            let ghost binding;
            let tracked pending;
            let tracked growing_owner;
            let ghost startup_view;
        }
        let (first, tickets, pool) = if config.is_bounded() {
            let owner = {
                proof_with! { => Tracked(ready) }
                DetachedChunk::from_box(first)
            };
            let first = {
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
                proof_with! { Tracked(&mut entry), Tracked(startup_seen) => (Tracked(credits), Tracked(head), Tracked(entry_cache), Tracked(words_seen)) }
                QueueWord::new_tickets(&config)
            };
            // The recycler keys on the head counter, so it is built once the tickets exist.
            let pool = {
                proof_with! { Ghost(live_accepts::<T, S>(mp, config.ring_layout().slots(), tickets.1.loc())), Ghost(live_required_view::<T, S>()), Ghost(1) => Tracked(recycler) }
                ChunkPool::new(max_pooled_chunks)
            };
            (first, tickets, pool)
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
                proof_with! { Tracked(&mut entry), Tracked(startup_seen) => (Tracked(credits), Tracked(head), Tracked(entry_cache), Tracked(words_seen)) }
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
            let first = {
                proof_with! { => Tracked(lease) }
                owner.into_raw_parts()
            };
            (first, tickets, pool)
        };
        // Bind the role flags to the head while the first chunk is still boxed.
        proof_decl! { let ghost defer_writer = defer_free && writer_role; }
        let (roles, (_producer, _consumer), _checkout) = verus_exec_expr! {
            RoleFlags::with_role_start(held.0, held.1, Ghost(tickets.1.loc()), Ghost(writer_role),
                Ghost(defer_free), Ghost(defer_writer))
        };
        proof_decl! {
            let tracked (mc_reader_auth, mc_reader_initial) = if mc_reader {
                let tracked (auth, reader) = GhostVarAuth::new(ReaderProgress {
                    ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: words_seen@,
                });
                (Some(auth), Some(reader))
            } else {
                (None, None)
            };
            let ghost mc_head = if mc_reader { Some(tickets.1.loc()) } else { None };
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(words_seen@);
        }
        let (claim, _mc_checkout, _mc_enrollment) = verus_exec_expr! {
            QueueClaim::new_for_mc(Ghost(mc_head), Tracked(words_seen), Tracked(mc_reader_initial))
        };
        let allocated = AtomicUsize::new(0);
        proof_decl! {
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(ready@);
        }
        let core = unsafe {
            proof_with! { Tracked(lease), Tracked(ready), Tracked(next), Tracked(next_ready), Ghost(next_stamp), _mc_checkout, _mc_enrollment => (Tracked(waiting), Ghost(binding), Tracked(pending), Tracked(growing_owner)) }
            Self::assemble(config, pool, first, tickets, roles, (claim, allocated))
        };
        proof_decl! {
            assert(head.word().hist().get(head.tip()) == Some((0, entry_cache.origin().seen)));
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(entry_cache.origin().seen);
            let ghost ep_view = credits.epoch_word().hist().thread_view(credits.positions().epoch_stamp);
            let ghost tail_view = credits.tail_word().hist().thread_view(credits.positions().tail_stamp);
            let ghost head_view = head.word().hist().thread_view(head.tip());
            if config.bounded_mode() {
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(ep_view, startup_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(tail_view, ep_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(head_view, tail_view, ready@);
                euhedral_weak_memory::thread_view::ThreadView::contains_trans(words_seen@, head_view, ready@);
            }
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(ep_view, startup_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(tail_view, ep_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(head_view, tail_view, slots_seen@);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(words_seen@, head_view, slots_seen@);
            let tracked initial_words = InitialQueueWords { producer: credits, head, entry: entry_cache, seen: words_seen };
            initial_words.expose_snapshot();
            if config.bounded_mode() && mp {
                let ghost unpacked = unpacked_init.unwrap();
                assert(unpacked_slots_valid(binding.slot_values(), unpacked));
                assert(initial_words.epoch_view().contains(unpacked.3@));
                assert(initial_words.words_seen_view().contains(unpacked.3@));
            }
            let tracked producer = _producer.0.get();
            let tracked producer_seen = _producer.1.get();
            let tracked consumer = _consumer.0.get();
            let tracked consumer_seen = _consumer.1.get();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Ghost(binding), Tracked(raw_init), Tracked(unpacked_init), Tracked(initial_words), Tracked(ready), Tracked(pending), Tracked(growing_owner), Tracked((entry, waiting)), Tracked(recycler), _checkout, Tracked(mc_reader_auth)) }
        core
    }

    /// # Safety
    /// The caller transfers the live initialized allocation from the matching raw box conversion.
    /// Initialization and all previous accesses must happen before this transfer, and the caller
    /// must relinquish exclusive destruction rights to the Core. The allocation must contain the
    /// full slot count from the queue configuration.
    #[verus_spec(core =>
        with Tracked(lease): Tracked<ChunkLease<T, S>>, Tracked(ready): Tracked<ViewSeen>,
            Tracked(next): Tracked<AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(next_ready): Tracked<ViewSeen>, Ghost(next_stamp): Ghost<nat>,
            Tracked(mc_checkout): Tracked<Option<Checkout>>,
            Tracked(mc_enrollment): Tracked<Option<ReaderEnrollment>>
            -> initial: (Tracked<PointsTo<bool>>, Ghost<FirstChunkBinding<T, S>>, Tracked<Unpublished>, Tracked<Option<InitialChunk<T, S>>>)
        requires
            claim_state.0.ready(), !claim_state.0.writer_role(),
            claim_state.0.initial_reader_view().is_none(), claim_state.0.namespace() == claim_namespace(),
            claim_state.0.reader_role() ==> {
                &&& claim_state.0.reader_head() == Some(tickets.1.loc())
                &&& mc_checkout matches Some(pass) && pass.id() == claim_state.0.checkout_id() && pass@.is_none()
                &&& mc_enrollment matches Some(receipt) && receipt.id() == claim_state.0.enrollment_id()
                    && receipt.parking_id().is_none() && receipt@.is_some()
            },
            !claim_state.0.reader_role() ==> mc_checkout.is_none() && mc_enrollment.is_none(),
            lease.binds(first),
            roles.consumer_flag().reader_head() == Some(tickets.1.loc()),
            first == lease.pointer(),
            first.addr() != 0,
            lease.chunk_value().slot_values().len() == config.ring_layout().slots(),
            lease.chunk_value().terminal_empty(),
            ready@.contains(lease.initialized_at()),
            next.loc() == lease.chunk_value().successor_location(),
            next.hist().is_singleton(next_stamp, (ptr::null_mut::<Chunk<T, S>>(), next_ready@)),
            next.get_timestamp(next_ready@) == Some(next_stamp),
        ensures
            core.role_fields() == roles,
            core.growing_recycler() == pool,
            core.configuration() == config,
            core.ring_layout() == config.ring_layout(),
            core.bounded_capacity() == if config.bounded_mode() { Some(config.configured_capacity()) } else { None },
            core.tail_counter() == tickets.0,
            core.head_counter() == tickets.1,
            core.epoch_counter() == tickets.2,
            mc_enrollment matches Some(receipt) ==> receipt@ matches Some(id) ==> core.mc_reader_enrolled(id),
            mc_enrollment.is_none() ==> core.without_mc_reader_enrollment(),
            initial.0@.id() == core.entry_cache_id(),
            *initial.0@.value() == false,
            core.head_chunk_id() == initial.1@.head_cell,
            initial.1@.pointer().addr() != 0,
            initial.1@.slot_values().len() == core.ring_slots(),
            core.accepts_adoption(initial.2@),
            core.has_adoption_phase(),
            initial.3@.is_some() == !config.bounded_mode(),
            initial.3@ matches Some(owner) ==> {
                &&& core.growing_first_chunk_matches(initial.1@, owner)
                &&& owner.entry_location() == lease.chunk_value().entry_location()
            },
            core.without_bounded_protocol(), core.without_reader_enrollment(), core.without_writer_enrollment(),
            initial.1@.pointer() == first,
            initial.1@.slot_values() == lease.chunk_value().slot_values(),
            config.bounded_mode() ==> core.bounded_chunk@.unwrap().seen() == ready@,
            config.bounded_mode() ==> core.retains_first_chunk(first, initial.1@.slot_values()),
        opens_invariants none
        no_unwind
    )]
    unsafe fn assemble(
        config: Config,
        pool: ChunkPool<T, S>,
        first: *mut Chunk<T, S>,
        tickets: (QueueWord, QueueWord, QueueWord),
        roles: RoleFlags,
        claim_state: (QueueClaim, AtomicUsize),
    ) -> Self {
        let (tail, head, epoch) = tickets;
        let (claim, allocated) = claim_state;
        proof_decl! {
            let tracked head_initial;
            let tracked tail_initial;
            let tracked tail_view;
            let ghost tail_stamp;
            let tracked waiting;
        }
        let consumer = {
            proof_with! { => Tracked(head_initial) }
            ConsumerState::new(head, first)
        };
        let producer = {
            proof_with! { => (Tracked(tail_initial), Tracked(tail_view), Ghost(tail_stamp), Tracked(waiting)) }
            ProducerState::new(epoch, first)
        };
        proof_decl! {
            let tracked (adoption, pending) = arc_adoption::new(head_initial.id());
            let ghost binding = FirstChunkBinding {
                head_cell: head_initial.id(),
                chunk: first,
                slots: lease.chunk_value().slot_values(),
            };
            let tracked initial = InitialChunk::new(lease, ready, next, next_stamp, next_ready,
                head_initial, tail_initial, tail_stamp, tail_view);
            let tracked (bounded_chunk, growing_owner) = if config.bounded_mode() {
                (Some(initial), None)
            } else {
                (None, Some(initial))
            };
        }
        let core = Self {
            tail: CachePadded::new(tail),
            consumer: CachePadded::new(consumer),
            producer: CachePadded::new(producer),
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
            bounded_reader_enrollment: verus_exec_expr! { Tracked(None) },
            bounded_writer_enrollment: verus_exec_expr! { Tracked(None) },
            mc_checkout: verus_exec_expr! { Tracked(mc_checkout) },
            mc_reader_enrollment: verus_exec_expr! { Tracked(mc_enrollment) },
        };
        proof! {
            core.unpublished_here(&pending);
            core.expose_growing_recycler();
        }
        proof_with! { |= (Tracked(waiting), Ghost(binding), Tracked(pending), Tracked(growing_owner)) }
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
