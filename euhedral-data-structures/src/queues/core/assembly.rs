// verus: proven
//! Physical assembly and projection of the shared queue core.

use super::{
    CachePadded, Chunk, ChunkPool, Config, ConsumerState, ProducerState, QueueClaim, QueueWord,
    RoleFlags, SlotStorage, TaggedSlot,
};
use crate::box_lease;
use crate::queues::chunk::sealed::Sealed;
use crate::queues::queue_utils::MAX_SIZE;
use std::sync::atomic::AtomicUsize;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::storage::PointsTo;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
#[cfg(verus_keep_ghost)]
use crate::box_lease::BoxLease;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::{RoleRight, initialized_for};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::{capacity_fits, capacity_limit};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;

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
            slots.0@.slot_values().len() == self.ring_slots(),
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
        with -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<FirstChunkSlots<T, S>>)
        requires capacity_fits(max_pooled_chunks),
        ensures
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.owns_first_chunk_slots(roles.4@),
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
            let tracked first_slots;
        }
        let config = Config::new(chunk_size);
        let core = {
            proof_with! { => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots)) }
            Self::build(config, max_pooled_chunks, (producer_held, consumer_held))
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots)) }
        core
    }

    /// A queue that never exceeds the requested capacity.
    #[verus_spec(core =>
        with -> roles: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<FirstChunkSlots<T, S>>)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            initialized_for(&core.role_fields().producer_flag(), (roles.0, roles.1), producer_held),
            initialized_for(&core.role_fields().consumer_flag(), (roles.2, roles.3), consumer_held),
            core.owns_first_chunk_slots(roles.4@),
    )]
    pub(in crate::queues) fn bounded(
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
            let tracked first_slots;
        }
        let config = Config::bounded(capacity);
        let core = {
            proof_with! { => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots)) }
            Self::build(config, 0, (producer_held, consumer_held))
        };
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots)) }
        core
    }

    #[verus_spec(core =>
        with -> initial: (Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<Option<RoleRight>>, Tracked<ViewSeen>, Tracked<FirstChunkSlots<T, S>>)
        requires config.valid_credit_window(), capacity_fits(max_pooled_chunks),
        ensures
            initialized_for(&core.role_fields().producer_flag(), (initial.0, initial.1), held.0),
            initialized_for(&core.role_fields().consumer_flag(), (initial.2, initial.3), held.1),
            core.owns_first_chunk_slots(initial.4@),
    )]
    fn build(config: Config, max_pooled_chunks: usize, held: (bool, bool)) -> Self {
        let (roles, (_producer, _consumer)) = RoleFlags::new(held.0, held.1);
        proof_decl! {
            let tracked mut entry;
            let tracked entry_seen;
            let tracked slot_custody;
            let tracked _recycler;
        }
        let first = {
            proof_with! { => (Tracked(entry), Tracked(entry_seen), Tracked(slot_custody)) }
            Chunk::new(config.ring().len())
        };
        let pool = {
            proof_with! { Ghost(|_: Chunk<T, S>| true), Ghost(1) => Tracked(_recycler) }
            ChunkPool::new(max_pooled_chunks)
        };
        proof_decl! {
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(entry_seen@);
            let tracked _credits;
            let tracked _head;
            let tracked _entry_cache;
            let tracked _words_seen;
            let tracked _head_location;
            let tracked _tail_location;
            let tracked _tail_seen;
            let ghost _tail_stamp;
            let tracked _waiting;
            let tracked first_slots;
        }
        let tickets = {
            proof_with! { Tracked(&mut entry), Tracked(entry_seen) => (Tracked(_credits), Tracked(_head), Tracked(_entry_cache), Tracked(_words_seen)) }
            QueueWord::new_tickets(&config)
        };
        let claim = QueueClaim::new();
        let allocated = AtomicUsize::new(0);
        let (first, _lease, _seen) = box_lease::into_raw(first);
        proof_decl! {
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(_seen@@);
        }
        let core = unsafe {
            proof_with! { _lease, _seen, Tracked(slot_custody) => (Tracked(_head_location), Tracked(_tail_location), Tracked(_tail_seen), Ghost(_tail_stamp), Tracked(_waiting), Tracked(first_slots)) }
            Self::assemble(config, pool, first, tickets, roles, (claim, allocated))
        };
        proof_decl! {
            let tracked producer = _producer.0.get();
            let tracked producer_seen = _producer.1.get();
            let tracked consumer = _consumer.0.get();
            let tracked consumer_seen = _consumer.1.get();
        }
        proof_with! { |= (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots)) }
        core
    }

    /// # Safety
    /// The caller transfers the live initialized allocation from the matching raw box conversion.
    /// Initialization and all previous accesses must happen before this transfer, and the caller
    /// must relinquish exclusive destruction rights to the Core. The allocation must contain the
    /// full slot count from the queue configuration.
    #[verus_spec(core =>
        with Tracked(lease): Tracked<BoxLease<Chunk<T, S>>>, Tracked(ready): Tracked<ViewSeen>,
            Tracked(slot_custody): Tracked<S::Initialization>
            -> initial: (
            Tracked<PointsTo<*mut Chunk<T, S>>>,
            Tracked<AtomicPointsTo<*mut Chunk<T, S>>>, Tracked<ViewSeen>, Ghost<nat>,
            Tracked<PointsTo<bool>>, Tracked<FirstChunkSlots<T, S>>,
        )
        requires
            first == lease.pointer(),
            first.addr() != 0,
            lease.value().slot_values().len() == config.ring_layout().slots(),
            S::slots_initialized(lease.value().slot_values(), slot_custody),
            ready@.contains(lease.initialized_at()),
        ensures
            core.role_fields() == roles,
            core.tail_counter() == tickets.0,
            core.head_counter() == tickets.1,
            core.epoch_counter() == tickets.2,
            initial.0@.id() == core.head_chunk_id(),
            *initial.0@.value() == first,
            initial.1@.loc() == core.tail_chunk_loc(),
            initial.1@.hist().is_singleton(initial.3@, (first, initial.2@@)),
            initial.1@.get_timestamp(initial.2@@) == Some(initial.3@),
            initial.4@.id() == core.entry_cache_id(),
            *initial.4@.value() == false,
            core.owns_first_chunk_slots(initial.5@),
            initial.5@.0@.pointer() == first,
            initial.5@.0@.slot_values() == lease.value().slot_values(),
            initial.5@.1 == slot_custody,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn assemble(
        config: Config,
        pool: ChunkPool<T, S>,
        first: *mut Chunk<T, S>,
        tickets: (QueueWord, QueueWord, QueueWord),
        roles: RoleFlags,
        (claim, allocated): (QueueClaim, AtomicUsize),
    ) -> Self {
        let (tail, head, epoch) = tickets;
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
            let tracked first_slots = (
                Ghost(FirstChunkBinding {
                    head_cell: head_initial.id(),
                    chunk: first,
                    slots: lease.value().slot_values(),
                }),
                slot_custody,
            );
        }
        proof_with! { |= (Tracked(head_initial), Tracked(tail_initial), Tracked(tail_view), Ghost(tail_stamp), Tracked(waiting), Tracked(first_slots)) }
        Self {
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
        }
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
        crate::atomics::padding::padded_get(&self.producer).epoch_word_ref()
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
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn role_flags(&self) -> &RoleFlags {
        &crate::atomics::padding::padded_get(&self.shared).roles
    }
}
