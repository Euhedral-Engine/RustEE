// verus: proven
//! Public construction through the actual initialized shared Core.

use super::{Consumer, Core, Multi, Producer, Queue, Role, SlotStorage, TaggedSlot};
use crate::queues::BoundedMpQueueAccess;
use crate::queues::chunk::bounded_mp_types::QueueFresh;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::{BoundedHandleStart, BoundedStart, GrowingStart};
use crate::queues::core::initial_chunk::CoreIdentity;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{MAX_SIZE, rounded_slots};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::BoundedMpAccess;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::capacity_fits;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

type BornHandles<T, P, C, S> = (
    Queue<T, P, C, S>,
    Producer<T, P, S>,
    Consumer<T, C, S>,
    Tracked<CoreIdentity>,
    Tracked<ViewSeen>,
    Tracked<ViewSeen>,
);

#[allow(
    dead_code,
    clippy::type_complexity,
    reason = "ghost receipts erase from native Rust"
)]
pub(crate) type BoundedMpPair<T, C> = (
    Consumer<T, C, TaggedSlot<T>>,
    Producer<T, Multi, TaggedSlot<T>>,
    Tracked<BoundedMpQueueAccess<T>>,
    Tracked<QueueFresh>,
);

verus! {

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    pub open spec fn supported_pool_limit(max: usize) -> bool { capacity_fits(max) }

    /// Every limit up to `2^31` is supported.
    pub proof fn small_pool_limit_supported(max: usize)
        requires max <= 0x8000_0000,
        ensures Self::supported_pool_limit(max),
    {
        assert(pow2(31) == 0x8000_0000) by {
            reveal_with_fuel(vstd::arithmetic::power::pow, 32);
        }
        lemma_pow2_strictly_increases(31, 63);
    }

    /// Pooling nothing is always a supported limit.
    pub(in crate::queues) proof fn no_pooling_supported()
        ensures Self::supported_pool_limit(0),
    {
        Self::small_pool_limit_supported(0);
    }

    pub closed spec fn configured_ring_slots(&self) -> usize {
        self.arc().ring_layout().slots()
    }

    pub closed spec fn pool_limit(&self) -> usize {
        self.arc().growing_recycler().max_spec()
    }

    /// The most retired chunks the queue keeps for reuse.
    pub fn max_pooled_chunks(&self) -> (max: usize)
        ensures max == self.pool_limit(),
    {
        proof { self.bind_arc(); }
        self.core.max_pooled_chunks()
    }

    /// The original chunk, counters, entry and recycler all belong to this queue.
    pub closed spec fn starts_growing(&self, max: usize, start: GrowingStart<T, S>) -> bool {
        &&& start.detached.is_none() == (!P::MULTI && !C::MULTI)
        &&& self.arc().starts_growing(P::MULTI, max, start)
    }

    pub(in crate::queues) proof fn bind_growing(&self, max: usize, start: GrowingStart<T, S>)
        requires self.starts_growing(max, start),
        ensures
            start.detached.is_none() == (!P::MULTI && !C::MULTI),
            self.arc().starts_growing(P::MULTI, max, start),
            self.arc().ring_layout().slots() == self.configured_ring_slots(),
    {}

    /// True when this queue carries the single-role SPSC protocol (bounded or growing).
    pub closed spec fn spsc_ready(&self) -> bool {
        self.arc().spsc_attached()
    }

    /// Publication registry identity of this SPSC queue.
    pub closed spec fn spsc_registry(&self) -> vstd::tokens::InstanceId {
        self.arc().spsc_registry_id()
    }

    pub(in crate::queues) proof fn bind_spsc_ready(&self)
        requires self.spsc_ready(),
        ensures
            self.arc().spsc_attached(),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    pub(super) proof fn expose_spsc_ready(&self)
        ensures
            self.spsc_ready() == self.arc().spsc_attached(),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    pub closed spec fn starts_bounded(&self, capacity: u64, start: BoundedStart<T, S>) -> bool {
        self.arc().starts_bounded(capacity, start)
    }

    pub closed spec fn starts_bounded_free(&self, capacity: u64, startup: BoundedHandleStart<T, S>) -> bool {
        self.shared_checkout() && self.arc().starts_with_free_reader(capacity, !P::MULTI && !C::MULTI, startup)
    }

    pub closed spec fn bounded_startup_covers(startup: BoundedHandleStart<T, S>, view: ThreadView) -> bool {
        startup.attached matches Some(actors) ==> view.contains(actors.slots_seen@)
    }

    pub closed spec fn bounded_producer_startup_covers(startup: BoundedHandleStart<T, S>, view: ThreadView) -> bool {
        startup.attached.is_some() ==> view.contains(startup.producer_startup@)
    }

    pub closed spec fn bounded_producer_startup_view(startup: BoundedHandleStart<T, S>) -> ThreadView {
        startup.producer_startup@
    }

    /// Borrows the constructor's view for the initially free producer flag.
    pub proof fn bounded_producer_checkout_view(
        &self, capacity: u64, tracked startup: &BoundedHandleStart<T, S>,
    ) -> (tracked seen: ViewSeen)
        requires self.starts_bounded_free(capacity, *startup),
        ensures
            self.producer_checkout_ready(seen@),
            seen@ == Self::bounded_producer_startup_view(*startup),
            forall |view: ThreadView| view.contains(seen@)
                ==> #[trigger] self.producer_checkout_ready(view),
    {
        self.bind_arc();
        self.bound_free_start_at_core(capacity, startup);
        let tracked seen = startup.producer_startup;
        ThreadView::contains_refl(seen@);
        seen
    }

    /// Borrows the startup evidence for this queue to obtain a view ready for consumer checkout.
    /// A receiving view that contains this view also satisfies the startup requirement.
    pub proof fn bounded_checkout_view(
        &self, capacity: u64, tracked startup: &BoundedHandleStart<T, S>,
    ) -> (tracked seen: ViewSeen)
        requires self.starts_bounded_free(capacity, *startup),
        ensures
            self.consumer_checkout_ready(seen@),
            forall |view: ThreadView| #[trigger] self.consumer_checkout_ready(view)
                <==> Self::bounded_startup_covers(*startup, view),
            forall |view: ThreadView| view.contains(seen@)
                ==> #[trigger] self.consumer_checkout_ready(view),
    {
        self.bind_arc();
        self.bound_free_start_at_core(capacity, startup);
        let tracked seen = startup.checkout_seen;
        ThreadView::contains_refl(seen@);
        assert(self.consumer_checkout_ready(seen@));
        seen
    }

    pub(in crate::queues) proof fn bound_free_start_at_core(
        &self, capacity: u64, startup: &BoundedHandleStart<T, S>,
    )
        requires self.starts_bounded_free(capacity, *startup),
        ensures
            self.arc().starts_with_free_reader(capacity, !P::MULTI && !C::MULTI, *startup),
            Self::bounded_producer_startup_view(*startup) == startup.producer_startup@,
            forall |view: ThreadView| #[trigger] Self::bounded_startup_covers(*startup, view)
                <==> (startup.attached matches Some(actors) ==> view.contains(actors.slots_seen@)),
    {}

    pub closed spec fn starts_bounded_with_handles(
        &self, capacity: u64, startup: BoundedHandleStart<T, S>, consumer: &Consumer<T, C, S>,
    ) -> bool {
        &&& self.arc().starts_with_handles(capacity, !P::MULTI && !C::MULTI, startup)
        &&& self.arc().reader_matches_start(startup, consumer.carried_reader())
    }

    pub closed spec fn starts_bounded_mp(
        &self, capacity: u64, startup: BoundedHandleStart<T, S>, consumer: &Consumer<T, C, S>,
    ) -> bool {
        &&& P::MULTI
        &&& self.starts_bounded_with_handles(capacity, startup, consumer)
        &&& startup.detached.is_some()
        &&& startup.detached.unwrap().has_unpacked_slots()
        &&& startup.detached.unwrap().reader_authority().is_some()
        &&& if C::MULTI {
            consumer.shared_mp_ready(startup.detached_reader_id().unwrap())
        } else {
            consumer.single_mp_ready(startup.detached_reader_id().unwrap())
        }
    }

    pub(in crate::queues) proof fn open_bounded_with_handles(
        &self, capacity: u64, startup: &BoundedHandleStart<T, S>, consumer: &Consumer<T, C, S>,
    )
        requires self.starts_bounded_with_handles(capacity, *startup, consumer),
        ensures
            self.arc().starts_with_handles(capacity, !P::MULTI && !C::MULTI, *startup),
            self.arc().reader_matches_start(*startup, consumer.carried_reader()),
    {}

    pub closed spec fn writer_starts_here(
        &self, startup: BoundedHandleStart<T, S>, producer: &Producer<T, P, S>,
    ) -> bool {
        startup.attached matches Some(actors) ==> {
            &&& self.arc().writer_enrolled(actors.writer.id())
            &&& producer.carried_writer() matches Some(lease)
                && lease.progress().writer() == actors.writer && lease.progress().entry() == actors.entry
        }
    }

    proof fn bind_writer_start(&self, startup: BoundedHandleStart<T, S>, producer: &Producer<T, P, S>)
        ensures self.writer_starts_here(startup, producer) <==>
            (startup.attached matches Some(actors) ==> {
                &&& self.arc().writer_enrolled(actors.writer.id())
                &&& producer.carried_writer() matches Some(lease)
                    && lease.progress().writer() == actors.writer && lease.progress().entry() == actors.entry
            }),
    {}

    pub(in crate::queues) proof fn bound_handle_start_at_core(
        &self, capacity: u64, startup: &BoundedHandleStart<T, S>,
        producer: &Producer<T, P, S>, consumer: &Consumer<T, C, S>,
    )
        requires
            self.starts_bounded_with_handles(capacity, *startup, consumer),
            self.writer_starts_here(*startup, producer),
            !P::MULTI ==> self.producer_here(producer),
            !C::MULTI ==> self.consumer_here(consumer),
        ensures
            self.arc().starts_with_handles(capacity, !P::MULTI && !C::MULTI, *startup),
            self.arc().reader_matches_start(*startup, consumer.carried_reader()),
            startup.attached matches Some(actors) ==> {
                &&& self.arc().writer_enrolled(actors.writer.id())
                &&& producer.carried_writer() matches Some(lease)
                    && lease.progress().writer() == actors.writer && lease.progress().entry() == actors.entry
            },
            !P::MULTI ==> {
                &&& producer.arc() == self.arc()
                &&& producer.carried() matches Some(right)
                &&& right.matches(&self.arc().role_fields().producer_flag())
            },
            !C::MULTI ==> consumer.arc() == self.arc(),
            P::MULTI && self.starts_bounded_mp(capacity, *startup, consumer) ==> {
                &&& startup.detached.is_some()
                &&& startup.detached.unwrap().has_unpacked_slots()
                &&& startup.detached.unwrap().reader_authority().is_some()
            },
    {
        self.producer_binding_fact(producer);
        self.consumer_binding_fact(consumer);
    }

    pub(in crate::queues) proof fn bound_start_at_core(
        &self, capacity: u64, start: &BoundedStart<T, S>,
    )
        requires self.starts_bounded(capacity, *start),
        ensures self.arc().starts_bounded(capacity, *start),
    {}

}

} // verus!

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// An unbounded queue whose chunks hold `chunk_size` slots, rounded up to a power of two.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    #[verus_spec(queue =>
        with -> birth: Tracked<GrowingStart<T, S>>
        ensures
            queue.starts_growing(0, birth@),
            !P::MULTI && !C::MULTI ==> queue.spsc_ready(),
            queue.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            queue.pool_limit() == 0,
            queue.requested_bounded_capacity().is_none(),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
    )]
    pub fn new(chunk_size: usize) -> Self {
        proof! { crate::queues::verus::chunk_reuse::capacity_limit(); }
        proof_decl! { let tracked birth; }
        let queue = {
            proof_with! { => Tracked(birth) }
            Self::with_pool(chunk_size, 0)
        };
        proof_with! { |= Tracked(birth) }
        queue
    }

    /// Like [`new`](Self::new), keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(queue =>
        with -> birth: Tracked<GrowingStart<T, S>>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            queue.requested_bounded_capacity().is_none(),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
            queue.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            queue.pool_limit() == max_pooled_chunks,
            queue.starts_growing(max_pooled_chunks, birth@),
            !P::MULTI && !C::MULTI ==> queue.spsc_ready(),
    )]
    pub fn with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        proof_decl! {
            let ghost attach = !P::MULTI && !C::MULTI;
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked _reader_lease;
            let tracked _writer_lease;
            let tracked birth;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(P::MULTI), Ghost(attach) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(birth), Tracked(pending), Tracked(access)) }
            Core::new_growing(chunk_size, max_pooled_chunks, false, false)
        };
        let queue = {
            proof_with! { Tracked(pending), Tracked(access) }
            Self::from_core(core)
        };
        proof_with! { |= Tracked(birth) }
        queue
    }

    /// Keep the original core identity while comparing partition identities.
    #[inline(always)]
    #[verus_spec(out =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.1@.valid(),
            out.1@.id() == out.0.arc().identity(),
    )]
    pub(in crate::queues) fn born_checked(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Tracked<CoreIdentity>) {
        proof_decl! { let tracked birth; }
        let queue = {
            proof_with! { => Tracked(birth) }
            Self::with_pool(chunk_size, max_pooled_chunks)
        };
        proof! { queue.bind_growing(max_pooled_chunks, birth); }
        (queue, verus_exec_expr! { Tracked(birth.identity) })
    }

    /// Keep the original core identity alongside the initial handles.
    #[inline(always)]
    #[verus_spec(out =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.3@.valid(),
            out.3@.id() == out.0.arc().identity(),
            !P::MULTI ==> out.1.droppable(out.4@@),
            !C::MULTI ==> out.2.droppable(out.5@@),
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
    )]
    pub(in crate::queues) fn born_checked_with_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> BornHandles<T, P, C, S> {
        proof_decl! { let tracked birth; let tracked produced; let tracked consumed; }
        let (queue, producer, consumer) = {
            proof_with! { => (Tracked(produced), Tracked(consumed), Tracked(birth)) }
            Self::with_pool_and_handles(chunk_size, max_pooled_chunks)
        };
        proof_decl! {
            queue.bind_growing(max_pooled_chunks, birth);
            queue.producer_origin(&producer);
            queue.consumer_origin(&consumer);
        }
        (
            queue,
            producer,
            consumer,
            verus_exec_expr! { Tracked(birth.identity) },
            verus_exec_expr! { Tracked(produced) },
            verus_exec_expr! { Tracked(consumed) },
        )
    }

    /// A queue with room for exactly `capacity` elements. Producers may refuse an item
    /// or stop a fill when they see no free slot.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(queue =>
        with -> start: Tracked<BoundedHandleStart<T, S>>
        requires 1 <= capacity < MAX_SIZE,
        ensures
            queue.requested_bounded_capacity() == Some(capacity as u64),
            queue.configured_ring_slots() == rounded_slots((capacity as u64 + 1) as u64),
            queue.configured_ring_slots() > capacity,
            queue.starts_bounded_free(capacity as u64, start@),
            !P::MULTI && !C::MULTI ==> queue.spsc_ready(),
            P::MULTI || C::MULTI
                ==> (forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view)),
            P::MULTI || C::MULTI
                ==> (forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view)),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view)
                <==> Self::bounded_startup_covers(start@, view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view)
                <==> Self::bounded_producer_startup_covers(start@, view),
    )]
    pub fn bounded(capacity: usize) -> Self {
        proof_decl! {
            let ghost attach = !P::MULTI && !C::MULTI;
            let ghost requested = capacity as u64;
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
            let tracked prepared;
        }
        let mut core = {
            proof_with! { Ghost(attach), Ghost(attach) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Core::bounded_with_role_start(capacity, false, false)
        };
        {
            proof_with! { Ghost(requested), Ghost(attach), Tracked(start), Tracked(&pending) => Tracked(prepared) }
            core.prepare_bounded_free()
        }
        let queue = {
            proof_with! { Tracked(pending), Tracked(access) }
            Self::from_core(core)
        };
        proof! {
            queue.bind_arc();
            queue.bound_free_start_at_core(requested, &prepared);
        }
        proof_with! { |= Tracked(prepared) }
        queue
    }

    /// Creates an unbounded queue and its initial producer and consumer.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<GrowingStart<T, S>>)
        ensures
            out.0.starts_growing(0, seen.2@),
            !P::MULTI && !C::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0
                && out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == 0,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle(),
            out.0.requested_bounded_capacity().is_none(),
            out.1.requested_bounded_capacity().is_none(),
            out.2.requested_bounded_capacity().is_none(),
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@) && out.1.can_release(seen.0@@) && out.1.droppable(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@) && out.2.can_release(seen.1@@) && out.2.droppable(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn new_with_handles(chunk_size: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            crate::queues::verus::chunk_reuse::capacity_limit();
            let tracked producer_seen;
            let tracked consumer_seen;
            let tracked birth;
        }
        let out = {
            proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth)) }
            Self::with_pool_and_handles(chunk_size, 0)
        };
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth)) }
        out
    }

    /// Creates an unbounded queue with chunk reuse and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<GrowingStart<T, S>>)
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            out.0.starts_growing(max_pooled_chunks, seen.2@),
            !P::MULTI && !C::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0
                && out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle(),
            out.0.requested_bounded_capacity().is_none(),
            out.1.requested_bounded_capacity().is_none(),
            out.2.requested_bounded_capacity().is_none(),
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@) && out.1.can_release(seen.0@@) && out.1.droppable(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@) && out.2.can_release(seen.1@@) && out.2.droppable(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn with_pool_and_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let ghost attach = !P::MULTI && !C::MULTI;
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader_lease;
            let tracked writer_lease;
            let tracked birth;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(P::MULTI), Ghost(attach) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(birth), Tracked(pending), Tracked(access)) }
            Core::new_growing(chunk_size, max_pooled_chunks, !P::MULTI, !C::MULTI)
        };
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(reader_lease), Tracked(writer_lease), Tracked(access) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.0.producer_origin(&out.1);
            out.1.can_use_at(producer_seen@);
            out.0.consumer_origin(&out.2);
            out.2.can_use_at(consumer_seen@);
            out.1.can_release_at(producer_seen@);
            out.2.can_release_at(consumer_seen@);
            if attach {
                out.0.bind_spsc_ready();
                let ghost wid = out.1.arc().spsc_writer_id();
                assert forall |id| #[trigger] out.1.arc().writer_enrolled(id) implies
                    crate::queues::WriterLease::writer_id(out.1.carried_writer()) == Some(id) by {
                    out.1.arc().writer_enrollment_unique(id, wid);
                };
                out.1.bind_writer_enrollment();
                out.1.expose_spsc_attached(producer_seen@);
                let ghost rid = out.2.carried_reader().unwrap().physical().id();
                assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                    (out.2.carried_reader() matches Some(lease)
                        && lease.physical().id() == id
                        && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                    out.2.arc().reader_enrollment_unique(id, rid);
                };
                out.2.bind_reader_enrollment();
                out.2.expose_spsc_attached(consumer_seen@);
            }
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth)) }
        out
    }

    /// Creates a bounded queue and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<BoundedHandleStart<T, S>>)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle(),
            out.1.queue_id() == out.0.queue_id(),
            out.2.queue_id() == out.0.queue_id(),
            out.0.requested_bounded_capacity() == Some(capacity as u64),
            out.1.requested_bounded_capacity() == Some(capacity as u64),
            out.2.requested_bounded_capacity() == Some(capacity as u64),
            out.0.configured_ring_slots() == rounded_slots((capacity as u64 + 1) as u64),
            out.0.configured_ring_slots() > capacity,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            out.0.starts_bounded_with_handles(capacity as u64, seen.2@, &out.2),
            P::MULTI ==> out.0.starts_bounded_mp(capacity as u64, seen.2@, &out.2),
            !P::MULTI && !C::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0
                && out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@) && out.1.can_release(seen.0@@) && out.1.droppable(seen.0@@),
            out.0.writer_starts_here(seen.2@, &out.1),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@) && out.2.can_release(seen.1@@) && out.2.droppable(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn bounded_with_handles(capacity: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let ghost attach = !P::MULTI && !C::MULTI;
            let ghost mp_single = P::MULTI && !C::MULTI;
            let ghost mc_reader = P::MULTI && C::MULTI;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
        }
        let mut core = {
            proof_with! { Ghost(attach), Ghost(mc_reader), Ghost(P::MULTI) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
            Core::bounded_for_handles(capacity, !P::MULTI, !C::MULTI)
        };
        proof_decl! {
            let ghost requested = capacity as u64;
            let tracked prepared;
        }
        {
            proof_with! { Ghost(requested), Ghost(attach), Tracked(start), Tracked(&pending), Tracked(consumer), Tracked(producer) => Tracked(prepared) }
            core.prepare_bounded_handles();
        }
        proof_decl! {
            let tracked (startup, consumer, reader, producer, writer) = prepared;
            let tracked producer_seen = if attach {
                let tracked joined = producer_seen.join(startup.producer_startup);
                ThreadView::join_contains(producer_seen@, startup.producer_startup@);
                ThreadView::contains_trans(joined@, producer_seen@, producer.unwrap().required_view());
                joined
            } else {
                producer_seen
            };
            let tracked consumer_seen = if attach || mp_single {
                let tracked joined = consumer_seen.join(startup.checkout_seen);
                ThreadView::join_contains(consumer_seen@, startup.checkout_seen@);
                ThreadView::contains_refl(startup.checkout_seen@);
                if let Some(right) = &consumer {
                    ThreadView::contains_trans(joined@, consumer_seen@, right.required_view());
                }
                if let Some(lease) = &reader {
                    ThreadView::contains_trans(joined@, startup.checkout_seen@, lease.required_view());
                }
                joined
            } else {
                consumer_seen
            };
        }
        #[allow(
            unused_mut,
            reason = "the proof attaches the initial single-consumer view in place"
        )]
        let mut out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(reader), Tracked(writer), Tracked(access) }
            Self::from_core_with_handles(core)
        };
        proof! {
            if mp_single {
                out.2.attach_single_view(consumer_seen);
            }
            out.0.producer_binding_fact(&out.1);
            out.0.consumer_binding_fact(&out.2);
            out.0.producer_origin(&out.1);
            out.0.consumer_origin(&out.2);
            if P::MULTI {
                out.2.expose_mp_ready(startup.detached_reader_id().unwrap());
            }
            out.1.can_use_at(producer_seen@);
            out.1.can_release_at(producer_seen@);
            out.0.bind_writer_start(startup, &out.1);
            if attach {
                out.0.bind_spsc_ready();
                let ghost wid = out.1.arc().spsc_writer_id();
                assert forall |id| #[trigger] out.1.arc().writer_enrolled(id) implies
                    crate::queues::WriterLease::writer_id(out.1.carried_writer()) == Some(id) by {
                    out.1.arc().writer_enrollment_unique(id, wid);
                };
                out.1.bind_writer_enrollment();
                out.1.expose_spsc_attached(producer_seen@);
                let ghost rid = out.2.carried_reader().unwrap().physical().id();
                assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                    (out.2.carried_reader() matches Some(lease)
                        && lease.physical().id() == id
                        && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                    out.2.arc().reader_enrollment_unique(id, rid);
                };
                out.2.bind_reader_enrollment();
                out.2.expose_spsc_attached(consumer_seen@);
            }
            out.2.can_use_at(consumer_seen@);
            out.2.can_release_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(startup)) }
        out
    }
}

#[verus_verify]
impl<T, C: Role> Queue<T, Multi, C, TaggedSlot<T>> {
    /// Creates a bounded multi-producer handle pair together with its verified shared access invariant.
    #[inline]
    #[verus_spec(out =>
        requires 1 <= capacity < MAX_SIZE,
        ensures
            out.0.queue_id() == out.1.queue_id(),
            out.2@@.queue_id() == out.1.queue_id(),
            out.2@@.capacity() == capacity,
            out.2@@.namespace() == _namespace@,
            out.3@.id() == out.2@@.credential_id(),
            out.2@@.matches_producer(&out.1),
            out.2@@.matches_consumer(&out.0),
    )]
    pub(crate) fn bounded_mp_pair(capacity: usize, _namespace: Ghost<int>) -> BoundedMpPair<T, C> {
        proof_decl! {
            let tracked _producer_seen;
            let tracked _consumer_seen;
            let tracked startup;
        }
        let (_queue, producer, consumer) = {
            proof_with! { => (Tracked(_producer_seen), Tracked(_consumer_seen), Tracked(startup)) }
            Self::bounded_with_handles(capacity)
        };
        proof_decl! {
            Multi::permits_shared_ownership();
            _queue.bind_arc();
            _queue.producer_origin(&producer);
            _queue.consumer_origin(&consumer);
            let tracked start = startup.into_detached();
            let tracked (access, fresh) = BoundedMpAccess::from_start(
                &_queue.arc(), capacity, producer.queue_id(), _namespace@, start,
            );
            access.expose_producer_match(&producer);
            access.expose_consumer_match(&consumer);
            let tracked shared = Shared::new(access);
        }
        (
            consumer,
            producer,
            verus_exec_expr! { Tracked(shared) },
            verus_exec_expr! { Tracked(fresh) },
        )
    }
}
