// verus: proven
//! Public construction through the actual initialized shared Core.

use super::{Consumer, Core, Multi, Producer, Queue, Role, SlotStorage, TaggedSlot};
use crate::queues::BoundedMpQueueAccess;
use crate::queues::chunk::bounded_mp_types::QueueFresh;
use crate::queues::consumer_claim::McIdle;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::{BoundedHandleStart, BoundedStart, GrowingStart};
use crate::queues::erased_queue_types::ErasedGrowingStart;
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
    Tracked<ErasedGrowingStart<T, S>>,
    Tracked<ViewSeen>,
    Tracked<ViewSeen>,
    Tracked<Option<McIdle>>,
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

    pub(super) proof fn bind_size_layout(&self)
        ensures self.arc().ring_layout().slots() == self.configured_ring_slots(),
    {}

    pub closed spec fn pool_limit(&self) -> usize {
        self.arc().growing_recycler().max_spec()
    }

    pub(super) proof fn bind_pool_limit(&self)
        ensures self.pool_limit() == self.arc().growing_recycler().max_spec(),
    {}

    /// The most retired chunks the queue keeps for reuse.
    pub fn max_pooled_chunks(&self) -> (max: usize)
        ensures max == self.pool_limit(),
    {
        proof { self.bind_arc(); }
        self.core.max_pooled_chunks()
    }

    /// The original chunk, counters, entry and recycler all belong to this queue.
    pub closed spec fn starts_growing(&self, max: usize, start: GrowingStart<T, S>) -> bool {
        &&& start.detached.is_none()
        &&& self.arc().starts_growing(P::MULTI, max, start)
    }

    pub(in crate::queues) proof fn bind_growing(&self, max: usize, start: GrowingStart<T, S>)
        requires self.starts_growing(max, start),
        ensures
            start.detached.is_none(),
            self.arc().starts_growing(P::MULTI, max, start),
            self.arc().ring_layout().slots() == self.configured_ring_slots(),
    {}

    /// True when this queue carries the single-role SPSC protocol (bounded or growing).
    pub closed spec fn spsc_ready(&self) -> bool {
        &&& self.arc().spsc_attached()
        &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()))
    }

    /// Publication registry identity of this SPSC queue.
    pub closed spec fn spsc_registry(&self) -> vstd::tokens::InstanceId {
        self.arc().spsc_registry_id()
    }

    pub(in crate::queues) proof fn bind_spsc_ready(&self)
        requires self.spsc_ready(),
        ensures
            self.arc().spsc_attached(),
            C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    pub(super) proof fn expose_spsc_ready(&self)
        ensures
            self.spsc_ready() == (self.arc().spsc_attached()
                && (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()))),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    /// True when this queue carries an active live multi-producer protocol (bounded or growing).
    pub closed spec fn mp_ready(&self) -> bool {
        &&& self.arc().mp_attached()
        &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
        &&& (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
            && self.arc().reader_parking_id().is_none())
    }

    pub(in crate::queues) proof fn bind_mp_ready(&self)
        requires self.mp_ready(),
        ensures
            self.arc().mp_attached(),
            C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()),
            !C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                && self.arc().reader_parking_id().is_none(),
    {}

    pub(super) proof fn expose_mp_ready(&self)
        ensures
            self.mp_ready() == (self.arc().mp_attached()
                && (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
                && (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                    && self.arc().reader_parking_id().is_none())),
    {}

    pub closed spec fn starts_bounded(&self, capacity: u64, start: BoundedStart<T, S>) -> bool {
        self.arc().starts_bounded(capacity, start)
    }

    pub closed spec fn starts_bounded_free(&self, capacity: u64, startup: BoundedHandleStart<T, S>) -> bool {
        &&& self.shared_checkout()
        &&& if !P::MULTI && C::MULTI {
            &&& self.arc().bounded_spsc_attached()
            &&& self.arc().bounded_capacity() == Some(capacity)
            &&& self.arc().mc_reader_enrolled(self.arc().spsc_reader_id())
            &&& self.arc().role_fields().consumer_flag().ready()
            &&& self.arc().role_fields().producer_flag().ready()
            &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none()
            &&& self.arc().role_fields().producer_flag().initial_reader_view().is_none()
            &&& startup.attached.is_none()
            &&& startup.detached.is_none()
            &&& startup.mp_bundle.is_none()
        } else if P::MULTI {
            &&& self.arc().bounded_mp_live_ready(capacity)
            &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
            &&& (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                && self.arc().reader_parking_id().is_none())
            &&& self.arc().role_fields().consumer_flag().ready()
            &&& self.arc().role_fields().producer_flag().ready()
            &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none()
            &&& self.arc().role_fields().producer_flag().initial_reader_view().is_none()
            &&& startup.attached.is_none()
            &&& startup.detached.is_none()
            &&& startup.mp_bundle matches Some(bundle)
                && bundle.matches_protocol(self.arc().mp_protocol_opt().unwrap())
        } else {
            self.arc().starts_with_free_reader(capacity, true, startup)
        }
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
            (!P::MULTI && !C::MULTI) ==> self.arc().starts_with_free_reader(capacity, true, *startup),
            (!P::MULTI && C::MULTI) ==> {
                &&& self.arc().bounded_spsc_attached()
                &&& self.arc().mc_reader_enrolled(self.arc().spsc_reader_id())
                &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none()
                &&& self.arc().role_fields().producer_flag().initial_reader_view().is_none()
                &&& startup.attached.is_none()
                &&& startup.detached.is_none()
                &&& startup.mp_bundle.is_none()
            },
            P::MULTI ==> {
                &&& self.arc().bounded_mp_live_ready(capacity)
                &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
                &&& (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                    && self.arc().reader_parking_id().is_none())
                &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none()
                &&& self.arc().role_fields().producer_flag().initial_reader_view().is_none()
                &&& startup.attached.is_none()
                &&& startup.detached.is_none()
                &&& startup.mp_bundle matches Some(bundle)
                    && bundle.matches_protocol(self.arc().mp_protocol_opt().unwrap())
            },
            Self::bounded_producer_startup_view(*startup) == startup.producer_startup@,
            forall |view: ThreadView| #[trigger] Self::bounded_startup_covers(*startup, view)
                <==> (startup.attached matches Some(actors) ==> view.contains(actors.slots_seen@)),
    {}

    pub closed spec fn starts_bounded_with_handles(
        &self, capacity: u64, startup: BoundedHandleStart<T, S>, consumer: &Consumer<T, C, S>,
    ) -> bool {
        if !P::MULTI && C::MULTI {
            &&& self.arc().bounded_spsc_attached()
            &&& self.arc().bounded_capacity() == Some(capacity)
            &&& self.arc().mc_reader_enrolled(self.arc().spsc_reader_id())
            &&& consumer.carried_reader().is_none()
            &&& startup.attached.is_none()
            &&& startup.detached.is_none()
            &&& startup.mp_bundle.is_none()
        } else if P::MULTI {
            &&& self.arc().bounded_mp_live_ready(capacity)
            &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id())
                && consumer.carried_reader().is_none())
            &&& (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                && self.arc().reader_parking_id().is_none())
            &&& startup.attached.is_none()
            &&& startup.detached.is_none()
            &&& startup.mp_bundle matches Some(bundle)
                && bundle.matches_protocol(self.arc().mp_protocol_opt().unwrap())
        } else {
            &&& self.arc().starts_with_handles(capacity, true, startup)
            &&& self.arc().reader_matches_start(startup, consumer.carried_reader())
        }
    }

    pub(in crate::queues) proof fn open_bounded_with_handles(
        &self, capacity: u64, startup: &BoundedHandleStart<T, S>, consumer: &Consumer<T, C, S>,
    )
        requires self.starts_bounded_with_handles(capacity, *startup, consumer), !(!P::MULTI && C::MULTI),
        ensures
            !P::MULTI ==> {
                &&& self.arc().starts_with_handles(capacity, true, *startup)
                &&& self.arc().reader_matches_start(*startup, consumer.carried_reader())
            },
            P::MULTI ==> {
                &&& self.arc().bounded_mp_live_ready(capacity)
                &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id())
                    && consumer.carried_reader().is_none())
                &&& (!C::MULTI ==> self.arc().reader_enrolled(self.arc().mp_reader_id())
                    && self.arc().reader_parking_id().is_none())
                &&& startup.attached.is_none()
                &&& startup.detached.is_none()
                &&& startup.mp_bundle matches Some(bundle)
                    && bundle.matches_protocol(self.arc().mp_protocol_opt().unwrap())
            },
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
            !P::MULTI && !C::MULTI,
            self.producer_here(producer),
            self.consumer_here(consumer),
        ensures
            self.arc().starts_with_handles(capacity, true, *startup),
            self.arc().reader_matches_start(*startup, consumer.carried_reader()),
            startup.attached matches Some(actors) ==> {
                &&& self.arc().writer_enrolled(actors.writer.id())
                &&& producer.carried_writer() matches Some(lease)
                    && lease.progress().writer() == actors.writer && lease.progress().entry() == actors.entry
            },
            producer.arc() == self.arc(),
            producer.carried() matches Some(right)
                && right.matches(&self.arc().role_fields().producer_flag()),
            consumer.arc() == self.arc(),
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

    pub(super) proof fn preserve_queue_with_batch(old_q: &Self, new_q: &Self, batch: u64)
        requires
            C::MULTI,
            batch > 0,
            *new_q.arc() == (*old_q.arc()).with_batch_limit(batch),
            new_q.checkout@ == old_q.checkout@,
        ensures
            new_q.max_consume_batch_spec() == batch,
            new_q.queue_id() == old_q.queue_id(),
            new_q.requested_bounded_capacity() == old_q.requested_bounded_capacity(),
            new_q.configured_ring_slots() == old_q.configured_ring_slots(),
            new_q.pool_limit() == old_q.pool_limit(),
            new_q.spsc_ready() == old_q.spsc_ready(),
            old_q.spsc_ready() ==> new_q.spsc_registry() == old_q.spsc_registry(),
            new_q.mp_ready() == old_q.mp_ready(),
            new_q.has_shared_checkout() == old_q.has_shared_checkout(),
            new_q.shared_consumption() == old_q.shared_consumption(),
            forall |idle: McIdle| #[trigger] new_q.reserved_consumption(idle)
                == old_q.reserved_consumption(idle),
            forall |view: ThreadView| #[trigger] new_q.consumer_checkout_ready(view)
                == old_q.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] new_q.producer_checkout_ready(view)
                == old_q.producer_checkout_ready(view),
            forall |max: usize, start: GrowingStart<T, S>|
                #[trigger] new_q.starts_growing(max, start) == old_q.starts_growing(max, start),
            forall |cap: u64, start: BoundedHandleStart<T, S>|
                #[trigger] new_q.starts_bounded_free(cap, start) == old_q.starts_bounded_free(cap, start),
    {
        (&*old_q.arc()).with_batch_limit_preserves(batch);
        old_q.expose_consumption();
        new_q.expose_consumption();
        old_q.bind_arc();
        new_q.bind_arc();
        old_q.bind_queue_fields();
        new_q.bind_queue_fields();
        old_q.expose_spsc_ready();
        new_q.expose_spsc_ready();
        old_q.expose_mp_ready();
        new_q.expose_mp_ready();
        old_q.bind_pool_limit();
        new_q.bind_pool_limit();
        assert forall |view: ThreadView| #[trigger] new_q.consumer_checkout_ready(view)
            == old_q.consumer_checkout_ready(view) by {
            old_q.consumer_checkout_at(view);
            new_q.consumer_checkout_at(view);
        };
        assert forall |view: ThreadView| #[trigger] new_q.producer_checkout_ready(view)
            == old_q.producer_checkout_ready(view) by {
            old_q.producer_checkout_at(view);
            new_q.producer_checkout_at(view);
        };
    }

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
        with Ghost(reserve): Ghost<bool> -> birth: (Tracked<GrowingStart<T, S>>, Tracked<Option<McIdle>>)
        requires reserve ==> C::MULTI,
        ensures
            queue.shared_consumption() == !reserve,
            birth.1@.is_some() == reserve,
            birth.1@ matches Some(idle) ==> queue.reserved_consumption(idle) && idle.published() == 0,
            queue.starts_growing(0, birth.0@),
            !P::MULTI ==> queue.spsc_ready(),
            P::MULTI ==> queue.mp_ready(),
            queue.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            queue.pool_limit() == 0,
            queue.requested_bounded_capacity().is_none(),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
    )]
    pub fn new(chunk_size: usize) -> Self {
        proof! { crate::queues::verus::chunk_reuse::capacity_limit(); }
        proof_decl! { let tracked birth; let tracked idle; }
        let queue = {
            proof_with! { Ghost(reserve) => (Tracked(birth), Tracked(idle)) }
            Self::with_pool(chunk_size, 0)
        };
        proof_with! { |= (Tracked(birth), Tracked(idle)) }
        queue
    }

    /// Like [`new`](Self::new), keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(queue =>
        with Ghost(reserve): Ghost<bool> -> birth: (Tracked<GrowingStart<T, S>>, Tracked<Option<McIdle>>)
        requires reserve ==> C::MULTI, Self::supported_pool_limit(max_pooled_chunks),
        ensures
            queue.shared_consumption() == !reserve,
            birth.1@.is_some() == reserve,
            birth.1@ matches Some(idle) ==> queue.reserved_consumption(idle) && idle.published() == 0,
            queue.requested_bounded_capacity().is_none(),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
            queue.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            queue.pool_limit() == max_pooled_chunks,
            queue.starts_growing(max_pooled_chunks, birth.0@),
            !P::MULTI ==> queue.spsc_ready(),
            P::MULTI ==> queue.mp_ready(),
    )]
    pub fn with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        proof_decl! {
            let ghost attach = true;
            let ghost mc_reader = C::MULTI;
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked _reader_lease;
            let tracked _writer_lease;
            let tracked birth;
            let tracked idle;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(P::MULTI), Ghost(attach), Ghost(mc_reader), Ghost(reserve) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(_reader_lease), Tracked(_writer_lease), Tracked(birth), Tracked(pending), Tracked(access), Tracked(idle)) }
            Core::new_growing(chunk_size, max_pooled_chunks, false, false)
        };
        let queue = {
            proof_with! { Tracked(pending), Tracked(access) }
            Self::from_core(core)
        };
        proof! {
            queue.expose_consumption();
            queue.expose_spsc_ready();
            queue.expose_mp_ready();
        }
        proof_with! { |= (Tracked(birth), Tracked(idle)) }
        queue
    }

    /// Keep the growing startup evidence while comparing partition identities.
    #[inline(always)]
    #[verus_spec(out =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.0.requested_bounded_capacity().is_none(),
            out.0.shared_consumption(),
            out.0.starts_growing(max_pooled_chunks, out.1@),
            !P::MULTI ==> out.0.spsc_ready(),
            P::MULTI ==> out.0.mp_ready(),
            out.1@.identity.valid(),
            out.1@.identity.id() == out.0.arc().identity(),
    )]
    pub(in crate::queues) fn born_checked(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Tracked<ErasedGrowingStart<T, S>>) {
        proof_decl! { let tracked birth; }
        let queue = {
            proof_with! { Ghost(false) => (Tracked(birth), _) }
            Self::with_pool(chunk_size, max_pooled_chunks)
        };
        proof! { queue.bind_growing(max_pooled_chunks, birth); }
        (queue, verus_exec_expr! { Tracked(birth) })
    }

    /// Keep the growing startup evidence alongside the initial handles.
    #[inline(always)]
    #[verus_spec(out =>
        requires _reserve@ ==> C::MULTI, Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.0.requested_bounded_capacity().is_none(),
            out.1.requested_bounded_capacity().is_none(),
            out.2.requested_bounded_capacity().is_none(),
            out.0.shared_consumption() == !_reserve@,
            out.6@.is_some() == _reserve@,
            out.6@ matches Some(idle) ==> out.0.reserved_consumption(idle)
                && out.2.reserved_consumption(idle) && idle.published() == 0,
            out.0.starts_growing(max_pooled_chunks, out.3@),
            out.3@.identity.valid(),
            out.3@.identity.id() == out.0.arc().identity(),
            !P::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(out.4@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0
                && out.1.droppable(out.4@@),
            !P::MULTI && !C::MULTI ==> out.2.spsc_attached_at(out.5@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek()
                && out.2.droppable(out.5@@),
            !P::MULTI && C::MULTI ==> out.2.spsc_ready()
                && out.2.spsc_registry() == out.0.spsc_registry(),
            P::MULTI ==> out.0.mp_ready(),
            P::MULTI && C::MULTI ==> out.2.mp_ready(),
            P::MULTI && !C::MULTI ==> out.2.mp_attached_at(out.5@@)
                && out.2.mp_consumed() == 0
                && !out.2.mp_held_peek()
                && out.2.droppable(out.5@@),
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
    )]
    pub(in crate::queues) fn born_checked_with_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
        _reserve: Ghost<bool>,
    ) -> BornHandles<T, P, C, S> {
        proof_decl! { let tracked birth; let tracked produced; let tracked consumed; let tracked idle; }
        let (queue, producer, consumer) = {
            proof_with! { Ghost(_reserve@) => (Tracked(produced), Tracked(consumed), Tracked(birth), Tracked(idle)) }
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
            verus_exec_expr! { Tracked(birth) },
            verus_exec_expr! { Tracked(produced) },
            verus_exec_expr! { Tracked(consumed) },
            verus_exec_expr! { Tracked(idle) },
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
            queue.shared_consumption(),
            queue.requested_bounded_capacity() == Some(capacity as u64),
            queue.configured_ring_slots() == rounded_slots((capacity as u64 + 1) as u64),
            queue.configured_ring_slots() > capacity,
            queue.starts_bounded_free(capacity as u64, start@),
            !P::MULTI ==> queue.spsc_ready(),
            P::MULTI ==> queue.mp_ready(),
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
            let tracked prepared;
            let tracked pending;
            let tracked access;
        }
        let core = if !P::MULTI && C::MULTI {
            proof_decl! {
                let tracked _producer;
                let tracked _producer_seen;
                let tracked _writer_lease;
            }
            let core = {
                proof_with! { Ghost(false) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_writer_lease), Tracked(pending), Tracked(access), _) }
                Core::bounded_spmc(capacity, false)
            };
            proof! {
                prepared = BoundedHandleStart {
                    attached: None,
                    checkout_seen: ViewSeen::new(),
                    words_seen: ViewSeen::new(),
                    allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(),
                    detached: None,
                    mp_bundle: None,
                };
            }
            core
        } else if P::MULTI {
            proof_decl! {
                let tracked _consumer;
                let tracked _consumer_seen;
                let tracked _reader_lease;
                let tracked bundle;
            }
            let core = {
                proof_with! { Ghost(C::MULTI), Ghost(false) => (Tracked(_consumer), Tracked(_consumer_seen), Tracked(_reader_lease), Tracked(bundle), Tracked(pending), Tracked(access), _) }
                Core::bounded_mp(capacity, false)
            };
            proof! {
                prepared = BoundedHandleStart {
                    attached: None,
                    checkout_seen: ViewSeen::new(),
                    words_seen: ViewSeen::new(),
                    allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(),
                    detached: None,
                    mp_bundle: Some(bundle),
                };
            }
            core
        } else {
            proof_decl! {
                let tracked _producer;
                let tracked _producer_seen;
                let tracked _consumer;
                let tracked _consumer_seen;
                let tracked start;
            }
            let mut core = {
                proof_with! { Ghost(attach), Ghost(attach) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
                Core::bounded_with_role_start(capacity, false, false)
            };
            {
                proof_with! { Ghost(requested), Ghost(attach), Tracked(start), Tracked(&pending) => Tracked(prepared) }
                core.prepare_bounded_free()
            }
            core
        };
        let queue = {
            proof_with! { Tracked(pending), Tracked(access) }
            Self::from_core(core)
        };
        proof! {
            queue.expose_consumption();
            queue.bind_arc();
            queue.expose_spsc_ready();
            queue.expose_mp_ready();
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
        with Ghost(reserve): Ghost<bool> -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<GrowingStart<T, S>>, Tracked<Option<McIdle>>)
        requires reserve ==> C::MULTI,
        ensures
            out.0.shared_consumption() == !reserve,
            seen.3@.is_some() == reserve,
            seen.3@ matches Some(idle) ==> out.0.reserved_consumption(idle)
                && out.2.reserved_consumption(idle) && idle.published() == 0,
            out.0.starts_growing(0, seen.2@),
            !P::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0,
            !P::MULTI && !C::MULTI ==> out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            !P::MULTI && C::MULTI ==> out.2.spsc_ready()
                && out.2.spsc_registry() == out.0.spsc_registry(),
            P::MULTI ==> out.0.mp_ready(),
            P::MULTI && C::MULTI ==> out.2.mp_ready(),
            P::MULTI && !C::MULTI ==> out.2.mp_attached_at(seen.1@@)
                && out.2.mp_consumed() == 0
                && !out.2.mp_held_peek(),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == 0,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle() && (out.2.permits_shared(None) == !reserve),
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
            let tracked idle;
        }
        let out = {
            proof_with! { Ghost(reserve) => (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth), Tracked(idle)) }
            Self::with_pool_and_handles(chunk_size, 0)
        };
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth), Tracked(idle)) }
        out
    }

    /// Creates an unbounded queue with chunk reuse and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with Ghost(reserve): Ghost<bool> -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<GrowingStart<T, S>>, Tracked<Option<McIdle>>)
        requires Self::supported_pool_limit(max_pooled_chunks), reserve ==> C::MULTI,
        ensures
            out.0.shared_consumption() == !reserve,
            seen.3@.is_some() == reserve,
            seen.3@ matches Some(idle) ==> out.0.reserved_consumption(idle)
                && out.2.reserved_consumption(idle) && idle.published() == 0,
            out.0.starts_growing(max_pooled_chunks, seen.2@),
            !P::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0,
            !P::MULTI && !C::MULTI ==> out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            !P::MULTI && C::MULTI ==> out.2.spsc_ready()
                && out.2.spsc_registry() == out.0.spsc_registry(),
            P::MULTI ==> out.0.mp_ready(),
            P::MULTI && C::MULTI ==> out.2.mp_ready(),
            P::MULTI && !C::MULTI ==> out.2.mp_attached_at(seen.1@@)
                && out.2.mp_consumed() == 0
                && !out.2.mp_held_peek(),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle() && (out.2.permits_shared(None) == !reserve),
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
            let ghost attach = true;
            let ghost mc_reader = C::MULTI;
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader_lease;
            let tracked writer_lease;
            let tracked birth;
            let tracked idle;
            let tracked pending;
            let tracked access;
        }
        let core = {
            proof_with! { Ghost(P::MULTI), Ghost(attach), Ghost(mc_reader), Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(reader_lease), Tracked(writer_lease), Tracked(birth), Tracked(pending), Tracked(access), Tracked(idle)) }
            Core::new_growing(chunk_size, max_pooled_chunks, !P::MULTI, !C::MULTI)
        };
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(reader_lease), Tracked(writer_lease), Tracked(access) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.0.expose_consumption();
            out.2.expose_consumption(None);
            out.0.producer_origin(&out.1);
            out.1.can_use_at(producer_seen@);
            out.0.consumer_origin(&out.2);
            out.2.can_use_at(consumer_seen@);
            out.1.can_release_at(producer_seen@);
            out.2.can_release_at(consumer_seen@);
            out.0.expose_spsc_ready();
            out.0.expose_mp_ready();
            if !P::MULTI {
                out.0.bind_spsc_ready();
                let ghost wid = out.1.arc().spsc_writer_id();
                assert forall |id| #[trigger] out.1.arc().writer_enrolled(id) implies
                    crate::queues::WriterLease::writer_id(out.1.carried_writer()) == Some(id) by {
                    out.1.arc().writer_enrollment_unique(id, wid);
                };
                out.1.bind_writer_enrollment();
                out.1.expose_spsc_attached(producer_seen@);
                if !mc_reader {
                    let ghost rid = out.2.carried_reader().unwrap().physical().id();
                    assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                        (out.2.carried_reader() matches Some(lease)
                            && lease.physical().id() == id
                            && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                        out.2.arc().reader_enrollment_unique(id, rid);
                    };
                    out.2.bind_reader_enrollment();
                    out.2.expose_spsc_attached(consumer_seen@);
                } else {
                    out.2.bind_spsc_ready_from_queue(&out.0);
                }
            } else {
                out.0.bind_mp_ready();
                if !mc_reader {
                    let ghost rid = out.2.carried_reader().unwrap().physical().id();
                    assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                        (out.2.carried_reader() matches Some(lease)
                            && lease.physical().id() == id
                            && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                        out.2.arc().reader_enrollment_unique(id, rid);
                    };
                    out.2.bind_reader_enrollment();
                    out.2.expose_mp_attached(consumer_seen@);
                } else {
                    out.2.bind_mp_ready_from_queue(&out.0);
                }
            }
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(birth), Tracked(idle)) }
        out
    }

    /// Creates a bounded queue and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with Ghost(reserve): Ghost<bool> -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>, Tracked<BoundedHandleStart<T, S>>, Tracked<Option<McIdle>>)
        requires 1 <= capacity < MAX_SIZE, reserve ==> C::MULTI,
        ensures
            out.0.shared_consumption() == !reserve,
            seen.3@.is_some() == reserve,
            seen.3@ matches Some(idle) ==> out.0.reserved_consumption(idle)
                && out.2.reserved_consumption(idle) && idle.published() == 0,
            out.0.issued_producer(&out.1),
            out.0.issued_consumer(&out.2),
            P::MULTI ==> out.1.shared_handle(),
            C::MULTI ==> out.2.shared_handle() && (out.2.permits_shared(None) == !reserve),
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
            !P::MULTI ==> out.0.spsc_ready()
                && out.1.spsc_attached_at(seen.0@@)
                && out.1.spsc_registry() == out.0.spsc_registry()
                && out.1.spsc_ticket() == 0,
            !P::MULTI && !C::MULTI ==> out.2.spsc_attached_at(seen.1@@)
                && out.2.spsc_registry() == out.0.spsc_registry()
                && out.2.spsc_ticket() == 0
                && !out.2.spsc_held_peek(),
            !P::MULTI && C::MULTI ==> out.2.spsc_ready()
                && out.2.spsc_registry() == out.0.spsc_registry(),
            P::MULTI ==> out.0.mp_ready(),
            P::MULTI && C::MULTI ==> out.2.mp_ready(),
            P::MULTI && !C::MULTI ==> out.2.mp_attached_at(seen.1@@)
                && out.2.mp_consumed() == 0
                && !out.2.mp_held_peek(),
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@) && out.1.can_release(seen.0@@) && out.1.droppable(seen.0@@),
            out.0.writer_starts_here(seen.2@, &out.1),
            !P::MULTI ==> out.1.spsc_head_floor() == 0,
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@) && out.2.can_release(seen.1@@) && out.2.droppable(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn bounded_with_handles(capacity: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let ghost attach = !P::MULTI && !C::MULTI;
            let ghost spmc = !P::MULTI && C::MULTI;
            let ghost requested = capacity as u64;
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked reader;
            let tracked writer;
            let tracked startup;
            let tracked idle;
            let tracked pending;
            let tracked access;
        }
        let core = if !P::MULTI && C::MULTI {
            let core = {
                proof_with! { Ghost(reserve) => (Tracked(producer), Tracked(producer_seen), Tracked(writer), Tracked(pending), Tracked(access), Tracked(idle)) }
                Core::bounded_spmc(capacity, true)
            };
            proof! {
                consumer = None;
                consumer_seen = ViewSeen::new();
                reader = None;
                startup = BoundedHandleStart {
                    attached: None,
                    checkout_seen: ViewSeen::new(),
                    words_seen: ViewSeen::new(),
                    allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(),
                    detached: None,
                    mp_bundle: None,
                };
            }
            core
        } else if P::MULTI {
            proof_decl! { let tracked bundle; }
            let core = {
                proof_with! { Ghost(C::MULTI), Ghost(reserve) => (Tracked(consumer), Tracked(consumer_seen), Tracked(reader), Tracked(bundle), Tracked(pending), Tracked(access), Tracked(idle)) }
                Core::bounded_mp(capacity, !C::MULTI)
            };
            proof! {
                producer = None;
                producer_seen = ViewSeen::new();
                writer = None;
                startup = BoundedHandleStart {
                    attached: None,
                    checkout_seen: ViewSeen::new(),
                    words_seen: ViewSeen::new(),
                    allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(),
                    detached: None,
                    mp_bundle: Some(bundle),
                };
            }
            core
        } else {
            proof_decl! {
                idle = None;
                let tracked raw_producer;
                let tracked raw_producer_seen;
                let tracked raw_consumer;
                let tracked raw_consumer_seen;
                let tracked start;
                let tracked prepared;
            }
            let mut core = {
                proof_with! { Ghost(true), Ghost(false), Ghost(false) => (Tracked(raw_producer), Tracked(raw_producer_seen), Tracked(raw_consumer), Tracked(raw_consumer_seen), Tracked(start), Tracked(pending), Tracked(access)) }
                Core::bounded_for_handles(capacity, true, true)
            };
            {
                proof_with! { Ghost(requested), Ghost(true), Tracked(start), Tracked(&pending), Tracked(raw_consumer), Tracked(raw_producer) => Tracked(prepared) }
                core.prepare_bounded_handles();
            }
            proof! {
                let tracked (prep_startup, prep_consumer, prep_reader, prep_producer, prep_writer) = prepared;
                producer = prep_producer;
                consumer = prep_consumer;
                reader = prep_reader;
                writer = prep_writer;
                producer_seen = {
                    let tracked joined = raw_producer_seen.join(prep_startup.producer_startup);
                    ThreadView::join_contains(raw_producer_seen@, prep_startup.producer_startup@);
                    ThreadView::contains_trans(joined@, raw_producer_seen@, producer.unwrap().required_view());
                    joined
                };
                consumer_seen = {
                    let tracked joined = raw_consumer_seen.join(prep_startup.checkout_seen);
                    ThreadView::join_contains(raw_consumer_seen@, prep_startup.checkout_seen@);
                    ThreadView::contains_refl(prep_startup.checkout_seen@);
                    if let Some(right) = &consumer {
                        ThreadView::contains_trans(joined@, raw_consumer_seen@, right.required_view());
                    }
                    if let Some(lease) = &reader {
                        ThreadView::contains_trans(joined@, prep_startup.checkout_seen@, lease.required_view());
                    }
                    joined
                };
                startup = prep_startup;
            }
            core
        };
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(reader), Tracked(writer), Tracked(access) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.0.expose_consumption();
            out.2.expose_consumption(None);
            out.0.bind_arc();
            out.0.producer_binding_fact(&out.1);
            out.0.consumer_binding_fact(&out.2);
            out.0.producer_origin(&out.1);
            out.0.consumer_origin(&out.2);
            out.0.expose_spsc_ready();
            out.0.expose_mp_ready();
            out.1.can_use_at(producer_seen@);
            out.1.can_release_at(producer_seen@);
            out.0.bind_writer_start(startup, &out.1);
            if attach || spmc {
                out.0.bind_spsc_ready();
                let ghost wid = out.1.arc().spsc_writer_id();
                assert forall |id| #[trigger] out.1.arc().writer_enrolled(id) implies
                    crate::queues::WriterLease::writer_id(out.1.carried_writer()) == Some(id) by {
                    out.1.arc().writer_enrollment_unique(id, wid);
                };
                out.1.bind_writer_enrollment();
                out.1.expose_spsc_attached(producer_seen@);
                if attach {
                    let ghost rid = out.2.carried_reader().unwrap().physical().id();
                    assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                        (out.2.carried_reader() matches Some(lease)
                            && lease.physical().id() == id
                            && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                        out.2.arc().reader_enrollment_unique(id, rid);
                    };
                    out.2.bind_reader_enrollment();
                    out.2.expose_spsc_attached(consumer_seen@);
                } else {
                    out.2.bind_spsc_ready_from_queue(&out.0);
                }
            } else {
                out.0.bind_mp_ready();
                if !C::MULTI {
                    let ghost rid = out.2.carried_reader().unwrap().physical().id();
                    assert forall |id: vstd::resource::Loc| #[trigger] out.2.arc().reader_enrolled(id) implies
                        (out.2.carried_reader() matches Some(lease)
                            && lease.physical().id() == id
                            && lease.parking_id() == out.2.arc().reader_parking_id()) by {
                        out.2.arc().reader_enrollment_unique(id, rid);
                    };
                    out.2.bind_reader_enrollment();
                    out.2.expose_mp_attached(consumer_seen@);
                } else {
                    out.2.bind_mp_ready_from_queue(&out.0);
                }
            }
            out.2.can_use_at(consumer_seen@);
            out.2.can_release_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(startup), Tracked(idle)) }
        out
    }
}

#[verus_verify]
impl<T, C: Role> Queue<T, Multi, C, TaggedSlot<T>> {
    /// Creates a bounded multi-producer handle pair together with its verified shared access invariant.
    #[inline]
    #[verus_spec(out =>
        with Ghost(reserve): Ghost<bool> -> issued: Tracked<Option<McIdle>>
        requires 1 <= capacity < MAX_SIZE, reserve ==> C::MULTI,
        ensures
            out.0.permits_shared(None) == !reserve,
            C::MULTI ==> out.0.shared_handle(),
            issued@.is_some() == reserve,
            issued@ matches Some(idle) ==> out.0.reserved_consumption(idle) && idle.published() == 0,
            out.0.queue_id() == out.1.queue_id(),
            out.2@@.queue_id() == out.1.queue_id(),
            out.2@@.capacity() == capacity,
            out.2@@.namespace() == _namespace@,
            out.3@.id() == out.2@@.credential_id(),
            !C::MULTI ==> out.0.bounded_ticket() == 0,
            out.2@@.matches_producer(&out.1),
            out.2@@.matches_consumer(&out.0),
    )]
    pub(crate) fn bounded_mp_pair(capacity: usize, _namespace: Ghost<int>) -> BoundedMpPair<T, C> {
        proof_decl! {
            Multi::permits_shared_ownership();
            let ghost requested = capacity as u64;
            let tracked raw_producer;
            let tracked raw_producer_seen;
            let tracked raw_consumer;
            let tracked raw_consumer_seen;
            let tracked start;
            let tracked pending;
            let tracked access;
            let tracked prepared;
            let tracked shared;
            let tracked fresh;
            let tracked idle;
        }
        let mut core = {
            proof_with! { Ghost(C::MULTI), Ghost(_namespace@), Ghost(reserve) => (Tracked(raw_producer), Tracked(raw_producer_seen), Tracked(raw_consumer), Tracked(raw_consumer_seen), Tracked(start), Tracked(pending), Tracked(access), Tracked(idle)) }
            Core::bounded_for_mp_pair(capacity, !C::MULTI)
        };
        {
            proof_with! { Ghost(requested), Ghost(false), Tracked(start), Tracked(&pending), Tracked(raw_consumer), Tracked(raw_producer) => Tracked(prepared) }
            core.prepare_bounded_handles();
        }
        proof_decl! {
            let tracked (prep_startup, prep_consumer, prep_reader, prep_producer, prep_writer) = prepared;
            let tracked consumer_seen = if !C::MULTI {
                let tracked joined = raw_consumer_seen.join(prep_startup.checkout_seen);
                ThreadView::join_contains(raw_consumer_seen@, prep_startup.checkout_seen@);
                ThreadView::contains_refl(prep_startup.checkout_seen@);
                if let Some(right) = &prep_consumer {
                    ThreadView::contains_trans(joined@, raw_consumer_seen@, right.required_view());
                }
                if let Some(lease) = &prep_reader {
                    ThreadView::contains_trans(joined@, prep_startup.checkout_seen@, lease.required_view());
                }
                joined
            } else {
                raw_consumer_seen
            };
            let tracked detached = prep_startup.into_detached();
        }
        {
            proof_with! { Ghost(capacity), Ghost(_namespace@), Tracked(detached), Tracked(&pending) => (Tracked(shared), Tracked(fresh)) }
            core.attach_bounded_mp_access();
        }
        #[allow(
            unused_mut,
            reason = "the proof attaches the initial single-consumer view in place"
        )]
        let (_queue, producer, mut consumer) = {
            proof_with! { Tracked(prep_producer), Tracked(raw_producer_seen), Tracked(prep_consumer), Tracked(consumer_seen), Tracked(pending), Tracked(prep_reader), Tracked(prep_writer), Tracked(access) }
            Self::from_core_with_handles(core)
        };
        proof! {
            Multi::permits_shared_ownership();
            if !C::MULTI {
                consumer.attach_single_view(consumer_seen);
            }
            _queue.bind_arc();
            _queue.bind_queue_fields();
            _queue.producer_origin(&producer);
            _queue.consumer_origin(&consumer);
            consumer.expose_consumption(None);
            consumer.expose_mp_ready(shared@.consumer_id());
            shared@.expose_producer_match(&producer);
            shared@.expose_consumer_match(&consumer);
        }
        proof_with! { |= Tracked(idle) }
        (
            consumer,
            producer,
            verus_exec_expr! { Tracked(shared) },
            verus_exec_expr! { Tracked(fresh) },
        )
    }
}
