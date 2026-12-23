// verus: proven
//! Public construction through the actual initialized shared Core.

#[cfg(verus_keep_ghost)]
use super::role_types::{
    consumer_queue, consumer_sharing_core, producer_queue, producer_sharing_core,
};
use super::{Consumer, Core, Producer, Queue, Role, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::{BoundedHandleStart, BoundedStart};
use crate::queues::core::initial_chunk::InitialChunk;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{MAX_SIZE, rounded_slots};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

type BornHandles<T, P, C, S> = (
    Queue<T, P, C, S>,
    Producer<T, P, S>,
    Consumer<T, C, S>,
    Tracked<InitialChunk<T, S>>,
);

verus! {

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// The pool limits a queue is built with: up to half the range of `usize`.
    pub open spec fn supported_pool_limit(max: usize) -> bool {
        max <= pow2((usize::BITS - 1) as nat)
    }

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

    pub closed spec fn requested_bounded_capacity(&self) -> Option<u64> {
        self.arc().bounded_capacity()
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

    pub closed spec fn starts_bounded(&self, capacity: u64, start: BoundedStart<T, S>) -> bool {
        self.arc().starts_bounded(capacity, start)
    }

    pub closed spec fn starts_bounded_free(&self, capacity: u64, startup: BoundedHandleStart<T, S>) -> bool {
        self.arc().starts_with_free_reader(capacity, !P::MULTI && !C::MULTI, startup)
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
        ensures
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
    )]
    pub fn new(chunk_size: usize) -> Self {
        proof! { crate::queues::verus::chunk_reuse::capacity_limit(); }
        Self::with_pool(chunk_size, 0)
    }

    /// Like [`new`](Self::new), keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(queue =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
    )]
    pub fn with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        proof_decl! { let tracked _birth; }
        proof_with! { => Tracked(_birth) }
        Self::born_with_pool(chunk_size, max_pooled_chunks)
    }

    /// `with_pool`, also naming the stored parameters and returning the custody that only this
    /// queue's first chunk can provide.
    #[inline(never)]
    #[verus_spec(queue =>
        with -> birth: Tracked<InitialChunk<T, S>>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view),
            queue.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            queue.pool_limit() == max_pooled_chunks,
            birth@.head_cell() == queue.arc().head_chunk_id(),
    )]
    pub(in crate::queues) fn born_with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        proof_decl! {
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked first_slots;
            let tracked pending;
            let tracked _words;
            let tracked first_owner;
            let tracked _recycler;
        }
        let core = {
            proof_with! { => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(first_slots), Tracked(pending), Tracked(_words), Tracked(first_owner), _, Tracked(_recycler)) }
            Core::new(chunk_size, max_pooled_chunks, false, false)
        };
        proof_decl! {
            core.first_owner_head(first_slots.0@, first_owner);
        }
        let queue = {
            proof_with! { Tracked(pending) }
            Self::from_core(core)
        };
        proof_with! { |= Tracked(first_owner) }
        queue
    }

    /// `born_with_pool`, returning the first-chunk custody as a plain value so that code outside
    /// the attribute style can hold it.
    #[inline(always)]
    #[verus_spec(out =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.1@.head_cell() == out.0.arc().head_chunk_id(),
    )]
    pub(in crate::queues) fn born_checked(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Tracked<InitialChunk<T, S>>) {
        proof_decl! { let tracked birth; }
        let queue = {
            proof_with! { => Tracked(birth) }
            Self::born_with_pool(chunk_size, max_pooled_chunks)
        };
        (queue, verus_exec_expr! { Tracked(birth) })
    }

    /// `born_with_pool_and_handles`, returning the first-chunk custody as a plain value.
    #[inline(always)]
    #[verus_spec(out =>
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            out.3@.head_cell() == out.0.arc().head_chunk_id(),
            producer_queue::<T, P, C, S>(out.1) == out.0,
            consumer_queue::<T, P, C, S>(out.2) == out.0,
    )]
    pub(in crate::queues) fn born_checked_with_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> BornHandles<T, P, C, S> {
        proof_decl! { let tracked birth; }
        let (queue, producer, consumer) = {
            proof_with! { => (Tracked(birth), _) }
            Self::born_with_pool_and_handles(chunk_size, max_pooled_chunks)
        };
        proof_decl! {
            producer_sharing_core(queue, producer);
            consumer_sharing_core(queue, consumer);
        }
        (
            queue,
            producer,
            consumer,
            verus_exec_expr! { Tracked(birth) },
        )
    }

    /// A queue that holds exactly `capacity` elements: `offer` fails when it is full.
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
            let tracked prepared;
        }
        let mut core = {
            proof_with! { Ghost(attach), Ghost(attach) => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(start), Tracked(pending)) }
            Core::bounded_with_role_start(capacity, false, false)
        };
        {
            proof_with! { Ghost(requested), Ghost(attach), Tracked(start), Tracked(&pending) => Tracked(prepared) }
            core.prepare_bounded_free()
        }
        let queue = {
            proof_with! { Tracked(pending) }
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
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>)
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn new_with_handles(chunk_size: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            crate::queues::verus::chunk_reuse::capacity_limit();
            let tracked producer_seen;
            let tracked consumer_seen;
        }
        let out = {
            proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen)) }
            Self::with_pool_and_handles(chunk_size, 0)
        };
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen)) }
        out
    }

    /// Creates an unbounded queue with chunk reuse and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>)
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn with_pool_and_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked _birth;
            let tracked producer_seen;
            let tracked consumer_seen;
        }
        let out = {
            proof_with! { => (Tracked(_birth), (Tracked(producer_seen), Tracked(consumer_seen))) }
            Self::born_with_pool_and_handles(chunk_size, max_pooled_chunks)
        };
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen)) }
        out
    }

    /// `with_pool_and_handles`, also naming the stored parameters and returning the custody that
    /// only this queue's first chunk can provide.
    #[inline(never)]
    #[verus_spec(out =>
        with -> born: (Tracked<InitialChunk<T, S>>, (Tracked<ViewSeen>, Tracked<ViewSeen>))
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(born.1.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(born.1.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
            out.0.configured_ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            out.0.pool_limit() == max_pooled_chunks,
            born.0@.head_cell() == out.0.arc().head_chunk_id(),
            out.1.arc() == out.0.arc(),
            out.2.arc() == out.0.arc(),
    )]
    pub(in crate::queues) fn born_with_pool_and_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked first_slots;
            let tracked pending;
            let tracked _words;
            let tracked first_owner;
            let tracked _recycler;
        }
        let core = {
            proof_with! { => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(first_slots), Tracked(pending), Tracked(_words), Tracked(first_owner), _, Tracked(_recycler)) }
            Core::new(chunk_size, max_pooled_chunks, !P::MULTI, !C::MULTI)
        };
        proof_decl! {
            core.first_owner_head(first_slots.0@, first_owner);
        }
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(None), Tracked(None) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.1.can_use_at(producer_seen@);
            out.2.can_use_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(first_owner), (Tracked(producer_seen), Tracked(consumer_seen))) }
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
            out.0.requested_bounded_capacity() == Some(capacity as u64),
            out.0.configured_ring_slots() == rounded_slots((capacity as u64 + 1) as u64),
            out.0.configured_ring_slots() > capacity,
            out.0.starts_bounded_with_handles(capacity as u64, seen.2@, &out.2),
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@) && out.1.can_release(seen.0@@),
            out.0.writer_starts_here(seen.2@, &out.1),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@) && out.2.can_release(seen.1@@),
            forall |view: ThreadView| #[trigger] out.0.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.0.producer_checkout_ready(view),
    )]
    pub fn bounded_with_handles(capacity: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let ghost attach = !P::MULTI && !C::MULTI;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked start;
            let tracked pending;
        }
        let mut core = {
            proof_with! { Ghost(attach) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending)) }
            Core::bounded(capacity, !P::MULTI, !C::MULTI)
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
            let tracked consumer_seen = if attach {
                let tracked joined = consumer_seen.join(startup.checkout_seen);
                ThreadView::join_contains(consumer_seen@, startup.checkout_seen@);
                if let Some(right) = &consumer {
                    ThreadView::contains_trans(joined@, consumer_seen@, right.required_view());
                }
                joined
            } else {
                consumer_seen
            };
        }
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(pending), Tracked(reader), Tracked(writer) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.1.can_use_at(producer_seen@);
            out.1.can_release_at(producer_seen@);
            out.0.bind_writer_start(startup, &out.1);
            out.2.can_use_at(consumer_seen@);
            out.2.can_release_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen), Tracked(startup)) }
        out
    }
}
