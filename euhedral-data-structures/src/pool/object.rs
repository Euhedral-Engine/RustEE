// verus: proven
use vstd::prelude::*;

use crate::cleanup::{clear_vec, discard_vec};
use crate::collections::vec_support::{vec_pop_reserved, vec_with_capacity};
use crate::queues::{Consumer, Multi, Single};

#[cfg(verus_keep_ghost)]
use super::capacity::MAX_CAPACITY;
use super::capacity::{PoolCapacityError, validate_capacity};
use super::pooled::Pooled;
use super::queue_boundary::{
    OwnsOccurrence, QueueAccess, ReadBatch, bounded_pair, clear_shared_batch, clear_single, poll,
    refill,
};
#[cfg(verus_keep_ghost)]
use super::queue_boundary::{QueueFresh, QueueRead, QueueShared};
#[cfg(verus_keep_ghost)]
use super::recycler::OfferReceipt;
use super::recycler::{PoolRecycler, ReturnOwner};
use super::return_drop::Reset;

#[cfg(verus_keep_ghost)]
use super::queue_boundary::{Occurrence, SharedClear, consumer_id, producer_id};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim_namespace;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_power_of_two;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_slots;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

/// Default bounded capacity for both object pools.
pub const DEFAULT_CAPACITY: usize = 8_192;

/// Maximum size of a refill into a single-owner pool's checkout buffer.
pub const MAX_BATCH: usize = 256;

proof fn default_capacity_is_valid()
    ensures 1 <= DEFAULT_CAPACITY <= MAX_CAPACITY, rounded_slots(DEFAULT_CAPACITY as u64) == DEFAULT_CAPACITY,
{
    assert(1 <= DEFAULT_CAPACITY <= MAX_CAPACITY) by (compute);
    assert(pow2(13) == DEFAULT_CAPACITY) by {
        assert(DEFAULT_CAPACITY == 8192) by (compute);
        reveal_with_fuel(vstd::arithmetic::power::pow, 15);
    }
    rounded_power_of_two(DEFAULT_CAPACITY as u64, 13);
}

/// Single-consumer bounded object pool (`&mut self` checkout, multi-producer return).
///
/// Any thread may return items through [`recycle`](Self::recycle) or a [`PoolRecycler<T>`].
/// Automatic cleanup contains destructor panics and continues through buffered and queued items.
#[verifier::reject_recursive_types(T)]
pub struct SinglePool<T> {
    consumer: Consumer<T, Single>,
    producer: ReturnOwner<T>,
    access: QueueAccess<T>,
    buffer: CheckoutBuffer<T>,
    #[allow(dead_code, reason = "buffer ownership is tracked only by proofs")]
    occurrences: Tracked<Seq<OwnsOccurrence<T>>>,
    batch: usize,
    capacity: usize,
}

/// Multi-consumer bounded object pool (`&self` checkout and return from any thread).
///
/// [`take`](Self::take) polls once and returns `None` at once on a miss.
/// Automatic cleanup contains destructor panics and continues through queued items.
#[verifier::reject_recursive_types(T)]
pub struct SharedPool<T> {
    consumer: Consumer<T, Multi>,
    producer: ReturnOwner<T>,
    access: QueueAccess<T>,
    capacity: usize,
}

#[repr(transparent)]
pub(super) struct CheckoutBuffer<T>(Vec<T>);

impl<T> CheckoutBuffer<T> {
    pub(super) fn discard(&mut self)
        no_unwind
    {
        discard_vec(&mut self.0);
    }
}

/// A checkout either serves its existing buffer or refills it from the queue.
#[allow(dead_code, reason = "used only in proof receipts")]
pub ghost enum Checkout<T> {
    Buffered,
    Refilled(ReadBatch<T>),
    Polled(Option<ReadBatch<T>>),
}


#[allow(dead_code, reason = "checkout receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CheckoutReceipt<T> {
    pub ghost queue: Loc,
    pub ghost capacity: usize,
    pub ghost gate: Loc,
    pub ghost source: Checkout<T>,
    pub item: Option<OwnsOccurrence<T>>,
}

impl<T> CheckoutReceipt<T> {
    pub open spec fn matches(self, queue: Loc, capacity: usize, gate: Loc, result: Option<T>) -> bool {
        &&& self.queue == queue && self.capacity == capacity && self.gate == gate
        &&& self.item.is_some() == result.is_some()
        &&& result matches Some(value) ==> self.item.unwrap().occurrence().value == value
    }
}

/// Source and custody of the value selected by checkout or the factory.
#[allow(dead_code, reason = "factory receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub tracked struct FactoryReceipt<T> {
    pub ghost checkout: CheckoutReceipt<T>,
    pub ghost hit: Option<T>,
    pub selected: OwnsOccurrence<T>,
}

impl<T> FactoryReceipt<T> {
    pub open spec fn matches(self, queue: Loc, capacity: usize, gate: Loc, result: T) -> bool {
        &&& self.checkout.matches(queue, capacity, gate, self.hit)
        &&& self.selected.occurrence().value == result
        &&& self.hit matches Some(item) ==> item == result
            && self.selected.occurrence() == self.checkout.item.unwrap().occurrence()
    }

    proof fn from_selection(tracked checkout: CheckoutReceipt<T>, hit: Option<T>, value: T)
        -> (tracked receipt: Self)
        requires
            checkout.matches(checkout.queue, checkout.capacity, checkout.gate, hit),
            hit.is_some() ==> hit == Some(value),
        ensures
            receipt.checkout == checkout, receipt.hit == hit,
            receipt.matches(checkout.queue, checkout.capacity, checkout.gate, value),
    {
        let ghost original = checkout;
        let tracked selected = if hit.is_some() {
            checkout.item.tracked_unwrap()
        } else {
            OwnsOccurrence::new(value)
        };
        Self { checkout: original, hit, selected }
    }
}

impl<T> CheckoutReceipt<T> {
    pub open spec fn single(self, queue: Loc, capacity: usize, limit: usize, before: Seq<Occurrence<T>>) -> bool {
        match self.source {
            Checkout::Buffered => before.len() > 0
                && self.item.is_some() && self.item.unwrap().occurrence() == before.last(),
            Checkout::Refilled(batch) => before.len() == 0 && batch.observes(queue, capacity, limit as nat)
                && self.item.is_some() == (batch.items().len() > 0)
                && (self.item.is_some() ==> self.item.unwrap().occurrence() == batch.items().last()),
            Checkout::Polled(_) => false,
        }
    }

    pub open spec fn on_ledger(self, ledger: InstanceId) -> bool {
        match self.source {
            Checkout::Refilled(batch) => batch.ledger == ledger,
            Checkout::Polled(Some(batch)) => batch.ledger == ledger,
            _ => true,
        }
    }

    pub open spec fn remaining(self, before: Seq<Occurrence<T>>, after: Seq<Occurrence<T>>) -> bool {
        match self.source {
            Checkout::Buffered => after == before.drop_last(),
            Checkout::Refilled(batch) => {
                if self.item.is_some() { after == batch.items().drop_last() }
                else { after == batch.items() }
            }
            Checkout::Polled(_) => false,
        }
    }

    pub open spec fn shared(self, queue: Loc, capacity: usize) -> bool {
        self.source matches Checkout::Polled(batch)
            && (batch.is_none() ==> self.item.is_none())
            && (batch matches Some(read) ==> read.observes(queue, capacity, 1)
                && read.items().len() == if self.item.is_some() { 1nat } else { 0nat })
            && (self.item.is_some() ==> batch.unwrap().items()[0] == self.item.unwrap().occurrence())
    }
}

pub open spec fn popped<T>(before: Seq<T>, after: Seq<T>, result: Option<T>) -> bool {
    if before.len() == 0 {
        result == None && after == before
    } else {
        result == Some(before.last()) && after == before.drop_last()
    }
}

impl<T> SinglePool<T> {
    pub closed spec fn queue_bound(&self) -> usize {
        self.capacity
    }

    pub closed spec fn queue_id(&self) -> Loc {
        consumer_id(self.consumer)
    }

    pub closed spec fn buffer(&self) -> Seq<T> {
        self.buffer.0@
    }

    pub closed spec fn buffered_occurrences(&self) -> Seq<Occurrence<T>> {
        self.occurrences@.map_values(|item: OwnsOccurrence<T>| item.occurrence())
    }

    pub closed spec fn batch_bound(&self) -> usize {
        self.batch
    }

    pub closed spec fn queue_credential(&self) -> Loc {
        self.access.credential()
    }

    pub closed spec fn ledger_id(&self) -> InstanceId {
        self.access.ledger_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.producer.namespace()
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.producer.gate_id()
    }

    pub closed spec fn valid(&self) -> bool {
        &&& 1 <= self.capacity <= MAX_CAPACITY
        &&& !self.producer.is_closed()
        &&& self.batch == if self.capacity < MAX_BATCH { self.capacity } else { MAX_BATCH }
        &&& self.buffer().len() <= self.batch <= allocated_capacity(self.buffer.0)
        &&& self.occurrences@.map_values(|item: OwnsOccurrence<T>| item.occurrence().value) =~= self.buffer()
        &&& consumer_id(self.consumer) == producer_id(self.producer.producer())
        &&& self.access.matches_producer(&self.producer.producer())
        &&& self.access.matches_consumer(&self.consumer)
        &&& self.access.id() == self.queue_id() && self.access.capacity() == self.queue_bound()
        &&& self.access.namespace() == self.namespace() && self.access.authority() == self.producer.authority()
    }
}

impl<T> SharedPool<T> {
    pub closed spec fn queue_bound(&self) -> usize {
        self.capacity
    }

    pub closed spec fn queue_id(&self) -> Loc {
        consumer_id(self.consumer)
    }

    pub closed spec fn queue_credential(&self) -> Loc {
        self.access.credential()
    }

    pub closed spec fn ledger_id(&self) -> InstanceId {
        self.access.ledger_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.producer.namespace()
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.producer.gate_id()
    }

    #[verifier::type_invariant]
    spec fn bounded_storage(&self) -> bool {
        &&& 1 <= self.capacity <= MAX_CAPACITY
        &&& !self.producer.is_closed()
        &&& consumer_id(self.consumer) == producer_id(self.producer.producer())
        &&& self.access.matches_producer(&self.producer.producer())
        &&& self.access.matches_consumer(&self.consumer)
        &&& self.access.id() == self.queue_id() && self.access.capacity() == self.queue_bound()
        &&& self.access.namespace() == self.namespace() && self.access.authority() == self.producer.authority()
    }
}

} // verus!

#[verus_verify]
impl<T> SinglePool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    #[verus_spec(pool =>
        with Ghost(namespace): Ghost<int> -> fresh: Tracked<QueueFresh>
        ensures
            fresh@.id() == pool.queue_credential(),
            pool.valid(), pool.queue_bound() == DEFAULT_CAPACITY,
            pool.buffer().len() == 0,
            pool.namespace() == namespace,
    )]
    pub fn new() -> Self {
        proof_decl! { default_capacity_is_valid(); }
        proof_decl! { let tracked created; }
        let pool = {
            proof_with! { Ghost(namespace) => Tracked(created) }
            Self::with_capacity(DEFAULT_CAPACITY)
        };
        proof_decl! { let tracked fresh = created.tracked_unwrap(); }
        proof_with! { |= Tracked(fresh) }
        pool.expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool whose return queue holds `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if the rounded capacity falls outside the supported range.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int> -> created: Tracked<Option<QueueFresh>>
        ensures
            created@.is_some() == result.is_ok(),
            result matches Ok(pool) ==> created@.unwrap().id() == pool.queue_credential(),
            result.is_ok() == (1 <= requested <= MAX_CAPACITY),
            match result {
                Ok(pool) => pool.valid() && pool.queue_bound() == rounded_slots(requested as u64)
                    && pool.buffer().len() == 0 && pool.namespace() == namespace,
                Err(error) => error.requested == requested,
            },
    )]
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        match validate_capacity(requested) {
            Err(error) => {
                proof_with! { |= Tracked(None) }
                Err(error)
            }
            Ok(capacity) => {
                let (consumer, producer, access, _fresh) =
                    verus_exec_expr!(bounded_pair::<T, Single>(capacity, Ghost(namespace)));
                let batch = capacity.min(MAX_BATCH);
                let producer = {
                    proof_with! { Ghost(namespace) }
                    super::recycler::create_owner(producer, access.duplicate())
                };
                proof_decl! {
                    let tracked occurrences = Seq::tracked_empty();
                    let tracked fresh = _fresh.get();
                }
                proof_with! { |= Tracked(Some(fresh)) }
                verus_exec_expr!(Ok(Self {
                    consumer,
                    producer,
                    access,
                    buffer: CheckoutBuffer(vec_with_capacity(batch)),
                    occurrences: Tracked(occurrences),
                    batch,
                    capacity,
                }))
            }
        }
    }

    /// Maximum items the return queue holds before excess returns are dropped.
    #[verus_spec(capacity => ensures capacity == self.queue_bound(), opens_invariants none no_unwind)]
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[verus_spec(recycler =>
        requires self.valid(),
        ensures
            recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
            recycler.return_queue() == self.queue_id(), recycler.return_capacity() == self.queue_bound(),
            recycler.queue_credential() == self.queue_credential(), recycler.ledger_id() == self.ledger_id(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        self.producer.recycler()
    }

    /// Consumes this pool and closes admission to its recyclers. A return already admitted may finish.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Tracked<GhostVar<bool>>
        requires self.valid(),
        ensures witness@.id() == self.gate_id(), witness@@,
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the close witness alongside unit"
    )]
    pub fn close(self) {
        let Self {
            mut producer,
            consumer: _consumer,
            buffer: _buffer,
            ..
        } = self;
        proof_decl! { let tracked closed; }
        proof_with! { Tracked(view) => Tracked(closed) }
        producer.close();
        proof_decl! { let tracked witness = closed.tracked_unwrap(); }
        proof_with! { |= Tracked(witness) }
        ()
    }

    /// Attempts to return an item, or hands the original item back when the return queue is full.
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&QueueShared>, Tracked(owned): Tracked<OwnsOccurrence<T>> -> sent: Tracked<OfferReceipt<T>>
        requires self.valid(), shared.id() == self.queue_credential(), owned.occurrence().value == item,
        ensures
            producer_id(sent@.observed.producer) == self.queue_id(),
            sent@.accounts_for(self.queue_id(), self.queue_bound(), owned, result),
            sent@.observed.ledger == self.ledger_id(),
        opens_invariants [self.namespace()]
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        proof_decl! { let tracked observed; }
        let result = {
            proof_with! { Tracked(shared), Tracked(owned) => Tracked(observed) }
            self.producer.offer(item)
        };
        proof_with! { |= Tracked(observed) }
        result
    }

    /// Checks out one recycled item, refilling the local buffer from the return queue when needed.
    #[verus_spec(result =>
        with Tracked(read): Tracked<QueueRead<'_>> -> receipt: Tracked<CheckoutReceipt<T>>
        requires read.id() == old(self).queue_credential(), old(self).valid(),
        ensures
            read is Fresh && old(self).buffer().len() == 0 ==> final(self).buffer().len() == 0,
            receipt@.on_ledger(old(self).ledger_id()),
            read is Fresh && old(self).buffer().len() == 0 ==> result.is_none(),
            receipt@.remaining(old(self).buffered_occurrences(), final(self).buffered_occurrences()),
            final(self).valid(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            final(self).batch_bound() == old(self).batch_bound(),
            receipt@.matches(old(self).queue_id(), old(self).queue_bound(), old(self).gate_id(), result),
            receipt@.single(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound(), old(self).buffered_occurrences()),
            match receipt@.source {
                Checkout::Buffered => old(self).buffer().len() > 0
                    && popped(old(self).buffer(), final(self).buffer(), result)
                    && receipt@.item.unwrap().occurrence() == old(self).buffered_occurrences().last(),
                Checkout::Refilled(batch) => old(self).buffer().len() == 0
                    && batch.observes(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound() as nat)
                    && popped(batch.items().map_values(|entry: Occurrence<T>| entry.value), final(self).buffer(), result)
                    && (result.is_some() ==> receipt@.item.unwrap().occurrence() == batch.items().last()),
                Checkout::Polled(_) => false,
            },
        opens_invariants [old(self).namespace()]
    )]
    #[inline]
    pub fn take(&mut self) -> Option<T> {
        match vec_pop_reserved(&mut self.buffer.0) {
            Some(item) => {
                proof_decl! {
                    let ghost before = self.buffered_occurrences();
                    let tracked owned = self.occurrences.borrow_mut().tracked_pop();
                    assert(self.buffered_occurrences() =~= before.drop_last());
                    let tracked receipt = CheckoutReceipt {
                        queue: self.queue_id(), capacity: self.queue_bound(), gate: self.gate_id(),
                        source: Checkout::Buffered, item: Some(owned),
                    };
                }
                proof_with! { |= Tracked(receipt) }
                Some(item)
            }
            None => {
                proof_decl! { let tracked receipt; }
                let item = {
                    proof_with! { Tracked(read) => Tracked(receipt) }
                    self.refill_and_pop()
                };
                proof_with! { |= Tracked(receipt) }
                item
            }
        }
    }

    #[verus_spec(result =>
        with Tracked(read): Tracked<QueueRead<'_>> -> receipt: Tracked<CheckoutReceipt<T>>
        requires read.id() == old(self).queue_credential(), old(self).valid(), old(self).buffer().len() == 0,
        ensures
            read is Fresh && old(self).buffer().len() == 0 ==> final(self).buffer().len() == 0,
            receipt@.on_ledger(old(self).ledger_id()),
            read is Fresh && old(self).buffer().len() == 0 ==> result.is_none(),
            receipt@.remaining(old(self).buffered_occurrences(), final(self).buffered_occurrences()),
            final(self).valid(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            final(self).batch_bound() == old(self).batch_bound(),
            receipt@.matches(old(self).queue_id(), old(self).queue_bound(), old(self).gate_id(), result),
            receipt@.source matches Checkout::Refilled(batch)
                && batch.observes(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound() as nat)
                && popped(batch.items().map_values(|entry: Occurrence<T>| entry.value), final(self).buffer(), result)
                && (result.is_some() ==> receipt@.item.unwrap().occurrence() == batch.items().last()),
        opens_invariants [old(self).namespace()]
    )]
    #[cold]
    fn refill_and_pop(&mut self) -> Option<T> {
        let (_batch, _owned) = verus_exec_expr!(refill(
            &mut self.consumer,
            &mut self.buffer.0,
            self.batch,
            &self.access,
            Tracked(read),
        ));
        proof_decl! { *self.occurrences.borrow_mut() = _owned.get(); }
        let result = vec_pop_reserved(&mut self.buffer.0);
        proof_decl! {
            let tracked mut item = None;
            if result.is_some() {
                item = Some(self.occurrences.borrow_mut().tracked_pop());
                assert(self.buffered_occurrences() =~= _batch@.items().drop_last());
            }
            let tracked receipt = CheckoutReceipt {
                queue: self.queue_id(), capacity: self.queue_bound(), gate: self.gate_id(),
                source: Checkout::Refilled(_batch@), item,
            };
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    /// Checks out a recycled item or constructs a fresh item with the supplied factory.
    #[verus_spec(result =>
        with Tracked(read): Tracked<QueueRead<'_>> -> observed: Tracked<FactoryReceipt<T>>
        requires read.id() == old(self).queue_credential(), old(self).valid(), call_requires(init, ()),
        ensures
            read is Fresh && old(self).buffer().len() == 0 ==> final(self).buffer().len() == 0,
            observed@.checkout.on_ledger(old(self).ledger_id()),
            read is Fresh && old(self).buffer().len() == 0 ==> observed@.hit.is_none(),
            observed@.checkout.remaining(old(self).buffered_occurrences(), final(self).buffered_occurrences()),
            final(self).valid(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).batch_bound() == old(self).batch_bound(),
            observed@.matches(old(self).queue_id(), old(self).queue_bound(), old(self).gate_id(), result),
            observed@.checkout.single(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound(), old(self).buffered_occurrences()),
            observed@.hit.is_none() ==> call_ensures(init, (), result),
    )]
    #[inline]
    pub fn get_or_create(&mut self, init: impl FnOnce() -> T) -> T {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(read) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost hit = item; }
        let value = match item {
            Some(item) => item,
            None => init(),
        };
        proof_decl! { let tracked receipt = FactoryReceipt::from_selection(checkout, hit, value); }
        proof_with! { |= Tracked(receipt) }
        value
    }

    /// Drops all buffered and published queued items. The pool remains usable at the same capacity.
    #[verus_spec(_ =>
        with Tracked(read): Tracked<QueueRead<'_>> -> observed: Ghost<(Seq<Occurrence<T>>, ReadBatch<T>)>
        requires read.id() == old(self).queue_credential(), old(self).valid(),
        ensures final(self).valid(),
            observed@.0 == old(self).buffered_occurrences(),
            observed@.1.ledger == old(self).ledger_id(),
            observed@.1.observes(old(self).queue_id(), old(self).queue_bound(), observed@.1.steps.len() + 1),
            final(self).buffer().len() == 0,
            final(self).buffered_occurrences().len() == 0,
            final(self).gate_id() == old(self).gate_id(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).namespace() == old(self).namespace(),
            final(self).batch_bound() == old(self).batch_bound(),
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside unit"
    )]
    pub fn clear(&mut self) {
        proof_decl! { let ghost buffered = self.buffered_occurrences(); }
        clear_vec(&mut self.buffer.0);
        proof_decl! { *self.occurrences.borrow_mut() = Seq::tracked_empty(); }
        let _observed = verus_exec_expr!(clear_single(
            &mut self.consumer,
            &self.access,
            Tracked(read)
        ));
        proof_decl! { let ghost receipt = (buffered, _observed@); }
        proof_with! { |= Ghost(receipt) }
        ()
    }
}

#[verus_verify]
impl<T> SharedPool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    #[verus_spec(pool =>
        with Ghost(namespace): Ghost<int> -> fresh: Tracked<QueueFresh>
        ensures fresh@.id() == pool.queue_credential(), pool.queue_bound() == DEFAULT_CAPACITY, pool.namespace() == namespace,
    )]
    pub fn new() -> Self {
        proof_decl! { default_capacity_is_valid(); }
        proof_decl! { let tracked created; }
        let pool = {
            proof_with! { Ghost(namespace) => Tracked(created) }
            Self::with_capacity(DEFAULT_CAPACITY)
        };
        proof_decl! { let tracked fresh = created.tracked_unwrap(); }
        proof_with! { |= Tracked(fresh) }
        pool.expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool holding `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if the rounded capacity falls outside the supported range.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int> -> created: Tracked<Option<QueueFresh>>
        ensures
            created@.is_some() == result.is_ok(),
            result matches Ok(pool) ==> created@.unwrap().id() == pool.queue_credential(),
            result.is_ok() == (1 <= requested <= MAX_CAPACITY),
            match result {
                Ok(pool) => pool.queue_bound() == rounded_slots(requested as u64)
                    && pool.namespace() == namespace,
                Err(error) => error.requested == requested,
            },
    )]
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        match validate_capacity(requested) {
            Err(error) => {
                proof_with! { |= Tracked(None) }
                Err(error)
            }
            Ok(capacity) => {
                let (consumer, producer, access, _fresh) =
                    verus_exec_expr!(bounded_pair::<T, Multi>(capacity, Ghost(namespace)));
                let producer = {
                    proof_with! { Ghost(namespace) }
                    super::recycler::create_owner(producer, access.duplicate())
                };
                proof_decl! { let tracked fresh = _fresh.get(); }
                proof_with! { |= Tracked(Some(fresh)) }
                Ok(Self {
                    consumer,
                    producer,
                    access,
                    capacity,
                })
            }
        }
    }

    /// Maximum items the pool holds before excess returns are dropped.
    #[verus_spec(capacity => ensures capacity == self.queue_bound(), opens_invariants none no_unwind)]
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[verus_spec(recycler =>
        ensures
            recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
            recycler.return_queue() == self.queue_id(), recycler.return_capacity() == self.queue_bound(),
            recycler.queue_credential() == self.queue_credential(), recycler.ledger_id() == self.ledger_id(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        proof_decl! { use_type_invariant(self); }
        self.producer.recycler()
    }

    /// Consumes this pool and closes admission to its recyclers. A return already admitted may finish.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Tracked<GhostVar<bool>>
        ensures witness@.id() == self.gate_id(), witness@@,
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the close witness alongside unit"
    )]
    pub fn close(self) {
        proof_decl! {
            use_type_invariant(&self);
            let tracked closed;
        }
        let Self {
            mut producer,
            consumer: _consumer,
            ..
        } = self;
        proof_with! { Tracked(view) => Tracked(closed) }
        producer.close();
        proof_decl! { let tracked witness = closed.tracked_unwrap(); }
        proof_with! { |= Tracked(witness) }
        ()
    }

    /// Attempts to return an item, or hands the original item back when the pool is full.
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&QueueShared>, Tracked(owned): Tracked<OwnsOccurrence<T>> -> sent: Tracked<OfferReceipt<T>>
        requires shared.id() == self.queue_credential(), owned.occurrence().value == item,
        ensures
            producer_id(sent@.observed.producer) == self.queue_id(),
            sent@.accounts_for(self.queue_id(), self.queue_bound(), owned, result),
            sent@.observed.ledger == self.ledger_id(),
        opens_invariants [self.namespace()]
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        proof_decl! {
            use_type_invariant(self);
            let tracked observed;
        }
        let result = {
            proof_with! { Tracked(shared), Tracked(owned) => Tracked(observed) }
            self.producer.offer(item)
        };
        proof_with! { |= Tracked(observed) }
        result
    }

    /// Checks out one recycled item with a single poll. Returns `None` at once when the pool is empty,
    /// another consumer holds the consumer lock, or the head slot is not yet published.
    #[verus_spec(result =>
        with Tracked(read): Tracked<QueueRead<'_>> -> receipt: Tracked<CheckoutReceipt<T>>
        requires read.id() == self.queue_credential(),
        ensures
            receipt@.on_ledger(self.ledger_id()),
            read is Fresh ==> result.is_none(),
            receipt@.matches(self.queue_id(), self.queue_bound(), self.gate_id(), result),
            receipt@.shared(self.queue_id(), self.queue_bound()),
        opens_invariants [self.namespace(), consumer_claim_namespace()]
        no_unwind
    )]
    #[inline]
    pub fn take(&self) -> Option<T> {
        proof_decl! { use_type_invariant(self); }
        let (item, _observed, _owned) =
            verus_exec_expr!(poll(&self.consumer, &self.access, Tracked(read)));
        proof_decl! {
            let tracked receipt = CheckoutReceipt {
                queue: self.queue_id(), capacity: self.queue_bound(), gate: self.gate_id(),
                source: Checkout::Polled(_observed@), item: _owned.get(),
            };
        }
        proof_with! { |= Tracked(receipt) }
        item
    }

    /// Checks out a recycled item or constructs a fresh item with the supplied factory.
    #[verus_spec(result =>
        with Tracked(read): Tracked<QueueRead<'_>> -> observed: Tracked<FactoryReceipt<T>>
        requires read.id() == self.queue_credential(), call_requires(init, ()),
        ensures
            observed@.checkout.on_ledger(self.ledger_id()),
            read is Fresh ==> observed@.hit.is_none(),
            observed@.matches(self.queue_id(), self.queue_bound(), self.gate_id(), result),
            observed@.checkout.shared(self.queue_id(), self.queue_bound()),
            observed@.hit.is_none() ==> call_ensures(init, (), result),
    )]
    #[inline]
    pub fn get_or_create(&self, init: impl FnOnce() -> T) -> T {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(read) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost hit = item; }
        let value = match item {
            Some(item) => item,
            None => init(),
        };
        proof_decl! { let tracked receipt = FactoryReceipt::from_selection(checkout, hit, value); }
        proof_with! { |= Tracked(receipt) }
        value
    }

    /// Drops published items, or returns false without waiting if a consumer is active.
    #[verus_spec(cleared =>
        with Tracked(read): Tracked<QueueRead<'_>> -> observed: Ghost<(SharedClear<T>, Option<ReadBatch<T>>)>
        requires read.id() == self.queue_credential(),
        ensures
            observed@.0.queue == self.queue_id(),
            observed@.0.attempts.len() == 1,
            consumer_id(observed@.0.attempts[0].0) == self.queue_id(),
            observed@.0.attempts[0].1 == cleared,
            cleared ==> observed@.0.discarded == seq![observed@.0.attempts[0].0]
                && observed@.0.released == seq![observed@.0.attempts[0].0],
            !cleared ==> observed@.0.discarded.len() == 0 && observed@.0.released.len() == 0,
            observed@.1.is_some() == cleared,
            observed@.1 matches Some(batch) ==> batch.ledger == self.ledger_id()
                && batch.observes(self.queue_id(), self.queue_bound(), batch.steps.len() + 1),
        opens_invariants any
    )]
    pub fn clear(&self) -> bool {
        proof_decl! { use_type_invariant(self); }
        let (cleared, _claims, _batch) = verus_exec_expr!(clear_shared_batch(
            &self.consumer,
            &self.access,
            Tracked(read)
        ));
        proof_decl! { let ghost receipt = (_claims@, _batch@); }
        proof_with! { |= Ghost(receipt) }
        cleared
    }
}

#[verus_verify]
impl<T> SinglePool<Box<T>> {
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&QueueShared> -> checked_out: Ghost<CheckoutReceipt<Box<T>>>
        requires shared.id() == self.queue_credential(), old(self).valid(),
        ensures
            checked_out@.on_ledger(old(self).ledger_id()),
            checked_out@.remaining(old(self).buffered_occurrences(), final(self).buffered_occurrences()),
            final(self).valid(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).batch_bound() == old(self).batch_bound(),
            checked_out@.single(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound(), old(self).buffered_occurrences()),
            checked_out@.queue == old(self).queue_id(),
            checked_out@.capacity == old(self).queue_bound(),
            checked_out@.gate == old(self).gate_id(),
            result.is_some() == checked_out@.item.is_some(),
            result matches Some(guard) ==> guard.from_checkout(checked_out@, reset)
                && guard.return_namespace() == old(self).namespace()
                && guard.return_recycler().ledger_id() == old(self).ledger_id()
                && guard.return_recycler().queue_credential() == old(self).queue_credential(),
    )]
    #[inline]
    pub(super) fn take_with_reset(&mut self, reset: Reset<T>) -> Option<Pooled<T>> {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(QueueRead::Shared(shared)) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost checked_out = checkout; }
        let result = match item {
            Some(boxed) => {
                let recycler = self.recycler();
                proof_decl! { let tracked owned = checkout.item.tracked_unwrap(); }
                let guard = {
                    proof_with! { Tracked(shared), Tracked(owned) }
                    Pooled::with_occurrence(boxed, recycler, reset)
                };
                Some(guard)
            }
            None => None,
        };
        proof_with! { |= Ghost(checked_out) }
        result
    }

    #[verus_spec(guard =>
        with Tracked(shared): Tracked<&QueueShared> -> observed: Ghost<FactoryReceipt<Box<T>>>
        requires shared.id() == self.queue_credential(), old(self).valid(), call_requires(init, ()),
        ensures
            observed@.checkout.on_ledger(old(self).ledger_id()),
            observed@.checkout.remaining(old(self).buffered_occurrences(), final(self).buffered_occurrences()),
            final(self).valid(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            final(self).ledger_id() == old(self).ledger_id(),
            final(self).queue_credential() == old(self).queue_credential(),
            final(self).batch_bound() == old(self).batch_bound(),
            guard.boxed().is_some(),
            observed@.matches(old(self).queue_id(), old(self).queue_bound(), old(self).gate_id(), guard.boxed().unwrap()),
            observed@.checkout.single(old(self).queue_id(), old(self).queue_bound(), old(self).batch_bound(), old(self).buffered_occurrences()),
            guard.originates_at(old(self).queue_id(), old(self).queue_bound(), old(self).gate_id(), reset),
            guard.return_namespace() == old(self).namespace(),
            guard.return_recycler().ledger_id() == old(self).ledger_id(),
            guard.return_recycler().queue_credential() == old(self).queue_credential(),
            guard.occurrence_id() == Some(observed@.selected.occurrence().id),
            observed@.hit.is_none() ==> call_ensures(init, (), *guard.boxed().unwrap()),
    )]
    #[inline]
    pub(super) fn get_or_create_with_reset(
        &mut self,
        init: impl FnOnce() -> T,
        reset: Reset<T>,
    ) -> Pooled<T> {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(QueueRead::Shared(shared)) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost hit = item; }
        let boxed = match item {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        let recycler = self.recycler();
        proof_decl! {
            let tracked selected = FactoryReceipt::from_selection(checkout, hit, boxed);
            let ghost receipt = selected;
            let tracked owned = selected.selected;
        }
        let guard = {
            proof_with! { Tracked(shared), Tracked(owned) }
            Pooled::with_occurrence(boxed, recycler, reset)
        };
        proof_with! { |= Ghost(receipt) }
        guard
    }
}

#[verus_verify]
impl<T> SharedPool<Box<T>> {
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&QueueShared> -> checked_out: Ghost<CheckoutReceipt<Box<T>>>

        requires shared.id() == self.queue_credential(),
        ensures
            checked_out@.on_ledger(self.ledger_id()),

            checked_out@.shared(self.queue_id(), self.queue_bound()),
            checked_out@.queue == self.queue_id(),
            checked_out@.capacity == self.queue_bound(),
            checked_out@.gate == self.gate_id(),
            result.is_some() == checked_out@.item.is_some(),
            result matches Some(guard) ==> guard.from_checkout(checked_out@, reset)
                && guard.return_namespace() == self.namespace()
                && guard.return_recycler().ledger_id() == self.ledger_id()
                && guard.return_recycler().queue_credential() == self.queue_credential(),
    )]
    #[inline]
    pub(super) fn take_with_reset(&self, reset: Reset<T>) -> Option<Pooled<T>> {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(QueueRead::Shared(shared)) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost checked_out = checkout; }
        let result = match item {
            Some(boxed) => {
                let recycler = self.recycler();
                proof_decl! { let tracked owned = checkout.item.tracked_unwrap(); }
                let guard = {
                    proof_with! { Tracked(shared), Tracked(owned) }
                    Pooled::with_occurrence(boxed, recycler, reset)
                };
                Some(guard)
            }
            None => None,
        };
        proof_with! { |= Ghost(checked_out) }
        result
    }

    #[verus_spec(guard =>
        with Tracked(shared): Tracked<&QueueShared> -> observed: Ghost<FactoryReceipt<Box<T>>>
        requires shared.id() == self.queue_credential(), call_requires(init, ()),
        ensures
            observed@.checkout.on_ledger(self.ledger_id()),

            guard.boxed().is_some(),
            observed@.matches(self.queue_id(), self.queue_bound(), self.gate_id(), guard.boxed().unwrap()),
            observed@.checkout.shared(self.queue_id(), self.queue_bound()),
            guard.originates_at(self.queue_id(), self.queue_bound(), self.gate_id(), reset),
            guard.return_namespace() == self.namespace(),
            guard.return_recycler().ledger_id() == self.ledger_id(),
            guard.return_recycler().queue_credential() == self.queue_credential(),
            guard.occurrence_id() == Some(observed@.selected.occurrence().id),
            observed@.hit.is_none() ==> call_ensures(init, (), *guard.boxed().unwrap()),
    )]
    #[inline]
    pub(super) fn get_or_create_with_reset(
        &self,
        init: impl FnOnce() -> T,
        reset: Reset<T>,
    ) -> Pooled<T> {
        proof_decl! { let tracked checkout; }
        let item = {
            proof_with! { Tracked(QueueRead::Shared(shared)) => Tracked(checkout) }
            self.take()
        };
        proof_decl! { let ghost hit = item; }
        let boxed = match item {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        let recycler = self.recycler();
        proof_decl! {
            let tracked selected = FactoryReceipt::from_selection(checkout, hit, boxed);
            let ghost receipt = selected;
            let tracked owned = selected.selected;
        }
        let guard = {
            proof_with! { Tracked(shared), Tracked(owned) }
            Pooled::with_occurrence(boxed, recycler, reset)
        };
        proof_with! { |= Ghost(receipt) }
        guard
    }
}
