// verus: proven
//! Verified bounded multi-producer queue boundary for the object pools.

use crate::queues::{BoundedMpQueueAccess, Consumer, Multi, Producer, Queue, Role, Single};
use crate::queues::{Checkout, McIdle, QueueWrite, Retired};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::MAX_CAPACITY;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim_namespace;
#[cfg(verus_keep_ghost)]
use crate::queues::ownership::{QueueAuthority, QueueEvent, QueueHistory, Window};
#[cfg(verus_keep_ghost)]
use crate::queues::pool_types::EmptyFrontRead;
pub(super) use crate::queues::pool_types::{
    Occurrence, OwnsOccurrence, QueueFresh, QueueRead, QueueShared, ReadBatch, Refusal, Reservation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{MAX_SIZE, rounded_slots};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

pub open spec fn producer_id<T>(producer: Producer<T, Multi>) -> Loc {
    producer.queue_id()
}

pub open spec fn consumer_id<T, C: Role>(consumer: Consumer<T, C>) -> Loc {
    consumer.queue_id()
}

#[verifier::reject_recursive_types(T)]
pub(super) struct QueueAccess<T> {
    #[allow(dead_code, reason = "bounded queue invariant erases from native Rust")]
    shared: Tracked<BoundedMpQueueAccess<T>>,
}

impl<T> QueueAccess<T> {
    pub(super) open spec fn id(&self) -> Loc {
        self.authority().id()
    }

    pub(super) open spec fn capacity(&self) -> usize {
        self.authority().capacity()
    }

    pub(super) open spec fn namespace(&self) -> int {
        self.authority().namespace()
    }

    pub(super) closed spec fn authority(&self) -> QueueAuthority {
        QueueAuthority::from_parts(
            self.shared@@.queue_id(),
            self.shared@@.capacity(),
            self.shared@@.namespace(),
            self.shared@@.ledger_id(),
            self.shared@@.credential_id(),
        )
    }

    pub(super) open spec fn credential(&self) -> Loc {
        self.authority().credential()
    }

    pub(super) open spec fn ledger_id(&self) -> InstanceId {
        self.authority().ledger_id()
    }

    pub(super) closed spec fn matches_producer(&self, producer: &Producer<T, Multi>) -> bool {
        self.shared@@.matches_producer(producer)
    }

    pub(super) closed spec fn matches_consumer<C: Role>(&self, consumer: &Consumer<T, C>) -> bool {
        self.shared@@.matches_consumer(consumer) && (C::MULTI || consumer.permits_shared(None))
    }

    pub(super) proof fn locate(
        tracked &self, tracked credit: OpenInvariantCredit, tracked sent: &Reservation<T>, item: Occurrence<T>,
    ) -> (snapshot: (Window<T>, QueueEvent, QueueHistory<T>))
        requires sent.transfers(self.ledger_id(), self.id(), self.capacity(), item),
        ensures sent.located(snapshot, item),
        opens_invariants [self.namespace()]
    {
        self.shared.borrow().borrow().locate(credit, sent, item)
    }

    pub(super) closed spec fn witnesses_empty_front(
        &self,
        empty_read: EmptyFrontRead<u8>,
        stopped: Window<T>,
    ) -> bool {
        self.shared@@.witnesses_empty_front(empty_read, stopped)
    }

    #[inline]
    pub(super) fn duplicate(&self) -> (copy: Self)
        ensures
            copy.id() == self.id(),
            copy.capacity() == self.capacity(),
            copy.namespace() == self.namespace(),
            copy.authority() == self.authority(),
            forall|p: Producer<T, Multi>| #[trigger] copy.matches_producer(&p) == self.matches_producer(&p),
            forall|c: Consumer<T, Single>| #[trigger] copy.matches_consumer(&c) == self.matches_consumer(&c),
            forall|c: Consumer<T, Multi>| #[trigger] copy.matches_consumer(&c) == self.matches_consumer(&c),
        opens_invariants none
        no_unwind
    {
        let tracked shared = self.shared.borrow().clone();
        Self {
            shared: Tracked(shared),
        }
    }
}

#[allow(dead_code, reason = "offer receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub ghost struct OfferObservation<T> {
    pub producer: Producer<T, Multi>,
    pub ledger: InstanceId,
    pub original: Occurrence<T>,
    pub result: Result<(), T>,
    pub transfer: Option<Reservation<T>>,
    pub refused: Option<Refusal<T>>,
}

impl<T> OfferObservation<T> {
    pub open spec fn accounts_for(
        self,
        queue: Loc,
        capacity: usize,
        original: Occurrence<T>,
        result: Result<(), T>,
    ) -> bool {
        &&& self.original == original && self.result == result
        &&& result.is_ok() == self.transfer.is_some()
        &&& result.is_err() == self.refused.is_some()
        &&& self.transfer matches Some(transfer) ==> transfer.transfers(self.ledger, queue, capacity, original)
        &&& self.refused matches Some(read) ==> read.observes(self.ledger, queue, capacity)
    }
}

#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "shared clear receipts are used only by proofs")]
pub ghost struct SharedClear<T> {
    pub queue: Loc,
    pub attempts: Seq<(Consumer<T, Multi>, bool)>,
    pub discarded: Seq<Consumer<T, Multi>>,
    pub released: Seq<Consumer<T, Multi>>,
}

#[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
type ObservedOffer<T> = (Result<(), T>, Ghost<OfferObservation<T>>, Tracked<Option<OwnsOccurrence<T>>>, Tracked<Option<Reservation<T>>>);
#[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
type ObservedPoll<T> = (Option<T>, Ghost<Option<ReadBatch<T>>>, Tracked<Option<OwnsOccurrence<T>>>, Tracked<Option<McIdle>>);
#[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
type ObservedClear<T> = (bool, Ghost<SharedClear<T>>, Ghost<Option<ReadBatch<T>>>, Tracked<Seq<Retired<T>>>);
#[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
type BoundedRoles<T, C> = (Consumer<T, C>, Producer<T, Multi>, QueueAccess<T>, Tracked<QueueFresh>);

} // verus!

#[inline]
#[verus_verify]
#[verus_spec(out =>
    with Ghost(reserve): Ghost<bool> -> issued: Tracked<Option<McIdle>>
    requires 1 <= capacity <= MAX_CAPACITY, capacity == rounded_slots(capacity as u64), reserve ==> C::MULTI,
    ensures
        consumer_id(out.0) == producer_id(out.1),
        out.2.id() == producer_id(out.1),
        out.2.capacity() == capacity,
        out.2.namespace() == namespace@,
        out.2.matches_producer(&out.1),
        out.2.matches_consumer(&out.0),
        out.3@.id() == out.2.credential(),
        !C::MULTI ==> out.0.bounded_ticket() == 0,
        out.0.permits_shared(None) == !reserve,
        issued@.is_some() == reserve,
        issued@ matches Some(idle) ==> out.0.reserved_consumption(idle) && idle.published() == 0,
)]
pub(super) fn bounded_pair<T, C: Role>(
    capacity: usize,
    namespace: Ghost<int>,
) -> BoundedRoles<T, C> {
    proof! {
        assert(MAX_CAPACITY < MAX_SIZE) by (compute);
    }
    proof_decl! { let tracked idle; }
    let (consumer, producer, shared, fresh) = {
        proof_with! { Ghost(reserve) => Tracked(idle) }
        Queue::<T, Multi, C>::bounded_mp_pair(capacity, namespace)
    };
    proof_with! { |= Tracked(idle) }
    (consumer, producer, QueueAccess { shared }, fresh)
}

verus! {

#[inline]
pub(super) fn offer<T>(
    producer: &Producer<T, Multi>,
    item: T,
    _access: &QueueAccess<T>,
    Tracked(shared): Tracked<&mut QueueWrite>,
    Tracked(owned): Tracked<OwnsOccurrence<T>>,
) -> ((result, observed, remaining, accepted): ObservedOffer<T>)
    requires
        _access.matches_producer(producer),
        _access.id() == producer_id(*producer),
        old(shared).id() == _access.credential(), old(shared).ready(),
        owned.occurrence().value == item,
    ensures
        observed@.producer == *producer,
        accepted@ == observed@.transfer,
        accepted@ matches Some(sent) ==> owned.precedes(_access.ledger_id(), sent.before.tail() as int),
        old(shared).offered(final(shared), _access.capacity(), accepted@),
        observed@.ledger == _access.ledger_id(),
        observed@.accounts_for(_access.id(), _access.capacity(), owned.occurrence(), result),
        result.is_err() == remaining@.is_some(),
        result matches Err(refused) ==> refused == item && remaining@.unwrap() == owned,
    opens_invariants [_access.namespace()]
    no_unwind
{
    let (result, Tracked(transfer), Ghost(refused), remaining) = producer.offer_bounded_tagged(
        item, Tracked(_access.shared.borrow().borrow()), Tracked(shared), Tracked(owned),
    );
    let ghost observed = OfferObservation {
        producer: *producer,
        ledger: _access.ledger_id(),
        original: owned.occurrence(),
        result,
        transfer,
        refused,
    };
    (result, Ghost(observed), remaining, Tracked(transfer))
}

#[inline]
pub(super) fn refill<T>(
    consumer: &mut Consumer<T, Single>,
    buffer: &mut Vec<T>,
    limit: usize,
    _access: &QueueAccess<T>,
    Tracked(read): Tracked<QueueRead<'_>>,
) -> ((removed, owned): (Ghost<ReadBatch<T>>, Tracked<Seq<OwnsOccurrence<T>>>))
    requires
        read.id() == _access.credential(),
        old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
        _access.matches_consumer(old(consumer)),
        _access.id() == consumer_id(*old(consumer)),
    ensures
        removed@.ledger == _access.ledger_id(),
        read is Fresh ==> removed@.items().len() == 0,
        consumer_id(*final(consumer)) == consumer_id(*old(consumer)),
        _access.matches_consumer(final(consumer)),
        allocated_capacity(*final(buffer)) == allocated_capacity(*old(buffer)),
        removed@.observes(_access.id(), _access.capacity(), limit as nat),
        final(buffer)@ == old(buffer)@ + removed@.items().map_values(|item: Occurrence<T>| item.value),
        owned@.map_values(|item: OwnsOccurrence<T>| item.occurrence()) == removed@.items(),
        removed@.released(owned@),
        removed@.entered.head == old(consumer).bounded_ticket(),
        final(consumer).bounded_ticket() == old(consumer).bounded_ticket() + removed@.steps.len(),
        removed@.steps.len() > 0 ==> read.within_tail(final(consumer).bounded_ticket()),
        removed@.steps.len() < limit as nat ==> read.exhausted(final(consumer).bounded_ticket()),
        removed@.steps.len() < limit as nat ==> exists|empty_read: EmptyFrontRead<u8>|
            #[trigger] _access.witnesses_empty_front(empty_read, removed@.stopped),
    opens_invariants [_access.namespace()]
    no_unwind
{
    let (removed, owned, Ghost(empty_read)) = consumer.drain_bounded_into(
        buffer, limit, Tracked(_access.shared.borrow().borrow()), Tracked(read),
    );
    proof {
        if let Some(witness) = empty_read {
            assert(_access.witnesses_empty_front(witness, removed@.stopped));
        }
    }
    (removed, owned)
}

#[inline]
pub(super) fn poll<T>(
    consumer: &Consumer<T, Multi>,
    _access: &QueueAccess<T>,
    Tracked(read): Tracked<QueueRead<'_>>,
    Tracked(extra): Tracked<Option<&Checkout>>,
    Tracked(idle): Tracked<Option<McIdle>>,
) -> ((item, observed, owned, next_idle): ObservedPoll<T>)
    requires
        idle.is_none() ==> consumer.permits_shared(extra),
        idle matches Some(token) ==> consumer.reserved_consumption(token),
        read.id() == _access.credential(),
        _access.matches_consumer(consumer),
        _access.id() == consumer_id(*consumer),
    ensures
        read is Fresh ==> item.is_none(),
        next_idle@.is_some() == idle.is_some(),
        idle matches Some(token) ==> observed@.is_some()
            && consumer.reserved_consumption(next_idle@.unwrap())
            && observed@.unwrap().entered.head == token.published()
            && next_idle@.unwrap().published() == token.published() + observed@.unwrap().steps.len()
            && (item.is_none() ==> read.exhausted(token.published()))
            && (item.is_some() ==> read.within_tail(token.published() + 1)),
        observed@ matches Some(batch) ==> batch.ledger == _access.ledger_id(),
        observed@ is None ==> item is None,
        observed@ matches Some(batch) ==> batch.observes(_access.id(), _access.capacity(), 1)
            && batch.items().len() == item.is_some() as nat,
        owned@.is_some() == item.is_some(),
        item matches Some(value) ==> owned@.unwrap().occurrence().value == value
            && observed@.unwrap().items()[0] == owned@.unwrap().occurrence()
            && owned@.unwrap().removed_at(_access.ledger_id(), observed@.unwrap().steps[0].before.head),
        observed@ is Some && item is None ==> exists|empty_read: EmptyFrontRead<u8>|
            #[trigger] _access.witnesses_empty_front(empty_read, observed@.unwrap().stopped),
    opens_invariants [_access.namespace(), consumer_claim_namespace()]
    no_unwind
{
    let tracked mut current = ViewSeen::new();
    let (item, observed, owned, Ghost(empty_read), next_idle) = consumer.poll_bounded_tagged(
        Tracked(_access.shared.borrow().borrow()), Tracked(read), Tracked(extra),
        Tracked(&mut current), Tracked(idle),
    );
    proof {
        if let Some(witness) = empty_read {
            assert(_access.witnesses_empty_front(witness, observed@.unwrap().stopped));
        }
    }
    (item, observed, owned, next_idle)
}

#[inline]
pub(super) fn clear_single<T>(
    consumer: &mut Consumer<T, Single>,
    _access: &QueueAccess<T>,
    Tracked(read): Tracked<QueueRead<'_>>,
) -> ((observed, retired): (Ghost<ReadBatch<T>>, Tracked<Seq<Retired<T>>>))
    requires
        read.id() == _access.credential(),
        _access.matches_consumer(old(consumer)),
        _access.id() == consumer_id(*old(consumer)),
    ensures
        observed@.ledger == _access.ledger_id(),
        read is Fresh ==> observed@.items().len() == 0,
        consumer_id(*final(consumer)) == consumer_id(*old(consumer)),
        _access.matches_consumer(final(consumer)),
        observed@.observes(_access.id(), _access.capacity(), observed@.steps.len() + 1),
        observed@.disposed(retired@),
        observed@.entered.head == old(consumer).bounded_ticket(),
        final(consumer).bounded_ticket() == old(consumer).bounded_ticket() + observed@.steps.len(),
        read.exhausted(final(consumer).bounded_ticket()),
        exists|empty_read: EmptyFrontRead<u8>|
            #[trigger] _access.witnesses_empty_front(empty_read, observed@.stopped),
    opens_invariants any
{
    let (observed, Ghost(empty_read), retired) = consumer.clear_bounded(
        Tracked(_access.shared.borrow().borrow()), Tracked(read),
    );
    proof {
        assert(_access.witnesses_empty_front(empty_read, observed@.stopped));
    }
    (observed, retired)
}

#[inline]
pub(super) fn clear_shared_batch<T>(
    consumer: &Consumer<T, Multi>,
    _access: &QueueAccess<T>,
    Tracked(read): Tracked<QueueRead<'_>>,
    Tracked(extra): Tracked<Option<&Checkout>>,
) -> ((cleared, observed, batch, retired): ObservedClear<T>)
    requires
        consumer.permits_shared(extra),
        read.id() == _access.credential(),
        _access.matches_consumer(consumer),
        _access.id() == consumer_id(*consumer),
    ensures
        batch@ matches Some(trace) ==> trace.ledger == _access.ledger_id(),
        read is Fresh && batch@ is Some ==> batch@.unwrap().items().len() == 0,
        observed@.queue == consumer_id(*consumer),
        observed@.attempts == seq![(*consumer, cleared)],
        cleared ==> observed@.discarded == seq![*consumer] && observed@.released == seq![*consumer],
        !cleared ==> observed@.discarded.len() == 0 && observed@.released.len() == 0,
        batch@.is_some() == cleared,
        batch@ matches Some(trace) ==> trace.disposed(retired@),
        !cleared ==> retired@.len() == 0,
        batch@ matches Some(read) ==> read.observes(_access.id(), _access.capacity(), read.steps.len() + 1),
        batch@ matches Some(read) ==> exists|empty_read: EmptyFrontRead<u8>|
            #[trigger] _access.witnesses_empty_front(empty_read, read.stopped),
    opens_invariants any
{
    let (cleared, batch, Ghost(empty_read), retired) = consumer.clear_bounded_single(
        Tracked(_access.shared.borrow().borrow()), Tracked(read), Tracked(extra),
    );
    let ghost observed = SharedClear {
        queue: consumer_id(*consumer),
        attempts: seq![(*consumer, cleared)],
        discarded: if cleared { seq![*consumer] } else { Seq::empty() },
        released: if cleared { seq![*consumer] } else { Seq::empty() },
    };
    proof {
        if let Some(witness) = empty_read {
            assert(_access.witnesses_empty_front(witness, batch@.unwrap().stopped));
        }
    }
    (cleared, Ghost(observed), batch, retired)
}

} // verus!
