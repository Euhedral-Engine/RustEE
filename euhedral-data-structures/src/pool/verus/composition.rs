// verus: proven
//! Composition of the checked pool entry-point contracts.

use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

use super::super::object::{CheckoutReceipt, FactoryReceipt};
use super::super::pooled::BoxReturn;
use super::super::queue_boundary::SharedClear;
use super::super::recycler::ReturnReceipt;
use super::super::{DEFAULT_CAPACITY, PoolRecycler, Pooled, SharedPool, SinglePool};
use crate::queues::ownership::{Occurrence, ReadBatch};
use crate::queues::{OwnsOccurrence, QueueFresh, QueueRead, QueueShared};

verus! {

type View<'a> = Tracked<&'a mut ViewSeen>;
type Checkout = (Option<u64>, Tracked<CheckoutReceipt<u64>>);
type Factory<T> = (T, Tracked<FactoryReceipt<T>>);
type Return<T> = (Result<(), T>, Tracked<ReturnReceipt<T>>);
type Boxed = Box<u64>;

proof fn boxed_offer_receipt(
    guard: Pooled<u64>,
    view: View<'_>,
    outcome: (bool, Ghost<BoxReturn<u64>>),
)
    requires
        guard.boxed().is_some(),
        call_ensures(Pooled::<u64>::_VERUS_VERIFIED_recycle, (guard, view), outcome),
{
    offer_evidence(guard, outcome.0, outcome.1@, false);
}

proof fn automatic_boxed_offer_receipt(
    guard: &&mut Pooled<u64>,
    view: View<'_>,
    outcome: ((), Ghost<Option<(bool, BoxReturn<u64>)>>),
)
    requires
        mut_ref_current(*guard).boxed().is_some(),
        call_ensures(Pooled::<u64>::_VERUS_VERIFIED_return_on_drop, (*guard, view), outcome),
{
    let before = mut_ref_current(*guard);
    let after = mut_ref_future(*guard);
    assert(after.boxed().is_none());
    assert(after.return_recycler() == before.return_recycler());
    assert(after.reset_callback() == before.reset_callback());
    assert(outcome.1@.is_some());
    let (returned, receipt) = outcome.1@.unwrap();
    offer_evidence(before, returned, receipt, true);
}

proof fn offer_evidence(
    guard: Pooled<u64>,
    returned: bool,
    receipt: BoxReturn<u64>,
    automatic: bool,
)
    requires
        guard.boxed().is_some(),
        receipt.matches(guard.boxed().unwrap(), guard.occurrence_id().unwrap(), &guard, returned, automatic),
{
    let recycler = guard.return_recycler();
    assert(receipt.reset.input == *guard.boxed().unwrap());
    assert(receipt.reset.callback == guard.reset_callback());
    assert(receipt.offer_observation() matches Some(observed) ==> {
        &&& observed.original.id == receipt.occurrence
        &&& observed.original.value == receipt.reset_box
        &&& observed.accounts_for(recycler.return_queue(), recycler.return_capacity(), observed.original, observed.result)
        &&& observed.result.is_ok() == returned
        &&& (observed.result matches Err(rejected) ==> rejected == receipt.reset_box)
    });
}

proof fn equal_buffered_values_keep_their_occurrences(
    pool: &&mut SinglePool<u64>,
    read: Tracked<QueueRead<'_>>,
    result: Checkout,
)
    requires
        call_requires(SinglePool::<u64>::_VERUS_VERIFIED_take, (*pool, read)),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_take, (*pool, read), result),
        mut_ref_current(*pool).buffer().len() == 2,
        mut_ref_current(*pool).buffered_occurrences().len() == 2,
        mut_ref_current(*pool).buffered_occurrences()[0].value == 7,
        mut_ref_current(*pool).buffered_occurrences()[1].value == 7,
        mut_ref_current(*pool).buffered_occurrences()[0].id != mut_ref_current(*pool).buffered_occurrences()[1].id,
{
    let before = mut_ref_current(*pool);
    let after = mut_ref_future(*pool);
    let entries = before.buffered_occurrences();
    assert(result.0 == Some(7));
    assert(result.1@.item.unwrap().occurrence() == entries[1]);
    assert(after.buffered_occurrences() == entries.drop_last());
    assert(after.buffered_occurrences()[0].id != result.1@.item.unwrap().occurrence().id);
}

proof fn single_clear_then_checkout(
    clearing: &&mut SinglePool<u64>,
    taking: &&mut SinglePool<u64>,
    read: Tracked<QueueRead<'_>>,
    cleared: ((), Ghost<(Seq<Occurrence<u64>>, ReadBatch<u64>)>),
    result: Checkout,
)
    requires
        call_requires(SinglePool::<u64>::_VERUS_VERIFIED_clear, (*clearing, read)),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_clear, (*clearing, read), cleared),
        mut_ref_future(*clearing) == mut_ref_current(*taking),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_take, (*taking, read), result),
        read@ is Fresh,
{
    let before = mut_ref_current(*clearing);
    let cleared_pool = mut_ref_current(*taking);
    assert(call_requires(SinglePool::<u64>::_VERUS_VERIFIED_take, (*taking, read)));
    assert(cleared.1@.0 == before.buffered_occurrences());
    assert(cleared.1@.1.ledger == before.ledger_id());
    assert(cleared_pool.queue_id() == before.queue_id());
    assert(cleared_pool.gate_id() == before.gate_id());
    assert(cleared_pool.namespace() == before.namespace());
    assert(cleared_pool.batch_bound() == before.batch_bound());
    assert(cleared_pool.queue_bound() == before.queue_bound());
    assert(cleared_pool.buffered_occurrences().len() == 0);
    assert(result.0.is_none());
    assert(result.1@.matches(before.queue_id(), before.queue_bound(), before.gate_id(), result.0));
    assert(result.1@.on_ledger(before.ledger_id()));
}

proof fn shared_clear_reports_the_actual_claim(
    pool: SharedPool<u64>,
    read: Tracked<QueueRead<'_>>,
    result: (bool, Ghost<(SharedClear<u64>, Option<ReadBatch<u64>>)>),
)
    requires call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_clear, (&pool, read), result),
{
    let (cleared, summary) = (result.0, result.1@);
    let claim = summary.0;
    assert(claim.queue == pool.queue_id());
    assert(claim.attempts.len() == 1 && claim.attempts[0].1 == cleared);
    assert(summary.1.is_some() == cleared);
    assert(cleared ==> claim.discarded == seq![claim.attempts[0].0] && claim.released == seq![claim.attempts[0].0]);
    assert(!cleared ==> claim.discarded.len() == 0 && claim.released.len() == 0);
}

proof fn single_fresh_factory_composition<F: FnOnce() -> u64>(
    namespace: Ghost<int>,
    created: (SinglePool<u64>, Tracked<QueueFresh>),
    first: &&mut SinglePool<u64>,
    second: &&mut SinglePool<u64>,
    factory: F,
    read: Tracked<QueueRead<'_>>,
    tracked a: Factory<u64>,
    tracked b: Factory<u64>,
)
    requires
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        mut_ref_current(*first) == created.0,
        mut_ref_current(*second) == mut_ref_future(*first),
        read@ is Fresh,
        read@.id() == created.1@.id(),
        call_requires(factory, ()),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create, (*first, factory, read), a),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create, (*second, factory, read), b),
        forall |v: u64| #[trigger] call_ensures(factory, (), v) ==> v == 99,
{
    let pool = created.0;
    assert(call_requires(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create, (*first, factory, read)));
    assert(call_requires(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create, (*second, factory, read)));
    assert(a.1@.matches(pool.queue_id(), DEFAULT_CAPACITY, pool.gate_id(), a.0));
    assert(a.1@.checkout.single(pool.queue_id(), DEFAULT_CAPACITY, pool.batch_bound(), pool.buffered_occurrences()));
    assert(a.1@.hit.is_none());
    assert(b.1@.hit.is_none());
    assert(a.0 == 99 && b.0 == 99);
    let tracked mut first_owned = a.1.get().selected;
    let tracked mut second_owned = b.1.get().selected;
    first_owned.distinct(&mut second_owned);
    assert(first_owned.occurrence().id != second_owned.occurrence().id);
}

proof fn shared_fresh_factory_composition<F: FnOnce() -> u64>(
    namespace: Ghost<int>,
    created: (SharedPool<u64>, Tracked<QueueFresh>),
    factory: F,
    read: Tracked<QueueRead<'_>>,
    result: Factory<u64>,
)
    requires
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        read@ is Fresh,
        read@.id() == created.1@.id(),
        call_requires(factory, ()),
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_get_or_create, (&created.0, factory, read), result),
        forall |v: u64| #[trigger] call_ensures(factory, (), v) ==> v == 88,
{
    let (pool, _) = created;
    assert(call_requires(SharedPool::<u64>::_VERUS_VERIFIED_get_or_create, (&pool, factory, read)));
    assert(result.1@.matches(pool.queue_id(), DEFAULT_CAPACITY, pool.gate_id(), result.0));
    assert(result.1@.checkout.shared(pool.queue_id(), DEFAULT_CAPACITY));
    assert(result.1@.hit.is_none() && result.0 == 88);
}

proof fn shared_readers_keep_distinct_equal_valued_items(
    pool: SharedPool<u64>,
    first_reader: Tracked<QueueRead<'_>>,
    second_reader: Tracked<QueueRead<'_>>,
    tracked first: Checkout,
    tracked second: Checkout,
)
    requires
        call_requires(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, first_reader)),
        call_requires(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, second_reader)),
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, first_reader), first),
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, second_reader), second),
{
    if first.0.is_some() && first.0 == second.0 {
        let tracked mut first_owned = first.1.get().item.tracked_unwrap();
        let tracked mut second_owned = second.1.get().item.tracked_unwrap();
        first_owned.distinct(&mut second_owned);
        assert(first_owned.occurrence().id != second_owned.occurrence().id);
    }
}

proof fn sharing_keeps_the_creation_credential(tracked fresh: QueueFresh)
    -> (tracked credentials: (QueueShared, QueueShared))
    ensures credentials.0.id() == fresh.id(), credentials.1.id() == fresh.id(),
{
    let tracked reader = fresh.share();
    let tracked writer = reader.duplicate();
    (reader, writer)
}

proof fn shared_checkout_and_recycler_can_hold_authority_together(
    pool: SharedPool<u64>,
    recycler: PoolRecycler<u64>,
    reader: Tracked<QueueRead<'_>>,
    writer: Tracked<Option<&QueueShared>>,
    view: View<'_>,
    closed: Tracked<Option<&GhostVar<bool>>>,
    item: u64,
    owned: Tracked<OwnsOccurrence<u64>>,
    offered: Return<u64>,
    taken: Checkout,
)
    requires
        call_ensures(SharedPool::<u64>::recycler, (&pool,), recycler),
        call_requires(PoolRecycler::<u64>::_VERUS_VERIFIED_try_recycle, (&recycler, item, view, closed, writer, owned)),
        call_ensures(PoolRecycler::<u64>::_VERUS_VERIFIED_try_recycle, (&recycler, item, view, closed, writer, owned), offered),
        call_requires(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, reader)),
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, reader), taken),
{
    assert(offered.1@.preserves(owned@, offered.0));
    assert(taken.1@.on_ledger(recycler.ledger_id()));
    assert(taken.1@.matches(pool.queue_id(), pool.queue_bound(), pool.gate_id(), taken.0));
}

proof fn single_factory_then_close_preserves_recycler<F: FnOnce() -> Boxed>(
    namespace: Ghost<int>,
    created: (SinglePool<Boxed>, Tracked<QueueFresh>),
    recycler: PoolRecycler<Boxed>,
    retained: PoolRecycler<Boxed>,
    checkout: &&mut SinglePool<Boxed>,
    init: F,
    read: Tracked<QueueRead<'_>>,
    got: Factory<Boxed>,
    close_view: View<'_>,
    closed: ((), Tracked<GhostVar<bool>>),
    return_view: View<'_>,
    witness: Tracked<Option<&GhostVar<bool>>>,
    shared: Tracked<Option<&QueueShared>>,
    item: Boxed,
    owned: Tracked<OwnsOccurrence<Boxed>>,
    returned: Return<Boxed>,
)
    requires
        call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_new, (namespace,), created),
        call_ensures(SinglePool::<Boxed>::recycler, (&created.0,), recycler),
        call_ensures(PoolRecycler::<Boxed>::clone, (&recycler,), retained),
        mut_ref_current(*checkout) == created.0,
        read@ is Fresh,
        read@.id() == created.1@.id(),
        call_requires(init, ()),
        call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_get_or_create, (*checkout, init, read), got),
        call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_close, (mut_ref_future(*checkout), close_view), closed),
        witness@ matches Some(right) && *right == closed.1@,
        shared@ is None,
        owned@.occurrence().value == item,
        call_ensures(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
            (&retained, item, return_view, witness, shared, owned), returned),
        forall |value: Boxed| #[trigger] call_ensures(init, (), value) ==> *value == 42,
{
    assert(call_requires(SinglePool::<Boxed>::recycler, (&created.0,)));
    assert(call_requires(SinglePool::<Boxed>::_VERUS_VERIFIED_get_or_create, (*checkout, init, read)));
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == created.0.queue_id());
    assert(retained.return_capacity() == created.0.queue_bound());
    assert(retained.ledger_id() == mut_ref_future(*checkout).ledger_id());
    assert(got.1@.hit.is_none() && *got.0 == 42);
    assert(call_requires(SinglePool::<Boxed>::_VERUS_VERIFIED_close, (mut_ref_future(*checkout), close_view)));
    assert(retained.gate_id() == closed.1@.id());
    assert(call_requires(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
        (&retained, item, return_view, witness, shared, owned)));
    assert(returned.0 == Err(item));
    assert(returned.1@.rejected == Some(owned@));
}

proof fn shared_factory_then_close_preserves_recycler<F: FnOnce() -> Boxed>(
    namespace: Ghost<int>,
    created: (SharedPool<Boxed>, Tracked<QueueFresh>),
    recycler: PoolRecycler<Boxed>,
    retained: PoolRecycler<Boxed>,
    init: F,
    read: Tracked<QueueRead<'_>>,
    got: Factory<Boxed>,
    close_view: View<'_>,
    closed: ((), Tracked<GhostVar<bool>>),
    return_view: View<'_>,
    witness: Tracked<Option<&GhostVar<bool>>>,
    shared: Tracked<Option<&QueueShared>>,
    item: Boxed,
    owned: Tracked<OwnsOccurrence<Boxed>>,
    returned: Return<Boxed>,
)
    requires
        call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_new, (namespace,), created),
        call_ensures(SharedPool::<Boxed>::recycler, (&created.0,), recycler),
        call_ensures(PoolRecycler::<Boxed>::clone, (&recycler,), retained),
        read@ is Fresh,
        read@.id() == created.1@.id(),
        call_requires(init, ()),
        call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_get_or_create, (&created.0, init, read), got),
        call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_close, (created.0, close_view), closed),
        witness@ matches Some(right) && *right == closed.1@,
        shared@ is None,
        owned@.occurrence().value == item,
        call_ensures(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
            (&retained, item, return_view, witness, shared, owned), returned),
        forall |value: Boxed| #[trigger] call_ensures(init, (), value) ==> *value == 42,
{
    let pool = created.0;
    assert(call_requires(SharedPool::<Boxed>::_VERUS_VERIFIED_get_or_create, (&pool, init, read)));
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.ledger_id() == pool.ledger_id());
    assert(got.1@.hit.is_none() && *got.0 == 42);
    assert(retained.gate_id() == closed.1@.id());
    assert(call_requires(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
        (&retained, item, return_view, witness, shared, owned)));
    assert(returned.0 == Err(item));
    assert(returned.1@.rejected == Some(owned@));
}

} // verus!
