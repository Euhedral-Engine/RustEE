// verus: proven
//! Composition of the checked pool entry-point contracts.

use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

use super::super::object::{CheckoutReceipt, FactoryReceipt, SharedDisposal, SingleDisposal};
use super::super::pooled::BoxReturn;
use super::super::recycler::ReturnReceipt;
use super::super::{DEFAULT_CAPACITY, PoolRecycler, Pooled, SharedPool, SinglePool};
use crate::queues::ownership::Occurrence;
use crate::queues::{McIdle, OwnsOccurrence, QueueFresh, QueueRead, QueueShared};

verus! {

type View<'a> = Tracked<&'a mut ViewSeen>;
type Checkout = (Option<u64>, Tracked<CheckoutReceipt<u64>>);
type Factory<T> = (T, Tracked<FactoryReceipt<T>>);
type SharedCheckout = (Option<u64>, Tracked<(CheckoutReceipt<u64>, Option<McIdle>)>);
type SharedFactory<T> = (T, Tracked<(FactoryReceipt<T>, Option<McIdle>)>);
type Return<T> = (Result<(), T>, Tracked<ReturnReceipt<T>>);
type Boxed = Box<u64>;

proof fn constructors_are_callable<T>(namespace: Ghost<int>)
    ensures
        call_requires(SinglePool::<T>::_VERUS_VERIFIED_new, (namespace,)),
        call_requires(SharedPool::<T>::_VERUS_VERIFIED_new, (namespace,)),
{
}

proof fn occupied_guard_can_recycle(guard: Pooled<u64>, view: View<'_>)
    requires guard.boxed().is_some(),
    ensures call_requires(Pooled::<u64>::_VERUS_VERIFIED_recycle, (guard, view)),
{
}

proof fn boxed_offer_receipt(
    guard: Pooled<u64>,
    view: View<'_>,
    outcome: (bool, Tracked<BoxReturn<u64>>),
)
    requires
        guard.boxed().is_some(),
        call_ensures(Pooled::<u64>::_VERUS_VERIFIED_recycle, (guard, view), outcome),
{
    occupied_guard_can_recycle(guard, view);
    offer_evidence(guard, outcome.0, outcome.1@, false);
}

proof fn automatic_boxed_offer_receipt(
    guard: &&mut Pooled<u64>,
    view: View<'_>,
)
    requires mut_ref_current(*guard).boxed().is_some(),
{
    assert(call_requires(Pooled::<u64>::_VERUS_VERIFIED_return_on_drop, (*guard, view)));
    let before = mut_ref_current(*guard);
    let after = mut_ref_future(*guard);
    assert forall|outcome: ((), Ghost<Option<(bool, BoxReturn<u64>)>>)|
        #[trigger] call_ensures(Pooled::<u64>::_VERUS_VERIFIED_return_on_drop, (*guard, view), outcome)
        implies {
            &&& after.boxed().is_none()
            &&& after.return_recycler() == before.return_recycler()
            &&& after.reset_callback() == before.reset_callback()
            &&& outcome.1@.is_some()
            &&& outcome.1@.unwrap().1.accepted matches Some(sent) ==>
                before.custody_token().unwrap().precedes(before.return_recycler().ledger_id(), sent.before.tail() as int)
        } by {
            let (returned, receipt) = outcome.1@.unwrap();
            offer_evidence(before, returned, receipt, true);
        }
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
    assert(receipt.accepted.is_some() == returned);
    assert(receipt.accepted matches Some(sent) ==> sent.transfers(
        recycler.ledger_id(), recycler.return_queue(), recycler.return_capacity(),
        Occurrence { id: receipt.occurrence, value: receipt.reset_box },
    ));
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
    shared: &QueueShared,
)
    requires
        mut_ref_current(*pool).valid(),
        shared.id() == mut_ref_current(*pool).queue_credential(),
        mut_ref_current(*pool).buffer().len() == 2,
        mut_ref_current(*pool).buffered_occurrences().len() == 2,
        mut_ref_current(*pool).buffered_occurrences()[0].value == 7,
        mut_ref_current(*pool).buffered_occurrences()[1].value == 7,
        mut_ref_current(*pool).buffered_occurrences()[0].id != mut_ref_current(*pool).buffered_occurrences()[1].id,
{
    let read = Tracked(QueueRead::Shared(shared));
    assert(call_requires(SinglePool::<u64>::_VERUS_VERIFIED_take, (*pool, read)));
    let before = mut_ref_current(*pool);
    let after = mut_ref_future(*pool);
    let entries = before.buffered_occurrences();
    assert forall|result: Checkout|
        #[trigger] call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_take, (*pool, read), result)
        implies {
            &&& result.0 == Some(7)
            &&& result.1@.item.unwrap().occurrence() == entries[1]
            &&& after.buffered_occurrences() == entries.drop_last()
            &&& after.buffered_occurrences()[0].id != result.1@.item.unwrap().occurrence().id
        } by { }
}

proof fn single_clear_requires_fresh_creation(
    namespace: Ghost<int>,
    created: (SinglePool<u64>, Tracked<QueueFresh>),
    clearing: &&mut SinglePool<u64>,
)
    requires
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        mut_ref_current(*clearing) == created.0,
    ensures call_requires(SinglePool::<u64>::_VERUS_VERIFIED_clear,
        (*clearing, Tracked(QueueRead::Fresh(&created.1@)))),
{
}

proof fn single_clear_then_checkout(
    namespace: Ghost<int>,
    created: (SinglePool<u64>, Tracked<QueueFresh>),
    clearing: &&mut SinglePool<u64>,
    taking: &&mut SinglePool<u64>,
    cleared: ((), Tracked<SingleDisposal<u64>>),
)
    requires
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        mut_ref_current(*clearing) == created.0,
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_clear,
            (*clearing, Tracked(QueueRead::Fresh(&created.1@))), cleared),
        mut_ref_future(*clearing) == mut_ref_current(*taking),
{
    constructors_are_callable::<u64>(namespace);
    single_clear_requires_fresh_creation(namespace, created, clearing);
    let read = Tracked(QueueRead::Fresh(&created.1@));
    let before = mut_ref_current(*clearing);
    let cleared_pool = mut_ref_current(*taking);
    assert(call_requires(SinglePool::<u64>::_VERUS_VERIFIED_take, (*taking, read)));
    assert(cleared.1@.buffered == before.buffered_occurrences());
    assert(cleared.1@.batch.ledger == before.ledger_id());
    assert(cleared_pool.queue_id() == before.queue_id());
    assert(cleared_pool.gate_id() == before.gate_id());
    assert(cleared_pool.namespace() == before.namespace());
    assert(cleared_pool.batch_bound() == before.batch_bound());
    assert(cleared_pool.queue_bound() == before.queue_bound());
    assert(cleared_pool.buffered_occurrences().len() == 0);
    assert forall|result: Checkout|
        #[trigger] call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_take, (*taking, read), result)
        implies {
            &&& result.0.is_none()
            &&& result.1@.matches(before.queue_id(), before.queue_bound(), before.gate_id(), result.0)
            &&& result.1@.on_ledger(before.ledger_id())
        } by { }
}

proof fn shared_clear_reports_the_actual_claim(
    namespace: Ghost<int>,
    tracked created: (SharedPool<u64>, Tracked<QueueFresh>),
)
    requires call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
{
    constructors_are_callable::<u64>(namespace);
    let pool = created.0;
    let tracked credential = created.1.get().share();
    let read = Tracked(QueueRead::Shared(&credential));
    assert(call_requires(SharedPool::<u64>::_VERUS_VERIFIED_clear, (&pool, read, Tracked(None))));
    assert forall|result: (bool, Tracked<SharedDisposal<u64>>)|
        #[trigger] call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_clear, (&pool, read, Tracked(None)), result)
        implies {
            let (cleared, summary) = (result.0, result.1@);
            let claim = summary.claims;
            &&& claim.queue == pool.queue_id()
            &&& claim.attempts.len() == 1 && claim.attempts[0].1 == cleared
            &&& summary.batch.is_some() == cleared
            &&& (cleared ==> claim.discarded == seq![claim.attempts[0].0] && claim.released == seq![claim.attempts[0].0])
            &&& (!cleared ==> claim.discarded.len() == 0 && claim.released.len() == 0)
        } by { }
}

proof fn single_fresh_factory_is_callable<T, F: FnOnce() -> T>(
    pool: &&mut SinglePool<T>,
    fresh: &QueueFresh,
    factory: F,
)
    requires
        mut_ref_current(*pool).valid(),
        fresh.id() == mut_ref_current(*pool).queue_credential(),
        call_requires(factory, ()),
    ensures call_requires(SinglePool::<T>::_VERUS_VERIFIED_get_or_create,
        (*pool, factory, Tracked(QueueRead::Fresh(fresh)))),
{
}

proof fn single_close_after_factory_is_callable<T, F: FnOnce() -> T>(
    pool: &&mut SinglePool<T>,
    fresh: &QueueFresh,
    factory: F,
    result: Factory<T>,
    view: View<'_>,
)
    requires call_ensures(SinglePool::<T>::_VERUS_VERIFIED_get_or_create,
        (*pool, factory, Tracked(QueueRead::Fresh(fresh))), result),
    ensures call_requires(SinglePool::<T>::_VERUS_VERIFIED_close, (mut_ref_future(*pool), view)),
{
}

proof fn single_fresh_factory_composition(
    namespace: Ghost<int>,
    created: (SinglePool<u64>, Tracked<QueueFresh>),
    first: &&mut SinglePool<u64>,
    second: &&mut SinglePool<u64>,
    tracked a: Factory<u64>,
    tracked b: Factory<u64>,
)
    requires
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        mut_ref_current(*first) == created.0,
        mut_ref_current(*second) == mut_ref_future(*first),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create,
            (*first, u64::default, Tracked(QueueRead::Fresh(&created.1@))), a),
        call_ensures(SinglePool::<u64>::_VERUS_VERIFIED_get_or_create,
            (*second, u64::default, Tracked(QueueRead::Fresh(&created.1@))), b),
{
    constructors_are_callable::<u64>(namespace);
    let pool = created.0;
    single_fresh_factory_is_callable(first, &created.1@, u64::default);
    single_fresh_factory_is_callable(second, &created.1@, u64::default);
    assert(a.1@.matches(pool.queue_id(), DEFAULT_CAPACITY, pool.gate_id(), a.0));
    assert(a.1@.checkout.single(pool.queue_id(), DEFAULT_CAPACITY, pool.batch_bound(), pool.buffered_occurrences()));
    assert(a.1@.hit.is_none() && b.1@.hit.is_none());
    assert(a.0 == 0 && b.0 == 0);
    let tracked mut first_owned = a.1.get().selected;
    let tracked mut second_owned = b.1.get().selected;
    first_owned.distinct(&mut second_owned);
    assert(first_owned.occurrence().id != second_owned.occurrence().id);
}

proof fn shared_fresh_factory_composition(
    namespace: Ghost<int>,
    created: (SharedPool<u64>, Tracked<QueueFresh>),
)
    requires call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
{
    constructors_are_callable::<u64>(namespace);
    let pool = created.0;
    let read = Tracked(QueueRead::Fresh(&created.1@));
    assert(call_requires(SharedPool::<u64>::_VERUS_VERIFIED_get_or_create, (&pool, u64::default, read, Tracked(None), Tracked(None))));
    assert forall|result: SharedFactory<u64>|
        #[trigger] call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_get_or_create, (&pool, u64::default, read, Tracked(None), Tracked(None)), result)
        implies {
            &&& result.1@.0.matches(pool.queue_id(), DEFAULT_CAPACITY, pool.gate_id(), result.0)
            &&& result.1@.0.checkout.shared(pool.queue_id(), DEFAULT_CAPACITY)
            &&& result.1@.0.hit.is_none() && result.0 == 0
        } by { }
}

proof fn shared_checkout_and_recycler_can_hold_authority_together(
    namespace: Ghost<int>,
    tracked created: (SharedPool<u64>, Tracked<QueueFresh>),
    recycler: PoolRecycler<u64>,
    view: View<'_>,
)
    requires
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_new, (namespace,), created),
        call_ensures(SharedPool::<u64>::recycler, (&created.0,), recycler),
{
    constructors_are_callable::<u64>(namespace);
    let pool = created.0;
    let tracked first = created.1.get().share();
    let tracked second = first.duplicate();
    let writer = Tracked(Some(&second));
    let reader = Tracked(QueueRead::Shared(&first));
    let second_reader = Tracked(QueueRead::Shared(&second));
    let closed = Tracked(None::<&GhostVar<bool>>);
    let tracked owned = OwnsOccurrence::new(7u64);
    let owned = Tracked(owned);

    assert(call_requires(SharedPool::<u64>::recycler, (&pool,)));
    assert(call_requires(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, reader, Tracked(None), Tracked(None))));
    assert(call_requires(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, second_reader, Tracked(None), Tracked(None))));
    assert(call_requires(PoolRecycler::<u64>::_VERUS_VERIFIED_try_recycle,
        (&recycler, 7u64, view, closed, writer, owned)));
    assert forall|offered: Return<u64>|
        #[trigger] call_ensures(PoolRecycler::<u64>::_VERUS_VERIFIED_try_recycle,
            (&recycler, 7u64, view, closed, writer, owned), offered)
        implies offered.1@.preserves(owned@, offered.0) by { }
    assert forall|taken: SharedCheckout|
        #[trigger] call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, reader, Tracked(None), Tracked(None)), taken)
        implies {
            &&& taken.1@.0.on_ledger(recycler.ledger_id())
            &&& taken.1@.0.matches(pool.queue_id(), pool.queue_bound(), pool.gate_id(), taken.0)
        } by { }
    assert forall|taken: SharedCheckout|
        #[trigger] call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, second_reader, Tracked(None), Tracked(None)), taken)
        implies taken.1@.0.matches(pool.queue_id(), pool.queue_bound(), pool.gate_id(), taken.0) by { }
}

/// The returned receipts carry linear ownership even when the values are equal.
/// The shared credential proof above checks both calls before taking either result.
proof fn shared_readers_keep_distinct_equal_valued_items(
    pool: SharedPool<u64>,
    first_reader: &QueueShared,
    second_reader: &QueueShared,
    tracked first: SharedCheckout,
    tracked second: SharedCheckout,
)
    requires
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, Tracked(QueueRead::Shared(first_reader)), Tracked(None), Tracked(None)), first),
        call_ensures(SharedPool::<u64>::_VERUS_VERIFIED_take, (&pool, Tracked(QueueRead::Shared(second_reader)), Tracked(None), Tracked(None)), second),
{
    if first.0.is_some() && first.0 == second.0 {
        let tracked mut first_owned = first.1.get().0.item.tracked_unwrap();
        let tracked mut second_owned = second.1.get().0.item.tracked_unwrap();
        first_owned.distinct_position(&second_owned, pool.ledger_id());
        assert(first_owned.position() != second_owned.position());
        first_owned.distinct(&mut second_owned);
        assert(first_owned.occurrence().id != second_owned.occurrence().id);
    }
}

proof fn single_factory_then_close_preserves_recycler(
    namespace: Ghost<int>,
    created: (SinglePool<Boxed>, Tracked<QueueFresh>),
    recycler: PoolRecycler<Boxed>,
    retained: PoolRecycler<Boxed>,
    checkout: &&mut SinglePool<Boxed>,
    got: Factory<Boxed>,
    close_view: View<'_>,
    return_view: View<'_>,
    item: Boxed,
)
    requires
        call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_new, (namespace,), created),
        call_ensures(SinglePool::<Boxed>::recycler, (&created.0,), recycler),
        call_ensures(PoolRecycler::<Boxed>::clone, (&recycler,), retained),
        mut_ref_current(*checkout) == created.0,
        call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_get_or_create,
            (*checkout, Boxed::default, Tracked(QueueRead::Fresh(&created.1@))), got),
{
    constructors_are_callable::<Boxed>(namespace);
    assert(call_requires(SinglePool::<Boxed>::recycler, (&created.0,)));
    assert(call_requires(PoolRecycler::<Boxed>::clone, (&recycler,)));
    single_fresh_factory_is_callable(checkout, &created.1@, Boxed::default);
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == created.0.queue_id());
    assert(retained.return_capacity() == created.0.queue_bound());
    assert(retained.ledger_id() == mut_ref_future(*checkout).ledger_id());
    assert(got.1@.hit.is_none());
    assert(call_ensures(Boxed::default, (), got.0));
    single_close_after_factory_is_callable(checkout, &created.1@, Boxed::default, got, close_view);
    assert forall|closed: ((), Tracked<GhostVar<bool>>)|
        #[trigger] call_ensures(SinglePool::<Boxed>::_VERUS_VERIFIED_close, (mut_ref_future(*checkout), close_view), closed)
        implies closed.1@.id() == retained.gate_id() && closed.1@@ by {
            closed_recycler_refuses(retained, &closed.1@, return_view, item);
        }
}

proof fn shared_factory_then_close_preserves_recycler(
    namespace: Ghost<int>,
    created: (SharedPool<Boxed>, Tracked<QueueFresh>),
    recycler: PoolRecycler<Boxed>,
    retained: PoolRecycler<Boxed>,
    got: SharedFactory<Boxed>,
    close_view: View<'_>,
    return_view: View<'_>,
    item: Boxed,
)
    requires
        call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_new, (namespace,), created),
        call_ensures(SharedPool::<Boxed>::recycler, (&created.0,), recycler),
        call_ensures(PoolRecycler::<Boxed>::clone, (&recycler,), retained),
        call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_get_or_create,
            (&created.0, Boxed::default, Tracked(QueueRead::Fresh(&created.1@)), Tracked(None), Tracked(None)), got),
{
    constructors_are_callable::<Boxed>(namespace);
    let pool = created.0;
    let read = Tracked(QueueRead::Fresh(&created.1@));
    assert(call_requires(SharedPool::<Boxed>::recycler, (&pool,)));
    assert(call_requires(PoolRecycler::<Boxed>::clone, (&recycler,)));
    assert(call_requires(SharedPool::<Boxed>::_VERUS_VERIFIED_get_or_create, (&pool, Boxed::default, read, Tracked(None), Tracked(None))));
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.ledger_id() == pool.ledger_id());
    assert(got.1@.0.hit.is_none());
    assert(call_ensures(Boxed::default, (), got.0));
    assert(call_requires(SharedPool::<Boxed>::_VERUS_VERIFIED_close, (pool, close_view)));
    assert forall|closed: ((), Tracked<GhostVar<bool>>)|
        #[trigger] call_ensures(SharedPool::<Boxed>::_VERUS_VERIFIED_close, (pool, close_view), closed)
        implies closed.1@.id() == retained.gate_id() && closed.1@@ by {
            closed_recycler_refuses(retained, &closed.1@, return_view, item);
        }
}

proof fn closed_recycler_refuses(
    recycler: PoolRecycler<Boxed>,
    witness: &GhostVar<bool>,
    view: View<'_>,
    item: Boxed,
)
    requires witness.id() == recycler.gate_id(), witness@,
{
    let witness = Tracked(Some(witness));
    let shared = Tracked(None::<&QueueShared>);
    let tracked owned = OwnsOccurrence::new(item);
    let owned = Tracked(owned);
    assert(call_requires(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
        (&recycler, item, view, witness, shared, owned)));
    assert forall|returned: Return<Boxed>|
        #[trigger] call_ensures(PoolRecycler::<Boxed>::_VERUS_VERIFIED_try_recycle,
            (&recycler, item, view, witness, shared, owned), returned)
        implies returned.0 == Err(item) && returned.1@.rejected == Some(owned@) by { }
}

} // verus!
