// expect: verified
use euhedral_data_structures::pool::{Pooled, SharedPool, SinglePool};
use euhedral_data_structures::queues::{OwnsOccurrence, QueueRead};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub fn single_returns_the_original_after_close(
    original: Box<u64>,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> (result: Result<(), Box<u64>>)
    ensures result == Err(original),
{
    let (mut pool, Tracked(fresh)) = SinglePool::<Box<u64>>::_VERUS_VERIFIED_new(Ghost(35));
    let recycler = pool.recycler();
    let retained = recycler.clone();
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.gate_id() == pool.gate_id());
    let (created, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(
        || -> (value: Box<u64>) ensures *value == 42 { Box::new(42) },
        Tracked(QueueRead::Fresh(&fresh)),
    );
    assert(receipt.hit.is_none());
    assert(*created == 42);
    assert(retained.ledger_id() == pool.ledger_id());
    let ((), Tracked(closed)) = pool._VERUS_VERIFIED_close(Tracked(&mut *view));
    let tracked owned = OwnsOccurrence::new(original);
    let ghost occurrence = owned.occurrence();
    let (result, Tracked(receipt)) = retained._VERUS_VERIFIED_try_recycle(original, Tracked(view), Tracked(Some(&closed)), Tracked(None), Tracked(owned));
    assert(receipt.rejected.unwrap().occurrence() == occurrence);
    result
}

pub fn shared_returns_the_original_after_close(
    original: Box<u64>,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> (result: Result<(), Box<u64>>)
    ensures result == Err(original),
{
    let (pool, Tracked(fresh)) = SharedPool::<Box<u64>>::_VERUS_VERIFIED_new(Ghost(36));
    let recycler = pool.recycler();
    let retained = recycler.clone();
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.gate_id() == pool.gate_id());
    let (created, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(
        || -> (value: Box<u64>) ensures *value == 42 { Box::new(42) },
        Tracked(QueueRead::Fresh(&fresh)),
    );
    assert(receipt.hit.is_none());
    assert(*created == 42);
    assert(retained.ledger_id() == pool.ledger_id());
    let ((), Tracked(closed)) = pool._VERUS_VERIFIED_close(Tracked(&mut *view));
    let tracked owned = OwnsOccurrence::new(original);
    let ghost occurrence = owned.occurrence();
    let (result, Tracked(receipt)) = retained._VERUS_VERIFIED_try_recycle(original, Tracked(view), Tracked(Some(&closed)), Tracked(None), Tracked(owned));
    assert(receipt.rejected.unwrap().occurrence() == occurrence);
    result
}

pub fn boxed_return_preserves_the_queue_offer_evidence(
    guard: Pooled<u64>,
    Tracked(view): Tracked<&mut ViewSeen>,
)
    requires guard.boxed().is_some(),
{
    let ghost recycler = guard.return_recycler();
    let ghost occurrence = guard.occurrence_id().unwrap();
    let ghost input = guard.boxed().unwrap();
    let ghost callback = guard.reset_callback();
    let (returned, Ghost(receipt)) = guard._VERUS_VERIFIED_recycle(Tracked(view));
    assert(receipt.reset.input == *input);
    assert(receipt.reset.callback == callback);
    assert(receipt.offer_observation() matches Some(observed) ==> {
        &&& observed.original.id == occurrence
        &&& observed.original.value == receipt.reset_box
        &&& observed.accounts_for(recycler.return_queue(), recycler.return_capacity(), observed.original, observed.result)
        &&& observed.result.is_ok() == returned
        &&& (observed.result matches Err(rejected) ==> rejected == receipt.reset_box)
    });
}

} // verus!
