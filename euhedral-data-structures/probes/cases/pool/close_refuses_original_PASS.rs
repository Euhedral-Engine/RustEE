// expect: verified
use euhedral_data_structures::pool::{SharedPool, SinglePool};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub fn single_returns_the_original_after_close(
    original: Box<u64>,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> (result: Result<(), Box<u64>>)
    ensures result == Err(original),
{
    let pool = SinglePool::<Box<u64>>::_VERUS_VERIFIED_new(Ghost(35));
    let recycler = pool.recycler();
    let retained = recycler.clone();
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.gate_id() == pool.gate_id());
    let ((), Tracked(closed)) = pool._VERUS_VERIFIED_close(Tracked(&mut *view));
    let (result, _) = retained._VERUS_VERIFIED_try_recycle(original, Tracked(view), Tracked(Some(&closed)));
    result
}

pub fn shared_returns_the_original_after_close(
    original: Box<u64>,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> (result: Result<(), Box<u64>>)
    ensures result == Err(original),
{
    let pool = SharedPool::<Box<u64>>::_VERUS_VERIFIED_new(Ghost(36));
    let recycler = pool.recycler();
    let retained = recycler.clone();
    assert(retained.return_producer() == recycler.return_producer());
    assert(retained.return_queue() == pool.queue_id());
    assert(retained.return_capacity() == pool.queue_bound());
    assert(retained.gate_id() == pool.gate_id());
    let ((), Tracked(closed)) = pool._VERUS_VERIFIED_close(Tracked(&mut *view));
    let (result, _) = retained._VERUS_VERIFIED_try_recycle(original, Tracked(view), Tracked(Some(&closed)));
    result
}

} // verus!
