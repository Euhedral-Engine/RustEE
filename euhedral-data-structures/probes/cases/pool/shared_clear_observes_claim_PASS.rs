// expect: verified
use euhedral_data_structures::pool::SharedPool;
use euhedral_data_structures::queues::QueueRead;
use vstd::prelude::*;

verus! {

pub fn shared_clear_reports_the_actual_claim() {
    let (pool, Tracked(fresh)) = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(37));
    let tracked shared = fresh.share();
    let (cleared, Ghost(receipt)) = pool._VERUS_VERIFIED_clear(Tracked(QueueRead::Shared(&shared)));
    let ghost observed = receipt.0;
    assert(receipt.1.is_some() == cleared);
    assert(observed.queue == pool.queue_id());
    assert(observed.attempts.len() == 1);
    assert(observed.attempts[0].1 == cleared);
    if cleared {
        assert(observed.discarded == seq![observed.attempts[0].0]);
        assert(observed.released == seq![observed.attempts[0].0]);
    } else {
        assert(observed.discarded.len() == 0);
        assert(observed.released.len() == 0);
    }
}

} // verus!
