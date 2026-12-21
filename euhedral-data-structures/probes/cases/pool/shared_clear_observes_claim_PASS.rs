// expect: verified
use euhedral_data_structures::pool::SharedPool;
use vstd::prelude::*;

verus! {

pub fn shared_clear_reports_the_actual_claim() {
    let pool = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(37));
    let (cleared, Ghost(observed)) = pool._VERUS_VERIFIED_clear();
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
