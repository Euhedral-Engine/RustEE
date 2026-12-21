// expect: verified
use euhedral_data_structures::pool::{SharedPool, SinglePool};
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

pub fn single_clear_preserves_the_queue_and_credential_for_checkout() {
    let (mut pool, Tracked(fresh)) = SinglePool::<u64>::_VERUS_VERIFIED_new(Ghost(43));
    let ghost queue = pool.queue_id();
    let ghost ledger = pool.ledger_id();
    let ghost gate = pool.gate_id();
    let ghost namespace = pool.namespace();
    let ghost capacity = pool.queue_bound();
    let ghost batch_bound = pool.batch_bound();
    let ghost buffered = pool.buffered_occurrences();
    let ((), Ghost(clear)) = pool._VERUS_VERIFIED_clear(Tracked(QueueRead::Fresh(&fresh)));
    assert(clear.0 == buffered && clear.1.ledger == ledger);
    assert(pool.buffered_occurrences().len() == 0);
    assert(pool.queue_id() == queue && pool.ledger_id() == ledger);
    assert(pool.gate_id() == gate && pool.namespace() == namespace);
    assert(pool.queue_bound() == capacity && pool.batch_bound() == batch_bound);
    let (result, Tracked(checkout)) = pool._VERUS_VERIFIED_take(Tracked(QueueRead::Fresh(&fresh)));
    assert(result.is_none());
    assert(checkout.matches(queue, capacity, gate, result));
    assert(checkout.on_ledger(ledger));
}

} // verus!
