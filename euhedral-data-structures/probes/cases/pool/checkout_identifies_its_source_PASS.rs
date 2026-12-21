// expect: verified
use euhedral_data_structures::pool::{SharedPool, SinglePool};
use vstd::prelude::*;

verus! {

pub fn single_factory_preserves_the_buffer_or_refill_occurrence() {
    let mut pool = SinglePool::<u64>::_VERUS_VERIFIED_new(Ghost(38));
    let ghost queue = pool.queue_id();
    let ghost gate = pool.gate_id();
    let ghost buffer = pool.buffered_occurrences();
    let ghost limit = pool.batch_bound();
    let (value, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(|| -> (result: u64) ensures result == 99 { 99 });
    assert(receipt.matches(queue, 8192, gate, value));
    assert(receipt.checkout.single(queue, 8192, limit, buffer));
    assert(receipt.selected.occurrence().value == value);
    assert(receipt.hit.is_some() ==> receipt.selected.occurrence() == receipt.checkout.item.unwrap().occurrence());
    assert(receipt.hit.is_none() ==> value == 99);
}

pub fn shared_factory_preserves_the_polled_occurrence() {
    let pool = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(39));
    let (value, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(|| -> (result: u64) ensures result == 88 { 88 });
    assert(receipt.matches(pool.queue_id(), 8192, pool.gate_id(), value));
    assert(receipt.checkout.shared(pool.queue_id(), 8192));
    assert(receipt.hit.is_some() ==> receipt.selected.occurrence() == receipt.checkout.item.unwrap().occurrence());
    assert(receipt.hit.is_none() ==> value == 88);
}

} // verus!
