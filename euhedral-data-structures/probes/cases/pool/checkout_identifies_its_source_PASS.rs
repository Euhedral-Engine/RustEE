// expect: verified
use euhedral_data_structures::pool::{SharedPool, SinglePool};
use euhedral_data_structures::queues::{OwnsOccurrence, QueueRead, QueueShared};
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {

pub fn single_factory_preserves_the_buffer_or_refill_occurrence() {
    let (mut pool, Tracked(fresh)) = SinglePool::<u64>::_VERUS_VERIFIED_new(Ghost(38));
    let ghost queue = pool.queue_id();
    let ghost gate = pool.gate_id();
    let ghost buffer = pool.buffered_occurrences();
    let ghost limit = pool.batch_bound();
    let (value, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(|| -> (result: u64) ensures result == 99 { 99 },
        Tracked(QueueRead::Fresh(&fresh)),
    );
    assert(receipt.matches(queue, 8192, gate, value));
    assert(receipt.checkout.single(queue, 8192, limit, buffer));
    assert(receipt.selected.occurrence().value == value);
    assert(receipt.hit.is_some() ==> receipt.selected.occurrence() == receipt.checkout.item.unwrap().occurrence());
    assert(receipt.hit.is_none());
    assert(value == 99);
    let (second, Tracked(second_receipt)) = pool._VERUS_VERIFIED_get_or_create(
        || -> (result: u64) ensures result == 99 { 99 },
        Tracked(QueueRead::Fresh(&fresh)),
    );
    assert(second_receipt.hit.is_none());
    assert(second == value);
    let tracked mut first_owned = receipt.selected;
    let tracked mut second_owned = second_receipt.selected;
    proof { first_owned.distinct(&mut second_owned); }
    assert(first_owned.occurrence().id != second_owned.occurrence().id);
}

pub fn shared_factory_preserves_the_polled_occurrence() {
    let (pool, Tracked(fresh)) = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(39));
    let (value, Tracked(receipt)) = pool._VERUS_VERIFIED_get_or_create(|| -> (result: u64) ensures result == 88 { 88 },
        Tracked(QueueRead::Fresh(&fresh)),
    );
    assert(receipt.matches(pool.queue_id(), 8192, pool.gate_id(), value));
    assert(receipt.checkout.shared(pool.queue_id(), 8192));
    assert(receipt.hit.is_some() ==> receipt.selected.occurrence() == receipt.checkout.item.unwrap().occurrence());
    assert(receipt.hit.is_none());
    assert(value == 88);
}

pub fn shared_readers_keep_distinct_equal_valued_items() {
    let (pool, Tracked(fresh)) = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(40));
    let tracked shared = fresh.share();
    let tracked reader = shared.duplicate();
    let (first, Tracked(first_receipt)) = pool._VERUS_VERIFIED_take(Tracked(QueueRead::Shared(&shared)));
    let (second, Tracked(second_receipt)) = pool._VERUS_VERIFIED_take(Tracked(QueueRead::Shared(&reader)));
    if first.is_some() && first == second {
        let tracked mut first_owned = first_receipt.item.tracked_unwrap();
        let tracked mut second_owned = second_receipt.item.tracked_unwrap();
        proof { first_owned.distinct(&mut second_owned); }
        assert(first_owned.occurrence().id != second_owned.occurrence().id);
    }
}

pub fn shared_checkout_and_recycler_can_hold_authority_together(Tracked(view): Tracked<&mut ViewSeen>) {
    let (pool, Tracked(fresh)) = SharedPool::<u64>::_VERUS_VERIFIED_new(Ghost(41));
    let recycler = pool.recycler();
    let tracked reader = fresh.share();
    let tracked writer = reader.duplicate();
    let tracked item = OwnsOccurrence::new(7u64);
    let ghost original = item;
    let (result, Tracked(returned)) = recycler._VERUS_VERIFIED_try_recycle(
        7, Tracked(view), Tracked(None), Tracked(Some(&writer)), Tracked(item),
    );
    assert(returned.preserves(original, result));
    let (value, Tracked(checkout)) = pool._VERUS_VERIFIED_take(Tracked(QueueRead::Shared(&reader)));
    assert(checkout.on_ledger(recycler.ledger_id()));
    assert(checkout.matches(pool.queue_id(), pool.queue_bound(), pool.gate_id(), value));
}

pub fn equal_buffered_values_keep_their_occurrences(
    mut pool: SinglePool<u64>,
    Tracked(shared): Tracked<&QueueShared>,
)
    requires
        pool.valid(),
        shared.id() == pool.queue_credential(),
        pool.buffer().len() == 2,
        pool.buffered_occurrences().len() == 2,
        pool.buffered_occurrences()[0].value == 7,
        pool.buffered_occurrences()[1].value == 7,
        pool.buffered_occurrences()[0].id != pool.buffered_occurrences()[1].id,
{
    let ghost before = pool.buffered_occurrences();
    let (result, Tracked(receipt)) = pool._VERUS_VERIFIED_take(Tracked(QueueRead::Shared(shared)));
    assert(result == Some(7));
    assert(receipt.item.unwrap().occurrence() == before[1]);
    assert(pool.buffered_occurrences() == before.drop_last());
    assert(pool.buffered_occurrences()[0].id == before[0].id);
    assert(pool.buffered_occurrences()[0].id != receipt.item.unwrap().occurrence().id);
}

} // verus!
