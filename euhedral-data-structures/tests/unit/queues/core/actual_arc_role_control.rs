// verus: proven
use super::{SpscQueue, queue::role_types::single_requires_exclusive_ownership};
use vstd::prelude::*;

#[verus_verify]
fn public_constructor_gives_both_exact_initial_roles() {
    proof_decl! {
        single_requires_exclusive_ownership();
        let tracked mut producer_seen;
        let tracked mut consumer_seen;
    }
    let (queue, producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen)) }
        SpscQueue::<u64>::new_with_handles(4)
    };
    let busy_p = {
        proof_with! { Tracked(&mut producer_seen), Tracked(Some(&producer)) }
        queue.try_producer()
    };
    let busy_c = {
        proof_with! { Tracked(&mut consumer_seen), Tracked(Some(&consumer)) }
        queue.try_consumer()
    };
    proof! { assert(busy_p.is_none() && busy_c.is_none()); }
}
