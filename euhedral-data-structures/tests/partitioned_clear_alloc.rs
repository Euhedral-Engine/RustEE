//! Multi-consumer clear neither allocates nor holds partial claims on a refusal.
#![cfg(not(loom))]

use euhedral_data_structures::queues::PartitionedMpmcQueue;
use std::hint::black_box;

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::allocations;

#[test]
fn clear_refuses_contention_and_reuses_claims_without_allocating() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe);

    let queue = PartitionedMpmcQueue::with_partitions(2, 4);
    let producer = queue.producer();
    let consumer = queue.consumer();
    assert_eq!(producer.offer_to(0, 3u64), Ok(()));
    assert_eq!(producer.offer_to(1, 5), Ok(()));

    let before = allocations();
    assert_eq!(
        consumer.peek_partition_with(1, |value| {
            assert!(!consumer.clear());
            *value
        }),
        Some(5),
    );
    assert_eq!(consumer.peek_partition_with(0, |value| *value), Some(3));
    assert!(consumer.clear());
    assert!(queue.is_empty());
    assert_eq!(allocations(), before);
}
