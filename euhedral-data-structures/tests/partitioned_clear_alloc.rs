//! Allocation behavior of partitioned queue construction and clear.
#![cfg(not(loom))]

use euhedral_data_structures::queues::{PartitionedMpmcQueue, PartitionedSpscQueue, TaggedSlot};
use std::alloc::Layout;
use std::hint::black_box;
use std::panic::catch_unwind;

#[path = "common/count_allocations.rs"]
mod count_allocations;

use count_allocations::{allocation_balance, allocations};

#[test]
fn clear_refuses_contention_and_reuses_claims_without_allocating() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe);

    let (queue, producer, consumer) = PartitionedMpmcQueue::with_partitions_and_handles(2, 4);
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

#[test]
fn rejected_chunk_pool_capacity_leaves_no_live_queue_slots() {
    type Item = [u64; 509];
    let chunk_size = 4;
    let slots = Layout::array::<TaggedSlot<Item>>(chunk_size).unwrap();

    let mut queue = None;
    let allocated = allocation_balance(slots, || {
        queue = Some(black_box(
            PartitionedSpscQueue::<Item>::with_pool_and_handles(2, chunk_size, 0),
        ));
    });
    assert!(allocated > 0);
    assert_eq!(allocation_balance(slots, || drop(queue)), -allocated);

    let remaining = allocation_balance(slots, || {
        let result = catch_unwind(|| {
            black_box(PartitionedSpscQueue::<Item>::with_pool_and_handles(
                2,
                chunk_size,
                usize::MAX,
            ))
        });
        assert!(result.is_err());
    });
    assert_eq!(remaining, 0);
}
