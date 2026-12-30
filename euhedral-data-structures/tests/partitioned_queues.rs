//! Smoke and unwind boundary tests for partitioned queues.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its drop records"
)]

use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::queues::partitioned::OfferDestination;
use euhedral_data_structures::queues::{
    PartitionedMpmcQueue, PartitionedMpscQueue, PartitionedSpmcQueue, PartitionedSpscQueue,
};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex};

#[test]
#[should_panic(expected = "partitions must be positive")]
fn zero_partitions_are_rejected() {
    PartitionedSpscQueue::<u64>::with_pool(0, 4, 0);
}

#[test]
fn partitioned_queues_operate_across_all_role_combinations() {
    let (spsc, mut sp, mut sc) = PartitionedSpscQueue::with_partitions_and_handles(3, 4);
    for p in 0..3 {
        assert_eq!(sp.offer_to(p, p as u64 + 10), Ok(()));
    }
    let mut spsc_out = Vec::new();
    assert_eq!(sc.drain_all(|v| spsc_out.push(v)), 3);
    assert_eq!(spsc_out, [10, 11, 12]);
    assert!(spsc.is_empty());

    let (mpsc, mp, mut mc) = PartitionedMpscQueue::with_partitions_and_handles(2, 4);
    assert_eq!(mp.offer_to(0, 1u64), Ok(()));
    assert_eq!(mp.offer_to(1, 2u64), Ok(()));
    assert_eq!(mc.poll(), Some(1));
    assert_eq!(mc.poll(), Some(2));
    assert!(mpsc.is_empty());

    let (spmc, mut sp2, mc2) = PartitionedSpmcQueue::with_partitions_and_handles(2, 4);
    assert_eq!(sp2.offer_to(0, 3u64), Ok(()));
    assert_eq!(sp2.offer_to(1, 4u64), Ok(()));
    assert_eq!(mc2.peek_with(|v| *v), Some(3));
    assert_eq!(mc2.poll(), Some(3));
    assert_eq!(mc2.poll(), Some(4));
    assert!(spmc.is_empty());

    let (mpmc, mp2, mc3) = PartitionedMpmcQueue::with_partitions_and_handles(2, 4);
    assert_eq!(mp2.offer_to(0, 5u64), Ok(()));
    assert_eq!(mp2.offer_to(1, 6u64), Ok(()));
    let mut mpmc_out = Vec::new();
    assert_eq!(mc3.drain_all(|v| mpmc_out.push(v)), 2);
    assert_eq!(mpmc_out, [5, 6]);
    assert!(mpmc.is_empty());
}

#[test]
fn dropping_the_queue_drops_each_remaining_element_once() {
    struct Tracked(usize, Arc<Mutex<Vec<usize>>>);
    impl Drop for Tracked {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(self.0);
        }
    }

    let dropped = Arc::new(Mutex::new(Vec::new()));
    {
        let (_queue, producer, consumer) = PartitionedMpmcQueue::with_partitions_and_handles(3, 4);
        for id in 0..12 {
            assert!(
                producer
                    .offer_to(id % 3, Tracked(id, Arc::clone(&dropped)))
                    .is_ok()
            );
        }
        for _ in 0..4 {
            assert!(consumer.poll().is_some());
        }
    }

    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    assert_eq!(ids, (0..12).collect::<Vec<_>>());
}

#[test]
fn a_destructor_unwind_releases_every_partition_claim() {
    struct Item {
        value: u32,
        unwind: bool,
    }

    impl Drop for Item {
        fn drop(&mut self) {
            assert!(!self.unwind, "the item destructor unwound");
        }
    }

    let (queue, producer, consumer) = PartitionedMpmcQueue::with_partitions_and_handles(2, 4);
    assert!(
        producer
            .offer_to(
                0,
                Item {
                    value: 7,
                    unwind: true
                }
            )
            .is_ok()
    );
    assert!(
        producer
            .offer_to(
                1,
                Item {
                    value: 9,
                    unwind: false
                }
            )
            .is_ok()
    );

    let failure = catch_unwind(AssertUnwindSafe(|| consumer.clear()));
    assert!(failure.is_err());
    assert_eq!(consumer.peek_partition_with(1, |item| item.value), Some(9));
    assert!(
        producer
            .offer_to(
                0,
                Item {
                    value: 11,
                    unwind: false
                }
            )
            .is_ok()
    );
    assert_eq!(consumer.peek_partition_with(0, |item| item.value), Some(11));
    assert!(consumer.clear());
    assert!(queue.is_empty());
}

#[test]
fn an_unavailable_partition_releases_roles_already_claimed_by_the_wrapper() {
    let queue = PartitionedSpscQueue::<u64>::with_partitions(4, 4);
    for held in 0..queue.partitions() {
        let busy = queue.partition(held).unwrap();
        let producer = busy.try_producer().expect("the producer starts free");
        let consumer = busy.try_consumer().expect("the consumer starts free");
        assert!(queue.try_producer().is_none());
        assert!(queue.try_consumer().is_none());
        assert!(busy.try_producer().is_none());
        assert!(busy.try_consumer().is_none());
        for index in 0..held {
            let earlier = queue.partition(index).unwrap();
            assert!(
                earlier.try_producer().is_some(),
                "producer {index} before {held}"
            );
            assert!(
                earlier.try_consumer().is_some(),
                "consumer {index} before {held}"
            );
        }
        drop(producer);
        drop(consumer);
        assert!(queue.try_producer().is_some());
        assert!(queue.try_consumer().is_some());
    }
}

#[test]
fn a_stateful_stop_sees_each_front_once_across_targeted_and_scanned_drains() {
    macro_rules! check {
        ($queue:ident) => {{
            let (_queue, ref mut producer, ref mut consumer) =
                $queue::<u64>::with_partitions_and_handles(2, 4);
            for value in [10, 11, 12] {
                producer.offer_to(0, value).unwrap();
            }
            producer.offer_to(1, 20).unwrap();

            let mut checked = Vec::new();
            let mut stop = |item: &u64| {
                checked.push(*item);
                matches!(checked.len(), 2 | 5)
            };
            let mut delivered = Vec::new();
            let mut consume = |item| delivered.push(item);
            assert_eq!(
                consumer.drain_partition_while(0, &mut consume, &mut stop, 3),
                Some(1)
            );
            assert_eq!(
                consumer.drain_partition_while(0, &mut consume, &mut stop, 0),
                Some(0)
            );
            assert_eq!(consumer.drain_while(consume, stop, 3), 2);
            assert_eq!(checked, [10, 11, 11, 12, 20]);
            assert_eq!(delivered, [10, 11, 12]);
            assert_eq!(consumer.poll_partition(1), Some(20));
        }};
    }

    check!(PartitionedSpscQueue);
    check!(PartitionedMpscQueue);
    check!(PartitionedSpmcQueue);
    check!(PartitionedMpmcQueue);
}

#[test]
fn counted_offers_leave_each_entry_for_its_consumer() {
    let count = ClosableCount::new();
    let (queue, producer, mut consumer) = PartitionedMpscQueue::with_partitions_and_handles(2, 4);
    for (item, destination) in [
        OfferDestination::Partition(0),
        OfferDestination::Seed(u64::MAX),
        OfferDestination::Random,
    ]
    .into_iter()
    .enumerate()
    {
        let guard = Leaving::new(&count);
        assert!(count.enter());
        guard.add(1);
        assert_eq!(producer.offer_counted(destination, item, guard), Ok(()));
        assert_eq!(count.count(), 1);
        assert!(!count.close_if_empty());
        let removed = match destination {
            OfferDestination::Partition(i) => consumer.poll_partition(i),
            OfferDestination::Seed(_) => consumer.poll_partition(1),
            OfferDestination::Random => consumer.poll(),
        };
        assert_eq!(removed, Some(item));
        count.leave(1);
        assert!(queue.is_empty());
    }
    assert!(count.close_if_empty());
}

#[test]
fn counted_offers_return_the_item_and_balance_refused_entries() {
    let count = ClosableCount::new();
    let (queue, producer, _consumer) = PartitionedMpscQueue::with_partitions_and_handles(2, 4);
    for (partition, held) in [(0, 0), (0, 2), (2, 1)] {
        let guard = Leaving::new(&count);
        for _ in 0..held {
            assert!(count.enter());
            guard.add(1);
        }
        let item = Box::new(held);
        let original = std::ptr::from_ref(&*item);
        let returned = producer
            .offer_counted(OfferDestination::Partition(partition), item, guard)
            .unwrap_err();
        assert_eq!(std::ptr::from_ref(&*returned), original);
        assert_eq!(count.count(), 0);
        assert!(queue.is_empty());
    }
    assert!(count.close_if_empty());
}

#[test]
fn counted_drains_hold_each_accepted_entry_and_retain_a_stopped_front() {
    let count = ClosableCount::new();
    let (queue, producer, mut consumer) = PartitionedMpscQueue::with_partitions_and_handles(2, 4);
    for (part, item) in [(0, 10), (0, 11), (1, 20), (1, 21)] {
        let entry = Leaving::new(&count);
        assert!(count.enter());
        entry.add(1);
        producer
            .offer_counted(OfferDestination::Partition(part), item, entry)
            .unwrap();
    }

    let guard = Leaving::new(&count);
    let mut delivered = Vec::new();
    let mut record = |item| delivered.push((item, guard.held()));
    assert_eq!(consumer.drain_counted(&guard, &mut record, |_| false, 0), 0);
    assert_eq!(
        consumer.drain_counted(&guard, &mut record, |item| *item == 11, 2),
        2
    );
    assert_eq!(guard.held(), 2);
    assert_eq!(consumer.drain_counted(&guard, record, |_| false, 4), 2);
    assert_eq!(delivered, [(10, 1), (20, 2), (11, 3), (21, 4)]);
    assert!(queue.is_empty());
    assert_eq!(count.count(), 4);
    guard.leave_now();
    assert!(count.close_if_empty());
}

#[test]
fn counted_drains_release_a_panicking_callback_entry_and_keep_the_suffix() {
    let count = ClosableCount::new();
    let (_queue, producer, mut consumer) = PartitionedMpscQueue::with_partitions_and_handles(1, 4);
    for item in [10, 11] {
        let entry = Leaving::new(&count);
        assert!(count.enter());
        entry.add(1);
        producer
            .offer_counted(OfferDestination::Partition(0), item, entry)
            .unwrap();
    }
    let mut seen = None;
    let panic = catch_unwind(AssertUnwindSafe(|| {
        let guard = Leaving::new(&count);
        consumer.drain_counted(
            &guard,
            |item| {
                seen = Some((item, guard.held()));
                panic!("callback");
            },
            |_| false,
            2,
        )
    }));
    assert!(panic.is_err());
    assert_eq!(seen, Some((10, 1)));
    assert_eq!(count.count(), 1);
    assert_eq!(consumer.poll_partition(0), Some(11));
    count.leave(1);
    assert!(count.close_if_empty());
}
