//! Smoke and unwind boundary tests for `SpscQueue`.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its drop records"
)]

use euhedral_data_structures::queues::{SpmcQueue, SpscQueue};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex};

struct Tracked {
    id: u64,
    dropped: Arc<Mutex<Vec<u64>>>,
}

impl Tracked {
    fn new(id: u64, dropped: &Arc<Mutex<Vec<u64>>>) -> Self {
        Self {
            id,
            dropped: Arc::clone(dropped),
        }
    }
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.dropped.lock().unwrap().push(self.id);
    }
}

#[test]
#[should_panic(expected = "capacity must be positive")]
fn a_bounded_queue_needs_room_for_at_least_one_element() {
    SpscQueue::<i32>::bounded(0);
}

#[test]
fn the_last_handle_drops_only_items_still_in_the_queue() {
    let dropped = Arc::new(Mutex::new(Vec::new()));
    let (queue, mut producer, mut consumer) = SpscQueue::bounded_with_handles(2);
    assert!(producer.offer(Tracked::new(0, &dropped)).is_ok());
    assert!(producer.offer(Tracked::new(1, &dropped)).is_ok());
    let taken = consumer.poll().unwrap();
    assert_eq!(taken.id, 0);
    drop(queue);
    drop(producer);
    assert!(dropped.lock().unwrap().is_empty());

    std::thread::spawn(move || drop(consumer)).join().unwrap();

    assert_eq!(*dropped.lock().unwrap(), [1]);
    drop(taken);
    assert_eq!(*dropped.lock().unwrap(), [1, 0]);
}

#[test]
fn the_pool_reuses_its_retired_chunks_at_rest() {
    let (queue, mut producer, mut consumer) = SpscQueue::with_pool_and_handles(4, 2);
    assert_eq!(queue.chunks_allocated(), 0);
    for value in 0..4 {
        producer.offer(value).unwrap();
    }
    assert_eq!(queue.chunks_allocated(), 1);
    for value in 4..9 {
        producer.offer(value).unwrap();
    }
    assert_eq!(queue.chunks_allocated(), 2);
    consumer.clear();
    assert_eq!(queue.pooled_chunks(), 2);

    for value in 9..18 {
        producer.offer(value).unwrap();
    }
    assert_eq!(queue.chunks_allocated(), 2);
    assert_eq!(queue.pooled_chunks(), 0);
    for value in 9..18 {
        assert_eq!(consumer.poll(), Some(value));
    }
}

#[test]
fn elements_come_out_in_order_across_many_chunk_rollovers() {
    let (queue, mut producer, mut consumer) = SpscQueue::with_pool_and_handles(4, 2);
    for value in 0..40u64 {
        producer.offer(value).unwrap();
    }
    let mut received = Vec::new();
    assert_eq!(consumer.drain_all(|v| received.push(v)), 40);
    assert_eq!(received, (0..40).collect::<Vec<_>>());
    assert!(queue.is_empty());
    assert_eq!(consumer.poll(), None);
}

#[test]
fn a_panicking_consumer_still_counts_the_element_it_took() {
    let (queue, mut producer, mut consumer) = SpscQueue::new_with_handles(4);
    for value in 0..10 {
        producer.offer(value).unwrap();
    }

    let mut seen = Vec::new();
    let result = catch_unwind(AssertUnwindSafe(|| {
        consumer.drain_all(|v| {
            if v == 3 {
                panic!("consumer failed");
            }
            seen.push(v);
        })
    }));

    assert!(result.is_err());
    assert_eq!(seen, [0, 1, 2]);
    assert_eq!(consumer.poll(), Some(4));
    assert_eq!(queue.size_long(), 5);
}

#[test]
fn a_panicking_stop_predicate_leaves_the_element_queued() {
    let (_, mut producer, mut consumer) = SpscQueue::new_with_handles(4);
    for value in 0..5 {
        producer.offer(value).unwrap();
    }

    let result = catch_unwind(AssertUnwindSafe(|| {
        consumer.drain_while(
            |_| {},
            |v| {
                if *v == 2 {
                    panic!("predicate failed");
                }
                false
            },
            u64::MAX,
        )
    }));

    assert!(result.is_err());
    assert_eq!(consumer.poll(), Some(2));
}

#[test]
fn repeated_peek_across_growing_link_boundaries_preserves_order_and_drops_once() {
    let (_cap_sink_q, mut full_sink, _cap_sink_c) = SpscQueue::<usize>::bounded_with_handles(1);
    full_sink.offer(999).unwrap();

    {
        let (queue, mut producer, mut consumer) = SpscQueue::<usize>::with_pool_and_handles(4, 2);
        for v in 0..20 {
            producer.offer(v).unwrap();
        }
        for expected in 0..3 {
            assert_eq!(consumer.poll(), Some(expected));
        }
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.drain(|_| panic!("limit 0 must not consume"), 0), 0);
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.poll(), Some(3));
        assert_eq!(consumer.peek(), Some(&4));

        assert_eq!(consumer.poll(), Some(4));
        assert_eq!(consumer.poll(), Some(5));
        assert_eq!(consumer.peek(), Some(&6));
        assert_eq!(consumer.peek(), Some(&6));
        let mut seen_stop = Vec::new();
        assert_eq!(
            consumer.drain_while(
                |_| panic!("stop predicate stops on 6"),
                |x| {
                    seen_stop.push(*x);
                    *x == 6
                },
                4,
            ),
            0
        );
        assert_eq!(seen_stop, [6]);
        assert_eq!(consumer.peek(), Some(&6));
        let mut drained = Vec::new();
        assert_eq!(consumer.drain(|x| drained.push(x), 3), 3);
        assert_eq!(drained, [6, 7, 8]);

        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.drain_to(&mut full_sink, 4), 0);
        assert_eq!(consumer.peek(), Some(&9));
        let mut transferred = Vec::new();
        assert_eq!(consumer.drain_to(&mut transferred, 3), 3);
        assert_eq!(transferred, [9, 10, 11]);

        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        drop(consumer);
        let mut consumer = queue.try_consumer().expect("consumer role re-acquired");
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            consumer.drain(
                |x| {
                    if x == 13 {
                        panic!("unwind mid-drain");
                    }
                },
                3,
            );
        }));
        assert!(panicked.is_err());
        assert_eq!(consumer.peek(), Some(&14));
        assert_eq!(consumer.poll(), Some(14));

        assert_eq!(consumer.peek(), Some(&15));
        assert_eq!(consumer.peek(), Some(&15));
        consumer.clear();
        assert_eq!(consumer.peek(), None);
        assert_eq!(consumer.poll(), None);
    }

    {
        let dropped = Arc::new(Mutex::new(Vec::new()));
        {
            let (_queue, mut producer, mut consumer) =
                SpscQueue::<Tracked>::with_pool_and_handles(4, 2);
            for id in 0..8 {
                assert!(producer.offer(Tracked::new(id, &dropped)).is_ok());
            }
            for expected in 0..3 {
                assert_eq!(consumer.poll().unwrap().id, expected);
            }
            assert_eq!(consumer.peek().unwrap().id, 3);
            assert_eq!(consumer.peek().unwrap().id, 3);
        }
        let mut ids = dropped.lock().unwrap().clone();
        ids.sort_unstable();
        assert_eq!(ids, (0..8).collect::<Vec<_>>());
    }

    {
        let (_queue, mut producer, consumer) = SpmcQueue::<usize>::with_pool_and_handles(4, 2);
        for v in 0..10 {
            producer.offer(v).unwrap();
        }
        for expected in 0..10 {
            assert_eq!(consumer.peek_with::<usize>(|x| *x), Some(expected));
            assert_eq!(consumer.peek_with::<usize>(|x| *x), Some(expected));
            assert_eq!(consumer.poll(), Some(expected));
        }
        assert_eq!(consumer.peek_with::<usize>(|x| *x), None);
    }
}

#[test]
fn the_single_roles_can_be_reacquired_after_their_owner_unwinds() {
    let (queue, producer, consumer) = SpscQueue::bounded_with_handles(1);

    assert!(queue.try_producer().is_none());
    assert!(queue.try_consumer().is_none());
    let owner = std::thread::spawn(move || {
        let (_producer, _consumer) = (producer, consumer);
        panic!("unwind through both handles");
    });
    assert!(owner.join().is_err());

    let mut producer = queue
        .try_producer()
        .expect("producer role returned on unwind");
    let mut consumer = queue
        .try_consumer()
        .expect("consumer role returned on unwind");
    assert_eq!(producer.offer(7), Ok(()));
    assert_eq!(consumer.poll(), Some(7));
}
