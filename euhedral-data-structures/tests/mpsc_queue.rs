//! Smoke and growing-LINK peek/drop boundary tests for `MpscQueue`.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its drop records"
)]

use euhedral_data_structures::queues::{MpmcQueue, MpscQueue};
use std::sync::{Arc, Mutex};

#[test]
fn a_single_thread_gets_fifo_order_across_chunk_rollovers() {
    let (queue, producer, mut consumer) = MpscQueue::new_with_handles(4);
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
fn repeated_peek_across_growing_link_boundaries_preserves_order_and_drops_once() {
    struct Tracked(usize, Arc<Mutex<Vec<usize>>>);
    impl Drop for Tracked {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(self.0);
        }
    }

    let (_full_q, full_sink_prod, _full_c) = MpscQueue::<usize>::bounded_with_handles(1);
    full_sink_prod.offer(999).unwrap();
    let mut full_sink = full_sink_prod.clone();

    {
        let (queue, producer, mut consumer) = MpscQueue::<usize>::with_pool_and_handles(4, 2);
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
        assert_eq!(consumer.poll(), Some(4));
        assert_eq!(consumer.poll(), Some(5));

        assert_eq!(consumer.peek(), Some(&6));
        assert_eq!(consumer.peek(), Some(&6));
        assert_eq!(
            consumer.drain_while(|_| panic!("stop on 6"), |x| *x == 6, 4),
            0
        );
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
        let mut consumer = queue.try_consumer().expect("mpsc consumer re-acquired");
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.poll(), Some(12));
        assert_eq!(consumer.poll(), Some(13));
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
            let (_queue, producer, mut consumer) =
                MpscQueue::<Tracked>::with_pool_and_handles(4, 2);
            for id in 0..8 {
                assert!(producer.offer(Tracked(id, Arc::clone(&dropped))).is_ok());
            }
            for expected in 0..3 {
                assert_eq!(consumer.poll().unwrap().0, expected);
            }
            assert_eq!(consumer.peek().unwrap().0, 3);
            assert_eq!(consumer.peek().unwrap().0, 3);
        }
        let mut ids = dropped.lock().unwrap().clone();
        ids.sort_unstable();
        assert_eq!(ids, (0..8).collect::<Vec<_>>());
    }

    {
        let (_q, prod, cons) = MpmcQueue::<usize>::with_pool_and_handles(4, 2);
        for v in 0..10 {
            prod.offer(v).unwrap();
        }
        for expected in 0..10 {
            assert_eq!(cons.peek_with::<usize>(|x| *x), Some(expected));
            assert_eq!(cons.peek_with::<usize>(|x| *x), Some(expected));
            assert_eq!(cons.poll(), Some(expected));
        }
        assert_eq!(cons.peek_with::<usize>(|x| *x), None);
    }
}
