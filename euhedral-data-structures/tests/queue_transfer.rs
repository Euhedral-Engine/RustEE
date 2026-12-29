//! Transfer smoke and unwind-recovery tests for queue sinks.

use euhedral_data_structures::queues::{MpmcQueue, Sink, SpscQueue};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

#[test]
fn a_transfer_moves_elements_in_order_up_to_the_limit() {
    let (source, mut producer, mut consumer) = SpscQueue::new_with_handles(4);
    for value in 0..10 {
        producer.offer(value).unwrap();
    }
    let mut sink = Vec::new();

    let mut inspected = Vec::new();
    let moved = consumer.drain_to_inspect(&mut sink, |item| inspected.push(*item), 4);
    assert_eq!(moved, 4);
    assert_eq!(inspected, [0, 1, 2, 3]);

    assert_eq!(sink, [0, 1, 2, 3]);
    assert_eq!(source.size_long(), 6);
    assert_eq!(consumer.poll(), Some(4));
}

#[test]
fn a_bounded_drain_publishes_room_after_the_callback_returns() {
    macro_rules! check {
        ($queue:ident) => {{
            let (_, producer, consumer) = &mut $queue::bounded_with_handles(1);
            let original = Arc::new(0);
            producer.offer(Arc::clone(&original)).unwrap();
            let first = Arc::new(1);
            let second = Arc::new(2);
            let mut items = vec![Arc::clone(&first), Arc::clone(&second)];

            let drained = consumer.drain(
                |item| {
                    let returned = producer.offer(item).unwrap_err();
                    assert!(Arc::ptr_eq(&returned, &original));
                    assert_eq!(producer.fill(&mut items), 0);
                },
                1,
            );

            assert_eq!(drained, 1);
            assert_eq!(items.len(), 2);
            assert!(Arc::ptr_eq(&items[0], &first));
            assert!(Arc::ptr_eq(&items[1], &second));
            assert_eq!(producer.fill(&mut items), 1);
            assert!(Arc::ptr_eq(&consumer.poll().unwrap(), &first));
            assert_eq!(items.len(), 1);
            assert!(Arc::ptr_eq(&items[0], &second));
        }};
    }

    check!(SpscQueue);
    check!(MpmcQueue);
}

#[test]
fn another_consumer_can_poll_after_a_callback_panics() {
    let (queue, producer, consumer) = MpmcQueue::new_with_handles(2);
    let peer = queue.consumer();
    producer.offer(7).unwrap();
    producer.offer(8).unwrap();

    let peek = catch_unwind(AssertUnwindSafe(|| {
        consumer.peek_with(|item| {
            assert_eq!(*item, 7);
            assert_eq!(peer.poll(), None);
            panic!("peek callback failed");
        });
    }));
    assert_eq!(
        peek.unwrap_err().downcast_ref::<&str>(),
        Some(&"peek callback failed")
    );
    assert_eq!(peer.peek_with(|item| *item), Some(7));

    let drain = catch_unwind(AssertUnwindSafe(|| {
        consumer.drain(
            |item| {
                assert_eq!(item, 7);
                assert_eq!(peer.poll(), None);
                panic!("drain callback failed");
            },
            1,
        );
    }));
    assert_eq!(
        drain.unwrap_err().downcast_ref::<&str>(),
        Some(&"drain callback failed")
    );
    assert_eq!(peer.poll(), Some(8));
    assert_eq!(peer.poll(), None);
}

#[test]
fn a_sink_that_panics_leaves_the_source_consistent() {
    struct Exploding(u64);
    impl Sink<u64> for Exploding {
        fn push(&mut self, item: u64) -> Result<(), u64> {
            if item == self.0 {
                panic!("sink failed");
            }
            Ok(())
        }
    }

    let (source, mut producer, mut consumer) = SpscQueue::new_with_handles(4);
    for value in 0..6 {
        producer.offer(value).unwrap();
    }

    let result = catch_unwind(AssertUnwindSafe(|| {
        consumer.drain_to(&mut Exploding(2), u64::MAX)
    }));

    assert!(result.is_err());
    assert_eq!(consumer.poll(), Some(3));
    assert_eq!(source.size_long(), 2);
}
