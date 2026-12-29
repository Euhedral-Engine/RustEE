//! Transfer smoke and unwind-recovery tests for queue sinks.

use euhedral_data_structures::queues::{MpmcQueue, Sink, SpscQueue};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

#[test]
fn an_inspector_sees_the_refused_front_once_after_the_chunk_changes() {
    let (source, mut producer, mut consumer) = SpscQueue::new_with_handles(4);
    for value in 0..10 {
        producer.offer(value).unwrap();
    }
    let (_, mut sink, mut receiver) = SpscQueue::bounded_with_handles(3);
    let mut inspected = Vec::new();

    let moved = consumer.drain_to_inspect(
        &mut sink,
        |item| inspected.push((*item, source.size_long())),
        4,
    );

    assert_eq!(moved, 3);
    assert_eq!(inspected, [(0, 10), (1, 10), (2, 10), (3, 7)]);
    assert_eq!(source.size_long(), 7);
    assert_eq!(consumer.peek(), Some(&3));
    assert_eq!(receiver.poll(), Some(0));
    assert_eq!(receiver.poll(), Some(1));
    assert_eq!(receiver.poll(), Some(2));
    assert_eq!(receiver.poll(), None);

    let mut next = Vec::new();
    assert_eq!(consumer.drain_to(&mut next, 4), 4);
    assert_eq!(next, [3, 4, 5, 6]);
    assert_eq!(consumer.poll(), Some(7));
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
