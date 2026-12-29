//! Smoke and unwind tests shared by the two multi-consumer queue variants.

use euhedral_data_structures::queues::{MpmcQueue, Multi, Queue, Role, Single, SpmcQueue};
use std::panic::{AssertUnwindSafe, catch_unwind};

trait Feed {
    fn feed(&self, value: u64);
}

impl<C: Role> Feed for Queue<u64, Single, C> {
    fn feed(&self, value: u64) {
        let Some(mut producer) = self.try_producer() else {
            panic!("feed requires the test queue's producer role");
        };
        producer.offer(value).unwrap();
    }
}

impl<C: Role> Feed for Queue<u64, Multi, C> {
    fn feed(&self, value: u64) {
        self.producer().offer(value).unwrap();
    }
}

#[test]
#[should_panic(expected = "max consume batch must be positive")]
fn a_zero_batch_is_rejected() {
    MpmcQueue::<u64>::new(4).with_max_consume_batch(0);
}

macro_rules! multi_consumer_tests {
    ($module:ident, $queue:ident) => {
        mod $module {
            use super::*;

            fn filled(chunk_size: usize, count: u64) -> $queue<u64> {
                let queue = $queue::new(chunk_size);
                for value in 0..count {
                    queue.feed(value);
                }
                queue
            }

            #[test]
            fn poll_returns_elements_in_order_and_none_when_empty() {
                let queue = filled(4, 20);
                let consumer = queue.consumer();

                for value in 0..20 {
                    assert_eq!(consumer.poll(), Some(value));
                }
                assert_eq!(consumer.poll(), None);
            }

            #[test]
            fn a_panicking_callback_releases_the_lock_and_keeps_the_queue_consistent() {
                let queue = filled(4, 10);
                let consumer = queue.consumer();

                let result = catch_unwind(AssertUnwindSafe(|| {
                    consumer.drain_all(|v| {
                        if v == 3 {
                            panic!("callback failed");
                        }
                    })
                }));

                assert!(result.is_err());
                assert_eq!(
                    consumer.poll(),
                    Some(4),
                    "the lock is free and element 3 is gone, not duplicated"
                );
                assert_eq!(queue.size_long(), 5);
            }
        }
    };
}

multi_consumer_tests!(spmc, SpmcQueue);
multi_consumer_tests!(mpmc, MpmcQueue);
