#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
use euhedral_data_structures::queues::PlainQueue;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex};

#[test]
fn a_panicking_consumer_still_counts_the_element_it_took() {
    let mut queue = PlainQueue::new(4);
    queue.fill(&mut (0..6).collect());

    let result = catch_unwind(AssertUnwindSafe(|| {
        queue.drain_all(|v| {
            if v == 2 {
                panic!("consumer failed");
            }
        })
    }));

    assert!(result.is_err());
    assert_eq!(queue.poll(), Some(3));
}

#[test]
fn dropping_the_queue_drops_each_remaining_element_once() {
    struct Tracked(u64, Arc<Mutex<Vec<u64>>>);
    impl Drop for Tracked {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(self.0);
        }
    }

    let dropped = Arc::new(Mutex::new(Vec::new()));
    {
        let mut queue = PlainQueue::new(4);
        for id in 0..20 {
            assert!(queue.offer(Tracked(id, Arc::clone(&dropped))).is_ok());
        }
        for _ in 0..7 {
            queue.poll();
        }
    }

    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    assert_eq!(ids, (0..20).collect::<Vec<_>>());
}

#[test]
fn clear_leaves_the_queue_empty_and_reusable_when_a_destructor_unwinds() {
    struct Payload(bool);

    impl Drop for Payload {
        fn drop(&mut self) {
            assert!(!self.0, "payload destructor failed");
        }
    }

    let mut queue = PlainQueue::new(2);
    assert!(queue.offer(Payload(true)).is_ok());
    assert!(queue.offer(Payload(false)).is_ok());

    let result = catch_unwind(AssertUnwindSafe(|| queue.clear()));

    assert!(result.is_err());
    assert!(queue.is_empty());
    assert!(queue.offer(Payload(false)).is_ok());
    assert!(queue.poll().is_some());
}

#[test]
#[should_panic(expected = "capacity must be positive")]
fn a_bounded_queue_rejects_zero_capacity() {
    let _ = PlainQueue::<u32>::bounded(0);
}
