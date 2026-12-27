#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test fixtures: the test thread runs peer threads and waits on them and locks its records"
)]
use euhedral_data_structures::queues::{Consumer, Producer, Single, SpmcQueue, SpscQueue};
use std::hint;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// Records its id when dropped, so tests can prove every element is dropped exactly once.
struct Tracked {
    id: usize,
    dropped: Arc<Mutex<Vec<usize>>>,
}

impl Tracked {
    fn new(id: usize, dropped: &Arc<Mutex<Vec<usize>>>) -> Self {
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

/// Records the thread that runs each pending item destructor.
struct CleanupItem {
    id: usize,
    dropped: Arc<Mutex<Vec<(usize, thread::ThreadId)>>>,
}

impl Drop for CleanupItem {
    fn drop(&mut self) {
        self.dropped
            .lock()
            .unwrap()
            .push((self.id, thread::current().id()));
    }
}

#[test]
fn the_last_owner_drops_only_pending_items_on_its_own_thread() {
    let dropped = Arc::new(Mutex::new(Vec::new()));
    let (queue, mut producer, mut consumer) = SpscQueue::<CleanupItem>::bounded_with_handles(5);
    let producer_record = Arc::clone(&dropped);
    thread::spawn(move || {
        for id in 0..3 {
            assert!(
                producer
                    .offer(CleanupItem {
                        id,
                        dropped: Arc::clone(&producer_record)
                    })
                    .is_ok()
            );
        }
    })
    .join()
    .expect("the producer publishes before returning its handle");
    assert!(dropped.lock().unwrap().is_empty());

    let consumer_thread = thread::spawn(move || {
        let item = consumer.poll().expect("the first item was published");
        assert_eq!(item.id, 0);
        drop(item);
        thread::current().id()
    })
    .join()
    .expect("the consumer takes one item before returning its handle");
    assert_eq!(*dropped.lock().unwrap(), [(0, consumer_thread)]);

    let final_thread = thread::spawn(move || {
        drop(queue);
        thread::current().id()
    })
    .join()
    .expect("the final queue owner runs cleanup");
    assert_ne!(consumer_thread, final_thread);
    let mut observed = dropped.lock().unwrap().clone();
    observed.sort_unstable_by_key(|entry| entry.0);
    assert_eq!(
        observed,
        [(0, consumer_thread), (1, final_thread), (2, final_thread)]
    );
}

#[test]
fn the_last_concurrent_owner_drops_each_pending_item_once() {
    struct CleanupHandoffItem<'a> {
        id: usize,
        dropped: &'a [AtomicUsize; 3],
    }

    impl Drop for CleanupHandoffItem<'_> {
        fn drop(&mut self) {
            self.dropped[self.id].fetch_add(1, Ordering::Relaxed);
        }
    }

    let dropped = [const { AtomicUsize::new(0) }; 3];
    let counts = &dropped;
    let (queue, mut producer, mut consumer) = SpscQueue::bounded_with_handles(5);
    let consumed = thread::scope(|scope| {
        let producer_thread = scope.spawn(move || {
            for id in 0..counts.len() {
                assert!(
                    producer
                        .offer(CleanupHandoffItem {
                            id,
                            dropped: counts
                        })
                        .is_ok()
                );
            }
        });
        let consumer_thread = scope.spawn(move || {
            let limit = deadline();
            loop {
                if let Some(item) = consumer.poll() {
                    return item;
                }
                assert!(
                    Instant::now() < limit,
                    "the consumer did not receive the first item"
                );
                thread::yield_now();
            }
        });
        let queue_thread = scope.spawn(move || drop(queue));

        // All owners are already running. Joining them only orders the final assertions.
        producer_thread
            .join()
            .expect("the producer publishes three items");
        let item = consumer_thread
            .join()
            .expect("the consumer takes the first item");
        queue_thread.join().expect("the queue owner returns");
        item
    });

    assert_eq!(consumed.id, 0);
    assert_eq!(
        dropped
            .each_ref()
            .map(|count| count.load(Ordering::Relaxed)),
        [0, 1, 1]
    );
    drop(consumed);
    assert_eq!(
        dropped
            .each_ref()
            .map(|count| count.load(Ordering::Relaxed)),
        [1, 1, 1]
    );
}

fn deadline() -> Instant {
    Instant::now() + Duration::from_secs(if cfg!(miri) { 600 } else { 10 })
}

fn pause() {
    if cfg!(miri) {
        thread::yield_now();
    } else {
        hint::spin_loop();
    }
}

#[test]
fn a_new_queue_is_empty_unbounded_and_unpooled() {
    let queue = SpscQueue::<i32>::new(4);

    assert!(queue.is_empty());
    assert_eq!(queue.size_long(), 0);
    assert_eq!(queue.capacity(), u64::MAX);
    assert_eq!(queue.max_pooled_chunks(), 0);
}

#[test]
fn poll_and_peek_on_an_empty_queue_return_none() {
    let (_, _, mut consumer) = SpscQueue::<i32>::new_with_handles(4);

    assert_eq!(consumer.poll(), None);
    assert_eq!(consumer.peek(), None);
}

#[test]
fn elements_come_out_in_order_across_many_chunk_rollovers() {
    let count = if cfg!(miri) { 20 } else { 100 };
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    for value in 0..count {
        assert_eq!(producer.offer(value), Ok(()));
    }
    assert_eq!(queue.size_long(), count as u64);
    for value in 0..count {
        assert_eq!(consumer.poll(), Some(value));
    }
    assert_eq!(consumer.poll(), None);
    assert!(queue.is_empty());
}

#[test]
fn stalled_consumers_get_fifo_delivery_and_the_producer_reuses_room_after_entry() {
    const BURST: u64 = 384;
    for pool_limit in [0, 1] {
        let (queue, mut producer, mut consumer) = SpscQueue::with_pool_and_handles(4, pool_limit);
        for round in 0..3 {
            let start = round * 2 * BURST;
            let mut batch: Vec<_> = (start..start + BURST - 1).collect();
            assert_eq!(producer.fill(&mut batch), BURST as usize - 1);
            assert!(batch.is_empty());
            drop(producer);
            producer = queue.try_producer().expect("producer role released");
            assert_eq!(producer.offer(start + BURST - 1), Ok(()));

            let mut received = Vec::new();
            let count = if round == 1 {
                consumer.drain_all(|item| received.push(item))
            } else {
                consumer.drain_to(&mut received, u64::MAX)
            };
            let first_mismatch = received
                .iter()
                .zip(start..start + BURST)
                .find(|(actual, expected)| **actual != *expected);
            assert_eq!(
                first_mismatch, None,
                "first out-of-order pair (actual, expected)"
            );
            assert_eq!(count, BURST);

            let allocations = queue.chunks_allocated();
            for item in start + BURST..start + 2 * BURST {
                assert_eq!(producer.offer(item), Ok(()));
                assert_eq!(consumer.poll(), Some(item));
            }
            assert_eq!(queue.chunks_allocated(), allocations);
            assert_eq!(consumer.poll(), None);
        }
    }
}

#[test]
fn order_holds_when_offers_and_polls_interleave() {
    let count = if cfg!(miri) { 40 } else { 500 };
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(2);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    let mut next_out = 0;

    for value in 0..count {
        producer.offer(value).unwrap();
        if value % 3 == 2 {
            assert_eq!(consumer.poll(), Some(next_out));
            next_out += 1;
        }
    }
    while let Some(value) = consumer.poll() {
        assert_eq!(value, next_out);
        next_out += 1;
    }
    assert_eq!(next_out, count);
}

#[test]
fn peek_leaves_the_element_queued_even_across_a_chunk_boundary() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(2);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    for value in 0..10 {
        producer.offer(value).unwrap();
    }

    for expected in 0..10 {
        assert_eq!(consumer.peek(), Some(&expected));
        assert_eq!(consumer.peek(), Some(&expected));
        assert_eq!(consumer.poll(), Some(expected));
    }
    assert_eq!(consumer.peek(), None);
}

#[test]
fn size_tracks_offers_and_polls() {
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    assert!(producer.is_empty());
    for value in 0..7 {
        producer.offer(value).unwrap();
        assert_eq!(queue.size_long(), value as u64 + 1);
    }
    consumer.poll();
    consumer.poll();
    assert_eq!(queue.size_long(), 5);
    assert_eq!(producer.size_long(), 5);
    assert_eq!(consumer.size_long(), 5);
    assert!(!consumer.is_empty());
    assert!(!producer.is_empty());
    for expected in 2..7 {
        assert_eq!(consumer.poll(), Some(expected));
    }
    assert!(producer.is_empty());
}

#[test]
fn a_bounded_queue_holds_exactly_its_capacity() {
    let capacities: &[usize] = if cfg!(miri) {
        &[1, 2, 3, 4, 5, 7, 8, 9, 16]
    } else {
        &[1, 2, 3, 4, 5, 7, 8, 9, 100]
    };
    for &capacity in capacities {
        let (queue, mut producer, consumer) = SpscQueue::bounded_with_handles(capacity);

        assert_eq!(queue.capacity(), capacity as u64);
        assert_eq!(producer.capacity(), capacity as u64);
        assert_eq!(consumer.capacity(), capacity as u64);
        drop(consumer);
        for value in 0..capacity {
            assert_eq!(producer.offer(value), Ok(()), "capacity {capacity}");
        }
        assert_eq!(
            producer.offer(usize::MAX),
            Err(usize::MAX),
            "capacity {capacity}"
        );
        assert_eq!(queue.chunks_allocated(), 0);
        assert_eq!(queue.size_long(), capacity as u64);
    }
}

#[test]
fn a_bounded_queue_recovers_room_after_polls_and_wraps_its_ring() {
    let rounds = if cfg!(miri) { 20 } else { 200 };
    let (queue, queue_producer, queue_consumer) = SpscQueue::bounded_with_handles(3);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    let mut next_in = 0;
    let mut next_out = 0;

    for _ in 0..rounds {
        while producer.offer(next_in).is_ok() {
            next_in += 1;
        }
        assert_eq!(queue.size_long(), 3);
        assert_eq!(consumer.poll(), Some(next_out));
        next_out += 1;
        assert_eq!(consumer.poll(), Some(next_out));
        next_out += 1;
    }
    while let Some(value) = consumer.poll() {
        assert_eq!(value, next_out);
        next_out += 1;
    }
    assert_eq!(next_out, next_in);
}

#[test]
fn a_rejected_offer_hands_the_element_back() {
    let (_, mut producer, _) = SpscQueue::bounded_with_handles(1);
    producer.offer(String::from("kept")).unwrap();

    assert_eq!(
        producer.offer(String::from("rejected")),
        Err(String::from("rejected"))
    );
}

#[test]
fn a_reacquired_bounded_producer_can_retry_the_original_item_after_a_poll() {
    let (queue, mut producer, mut consumer) = SpscQueue::bounded_with_handles(1);
    producer.offer(Box::new(1)).unwrap();
    let item = Box::new(2);
    let original = std::ptr::from_ref(item.as_ref());
    let rejected = producer.offer(item).unwrap_err();
    assert_eq!(std::ptr::from_ref(rejected.as_ref()), original);

    drop(producer);
    assert_eq!(consumer.poll().as_deref(), Some(&1));
    let mut producer = queue.try_producer().unwrap();
    producer.offer(rejected).unwrap();

    let received = consumer.poll().unwrap();
    assert_eq!(*received, 2);
    assert_eq!(std::ptr::from_ref(received.as_ref()), original);
    assert!(consumer.poll().is_none());
}

#[test]
#[should_panic(expected = "capacity must be positive")]
fn a_bounded_queue_needs_room_for_at_least_one_element() {
    SpscQueue::<i32>::bounded(0);
}

#[test]
fn drain_hands_over_up_to_the_limit_in_order() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    for value in 0..10 {
        producer.offer(value).unwrap();
    }

    let mut seen = Vec::new();
    assert_eq!(consumer.drain(|v| seen.push(v), 4), 4);
    assert_eq!(seen, [0, 1, 2, 3]);
    assert_eq!(consumer.drain(|v| seen.push(v), 0), 0);
    assert_eq!(seen.len(), 4);
    assert_eq!(consumer.drain_all(|v| seen.push(v)), 6);
    assert_eq!(seen, (0..10).collect::<Vec<_>>());
    assert_eq!(consumer.drain_all(|v| seen.push(v)), 0);
}

#[test]
fn drain_while_stops_before_the_first_match_and_leaves_it_queued() {
    // Port of the upstream SingleConsumerDrainTest: stop predicates across chunk rollover and reuse.
    let (generations, total, stop_at, step) = if cfg!(miri) {
        (2, 30, 10, 5)
    } else {
        (3, 100, 25, 10)
    };
    let rest = total - stop_at - step;
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    for _generation in 0..generations {
        for value in 0..total {
            producer.offer(value).unwrap();
        }
        let mut drained = Vec::new();
        assert_eq!(
            consumer.drain_while(|v| drained.push(v), |v| *v == stop_at, total as u64),
            stop_at as u64
        );
        assert_eq!(consumer.peek(), Some(&stop_at));
        assert_eq!(
            consumer.drain_while(|v| drained.push(v), |v| *v < 0, step as u64),
            step as u64
        );
        assert_eq!(
            consumer.drain_while(|v| drained.push(v), |v| *v < 0, total as u64),
            rest as u64
        );
        assert_eq!(drained, (0..total).collect::<Vec<_>>());
        assert_eq!(consumer.poll(), None);
    }
}

#[test]
fn the_stop_predicate_only_ever_sees_queued_elements() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(2);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    for value in 0..60 {
        producer.offer(value).unwrap();
    }

    let mut inspected = Vec::new();
    let drained = consumer.drain_while(
        |_| {},
        |v| {
            inspected.push(*v);
            *v == 25
        },
        u64::MAX,
    );

    assert_eq!(drained, 25);
    assert_eq!(inspected, (0..=25).collect::<Vec<_>>());
}

#[test]
fn a_panicking_consumer_still_counts_the_element_it_took() {
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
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
    // Upstream cleared the slot but never advanced the head, leaving a hole at element 3.
    assert_eq!(consumer.poll(), Some(4));
    assert_eq!(queue.size_long(), 5);
}

#[test]
fn a_panicking_stop_predicate_leaves_the_element_queued() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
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
fn clear_removes_everything_and_the_queue_stays_usable() {
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    for value in 0..50 {
        producer.offer(value).unwrap();
    }

    consumer.clear();

    assert!(queue.is_empty());
    assert_eq!(consumer.poll(), None);
    producer.offer(7).unwrap();
    assert_eq!(consumer.poll(), Some(7));
}

#[test]
fn fill_moves_every_element_of_an_unbounded_queue_in_order() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    let mut items: Vec<i32> = (0..50).collect();

    assert_eq!(producer.fill(&mut items), 50);

    assert!(items.is_empty());
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..50).collect::<Vec<_>>());
}

#[test]
fn fill_into_a_bounded_queue_leaves_the_rest_with_the_caller() {
    let (_, queue_producer, queue_consumer) = SpscQueue::bounded_with_handles(3);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    let mut items = vec![1, 2, 3, 4, 5];

    assert_eq!(producer.fill(&mut items), 3);
    assert_eq!(items, [4, 5]);
    assert_eq!(producer.fill(&mut items), 0, "the queue is full");
    assert_eq!(items, [4, 5]);

    assert_eq!(consumer.poll(), Some(1));
    assert_eq!(producer.fill(&mut items), 1);
    assert_eq!(items, [5]);
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, [2, 3, 4]);
}

#[test]
fn fill_of_nothing_inserts_nothing() {
    let (queue, mut producer, _) = SpscQueue::<i32>::new_with_handles(4);

    assert_eq!(producer.fill(&mut Vec::new()), 0);
    assert!(queue.is_empty());
}

#[test]
fn fill_and_offer_interleave_in_order() {
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(2);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    producer.offer(0).unwrap();
    producer.fill(&mut vec![1, 2, 3, 4, 5]);
    producer.offer(6).unwrap();
    producer.fill(&mut vec![7, 8]);

    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..9).collect::<Vec<_>>());
}

#[test]
fn retired_chunks_are_reused_instead_of_reallocated() {
    let (queue, queue_producer, queue_consumer) = SpscQueue::with_pool_and_handles(4, 8);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    for value in 0..24 {
        producer.offer(value).unwrap();
    }
    let allocated_in_the_first_round = queue.chunks_allocated();
    assert!(allocated_in_the_first_round > 0);
    consumer.clear();
    assert!(
        queue.pooled_chunks() > 0,
        "drained chunks go back to the pool"
    );

    for value in 0..24 {
        producer.offer(value).unwrap();
    }

    assert_eq!(queue.chunks_allocated(), allocated_in_the_first_round);
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..24).collect::<Vec<_>>());
}

#[test]
fn without_a_pool_every_growth_allocates() {
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    for round in 1..=3 {
        for value in 0..24 {
            producer.offer(value).unwrap();
        }
        consumer.clear();
        assert_eq!(queue.pooled_chunks(), 0);
        assert!(queue.chunks_allocated() >= round * 7, "round {round}");
    }
}

#[test]
fn the_pool_never_holds_more_than_its_maximum() {
    let count = if cfg!(miri) { 20 } else { 100 };
    let (queue, queue_producer, queue_consumer) = SpscQueue::with_pool_and_handles(4, 2);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    assert_eq!(queue.max_pooled_chunks(), 2);

    for value in 0..count {
        producer.offer(value).unwrap();
    }
    consumer.clear();

    assert_eq!(queue.pooled_chunks(), 2);
}

#[test]
fn reused_chunks_do_not_replay_old_payloads() {
    // Port of the upstream retiredChunkIsActuallyReused test: after reuse the new payloads, and only
    // those, come out in order.
    let (queue, queue_producer, queue_consumer) = SpscQueue::with_pool_and_handles(4, 8);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    for generation in 0..5 {
        let payloads: Vec<String> = (0..20).map(|i| format!("g{generation}-{i}")).collect();
        for payload in &payloads {
            producer.offer(payload.clone()).unwrap();
        }
        let mut received = Vec::new();
        assert_eq!(consumer.drain_all(|p| received.push(p)), 20);
        assert_eq!(received, payloads);
        assert_eq!(consumer.poll(), None);
        assert!(queue.is_empty());
    }
}

#[test]
fn dropping_the_queue_drops_each_remaining_element_exactly_once() {
    let dropped = Arc::new(Mutex::new(Vec::new()));
    {
        let (_, queue_producer, queue_consumer) = SpscQueue::with_pool_and_handles(4, 3);
        let (mut producer, mut consumer) = (queue_producer, queue_consumer);
        for id in 0..30 {
            producer.offer(Tracked::new(id, &dropped)).ok().unwrap();
        }
        for _ in 0..12 {
            consumer.poll();
        }
        assert_eq!(dropped.lock().unwrap().len(), 12);
    }

    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    assert_eq!(ids, (0..30).collect::<Vec<_>>());
}

#[test]
fn elements_outlive_the_queue_value_while_a_handle_remains() {
    let dropped = Arc::new(Mutex::new(Vec::new()));
    let (queue, mut producer, _) = SpscQueue::new_with_handles(4);
    producer.offer(Tracked::new(1, &dropped)).ok().unwrap();

    drop(queue);
    assert!(dropped.lock().unwrap().is_empty());
    drop(producer);

    assert_eq!(*dropped.lock().unwrap(), [1]);
}

#[test]
fn a_rejected_element_is_dropped_by_the_caller_not_the_queue() {
    let dropped = Arc::new(Mutex::new(Vec::new()));
    let (_, mut producer, _) = SpscQueue::bounded_with_handles(1);
    producer.offer(Tracked::new(0, &dropped)).ok().unwrap();

    let rejected = producer.offer(Tracked::new(1, &dropped)).err().unwrap();
    assert!(dropped.lock().unwrap().is_empty());
    assert_eq!(rejected.id, 1);
    drop(rejected);

    assert_eq!(*dropped.lock().unwrap(), [1]);
}

#[test]
fn a_second_producer_handle_is_refused_while_the_first_lives() {
    let (queue, _first, _) = SpscQueue::<i32>::new_with_handles(4);
    assert!(queue.try_producer().is_none());
}

#[test]
fn a_second_consumer_handle_is_refused_while_the_first_lives() {
    let (queue, _, _first) = SpscQueue::<i32>::new_with_handles(4);
    assert!(queue.try_consumer().is_none());
}

#[test]
fn a_queue_created_without_handles_starts_with_both_roles_free() {
    for queue in [SpscQueue::new(4), SpscQueue::bounded(1)] {
        let mut producer = queue
            .try_producer()
            .expect("initial producer role must be free");
        let mut consumer = queue
            .try_consumer()
            .expect("initial consumer role must be free");
        assert!(queue.try_producer().is_none());
        assert!(queue.try_consumer().is_none());
        assert_eq!(producer.capacity(), queue.capacity());
        assert_eq!(consumer.capacity(), queue.capacity());
        producer.offer(1).unwrap();
        assert_eq!(consumer.poll(), Some(1));
    }
}

#[test]
fn a_role_can_be_taken_again_after_its_handle_is_dropped() {
    let (queue, mut producer, mut consumer) = SpscQueue::bounded_with_handles(2);
    producer.offer(1).unwrap();
    producer.offer(2).unwrap();
    assert_eq!(consumer.peek(), Some(&1));

    thread::scope(|scope| {
        let queue = &queue;
        scope
            .spawn(move || {
                assert!(queue.try_producer().is_none());
                assert!(queue.try_consumer().is_none());
                assert_eq!(consumer.poll(), Some(1));
                assert_eq!(producer.offer(3), Ok(()));
                drop(consumer);
                drop(producer);
            })
            .join()
            .unwrap();
    });

    let mut producer = queue
        .try_producer()
        .expect("the producer role must be available");
    let mut consumer = queue
        .try_consumer()
        .expect("the consumer role must be available");
    assert!(queue.try_producer().is_none());
    assert!(queue.try_consumer().is_none());
    assert_eq!(producer.offer(4), Err(4));
    assert_eq!(consumer.poll(), Some(2));
    assert_eq!(producer.offer(4), Ok(()));
    assert_eq!(consumer.poll(), Some(3));
    assert_eq!(consumer.poll(), Some(4));
    assert_eq!(consumer.poll(), None);
}

#[test]
fn repeated_peek_across_growing_link_boundaries_preserves_order_and_drops_once() {
    // Exercise single-consumer cached slot index and immediate LINK crossing on growing SPSC
    // across repeated peek(), poll(), drain() with limit 0 and > 0, drain_while(), drain_to()
    // with sink refusal + acceptance, consumer drop + try_consumer() re-checkout, callback
    // unwind recovery, clear(), and queue drop after crossing LINK.
    let (_cap_sink_q, mut full_sink, _cap_sink_c) = SpscQueue::<usize>::bounded_with_handles(1);
    full_sink.offer(999).unwrap();

    // 1. Tagged growing SPSC: poll / drain / drain_while / drain_to / re-checkout / clear
    {
        let (queue, mut producer, mut consumer) = SpscQueue::<usize>::with_pool_and_handles(4, 2);
        for v in 0..20 {
            producer.offer(v).unwrap();
        }
        // Advance to slot 3 (first LINK boundary) and peek repeatedly.
        for expected in 0..3 {
            assert_eq!(consumer.poll(), Some(expected));
        }
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.peek(), Some(&3));
        // limit == 0 drain must keep the front intact.
        assert_eq!(consumer.drain(|_| panic!("limit 0 must not consume"), 0), 0);
        assert_eq!(consumer.peek(), Some(&3));
        // poll() consumes item 3 and advances the cached slot index to item 4.
        assert_eq!(consumer.poll(), Some(3));
        assert_eq!(consumer.peek(), Some(&4));

        // Advance to second LINK boundary (slot 6), peek repeatedly, then drain_while stopping early.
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

        // Third LINK boundary (slot 9): repeated peek, drain_to into full sink (refusal), then Vec sink.
        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.drain_to(&mut full_sink, 4), 0);
        assert_eq!(consumer.peek(), Some(&9));
        let mut transferred = Vec::new();
        assert_eq!(consumer.drain_to(&mut transferred, 3), 3);
        assert_eq!(transferred, [9, 10, 11]);

        // Fourth LINK boundary (slot 12): repeated peek, drop handle, re-checkout.
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        drop(consumer);
        let mut consumer = queue.try_consumer().expect("consumer role re-acquired");
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        // Callback panic mid-drain invalidates cached index so the next peek reloads head.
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

        // Fifth LINK boundary (slot 15): repeated peek then clear().
        assert_eq!(consumer.peek(), Some(&15));
        assert_eq!(consumer.peek(), Some(&15));
        consumer.clear();
        assert_eq!(consumer.peek(), None);
        assert_eq!(consumer.poll(), None);
    }

    // 2. Tagged growing SPSC: drop after crossing LINK drops every remaining item once.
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

    // 3. Growing SpmcQueue peek_with across LINK boundaries.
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
    let unwound = catch_unwind(AssertUnwindSafe(move || {
        let (_producer, _consumer) = (producer, consumer);
        panic!("unwind through both handles");
    }));
    assert!(unwound.is_err());

    let mut producer = queue
        .try_producer()
        .expect("producer role returned on unwind");
    let mut consumer = queue
        .try_consumer()
        .expect("consumer role returned on unwind");
    assert_eq!(producer.offer(7), Ok(()));
    assert_eq!(consumer.poll(), Some(7));
}

#[test]
fn the_producer_and_consumer_roles_are_independent() {
    let (queue, producer, consumer) = SpscQueue::<i32>::new_with_handles(4);

    drop(producer);
    let mut producer = queue
        .try_producer()
        .expect("the producer role must be available");
    assert!(queue.try_consumer().is_none());

    drop(consumer);
    let mut consumer = queue
        .try_consumer()
        .expect("the consumer role must be available");
    assert!(queue.try_producer().is_none());
    producer.offer(1).unwrap();
    assert_eq!(consumer.poll(), Some(1));
}

#[test]
fn handles_can_be_sent_to_other_threads() {
    fn assert_send<T: Send>() {}
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send::<Producer<String, Single>>();
    assert_send::<Consumer<String, Single>>();
    assert_send_sync::<SpscQueue<String>>();
}

#[test]
fn a_producer_thread_and_a_consumer_thread_keep_order() {
    let (count, chunk_size) = if cfg!(miri) {
        (60_u64, 8)
    } else {
        (200_000_u64, 64)
    };
    let (queue, queue_producer, queue_consumer) = SpscQueue::new_with_handles(chunk_size);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    thread::scope(|scope| {
        scope.spawn(move || {
            for value in 0..count {
                producer.offer(value).unwrap();
            }
        });
        scope.spawn(move || {
            let limit = deadline();
            let mut expected = 0;
            while expected < count {
                match consumer.poll() {
                    Some(value) => {
                        assert_eq!(value, expected);
                        expected += 1;
                    }
                    None => {
                        assert!(Instant::now() < limit, "consumer timed out at {expected}");
                        pause();
                    }
                }
            }
        });
    });

    assert!(queue.is_empty());
}

#[test]
fn a_pooled_queue_keeps_order_under_concurrent_reuse() {
    let count = if cfg!(miri) { 60_u64 } else { 200_000_u64 };
    let (_, queue_producer, queue_consumer) = SpscQueue::with_pool_and_handles(4, 4);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    thread::scope(|scope| {
        scope.spawn(move || {
            for value in 0..count {
                producer.offer(value).unwrap();
            }
        });
        scope.spawn(move || {
            let limit = deadline();
            let mut expected = 0;
            while expected < count {
                let drained = consumer.drain(
                    |value| {
                        assert_eq!(value, expected);
                        expected += 1;
                    },
                    16,
                );
                if drained == 0 {
                    assert!(Instant::now() < limit, "consumer timed out at {expected}");
                    pause();
                }
            }
        });
    });
}

#[test]
fn heap_data_written_before_offer_is_visible_after_poll() {
    struct Payload {
        id: u64,
        data: Vec<u64>,
        boxed: Box<u64>,
    }

    let (count, vec_len) = if cfg!(miri) {
        (32_u64, 4)
    } else {
        (50_000_u64, 16)
    };
    let (_, queue_producer, queue_consumer) = SpscQueue::new_with_handles(8);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);
    let torn = AtomicUsize::new(0);

    thread::scope(|scope| {
        scope.spawn(move || {
            for id in 0..count {
                let payload = Payload {
                    id,
                    data: vec![id; vec_len],
                    boxed: Box::new(id),
                };
                assert!(producer.offer(payload).is_ok());
            }
        });
        scope.spawn(|| {
            let limit = deadline();
            let mut seen = 0;
            while seen < count {
                match consumer.poll() {
                    Some(payload) => {
                        if payload.data.iter().any(|v| *v != payload.id)
                            || *payload.boxed != payload.id
                        {
                            torn.fetch_add(1, Ordering::Relaxed);
                        }
                        seen += 1;
                    }
                    None => {
                        assert!(Instant::now() < limit, "consumer timed out");
                        pause();
                    }
                }
            }
        });
    });

    assert_eq!(torn.load(Ordering::Relaxed), 0);
}

#[test]
fn a_bounded_queue_carries_every_element_between_threads() {
    let count = if cfg!(miri) { 48_u64 } else { 100_000_u64 };
    let (_, queue_producer, queue_consumer) = SpscQueue::bounded_with_handles(8);
    let (mut producer, mut consumer) = (queue_producer, queue_consumer);

    thread::scope(|scope| {
        scope.spawn(move || {
            let limit = deadline();
            for value in 0..count {
                let mut pending = value;
                while let Err(rejected) = producer.offer(pending) {
                    assert!(Instant::now() < limit, "producer timed out at {value}");
                    pending = rejected;
                    pause();
                }
            }
        });
        scope.spawn(move || {
            let limit = deadline();
            let mut expected = 0;
            while expected < count {
                match consumer.poll() {
                    Some(value) => {
                        assert_eq!(value, expected);
                        expected += 1;
                    }
                    None => {
                        assert!(Instant::now() < limit, "consumer timed out at {expected}");
                        pause();
                    }
                }
            }
        });
    });
}
