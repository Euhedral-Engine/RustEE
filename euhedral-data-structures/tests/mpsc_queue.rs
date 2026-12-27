#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test fixtures: the test thread runs peer threads and waits on them and locks its records"
)]
use euhedral_data_structures::queues::{Consumer, MpmcQueue, MpscQueue, Multi, Producer, Single};
use std::collections::HashMap;
use std::hint;
#[cfg(not(miri))]
use std::sync::mpsc;
use std::sync::{Arc, Barrier, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// Runs `body` on its own thread and fails the test if it does not finish, so a livelock fails fast
/// instead of hanging the suite. Under Miri, runs inline so single-threaded tests stay single-threaded.
#[cfg(not(miri))]
fn within<R: Send + 'static>(seconds: u64, body: impl FnOnce() -> R + Send + 'static) -> R {
    let (sender, receiver) = mpsc::channel();
    thread::spawn(move || {
        let _ = sender.send(body());
    });
    receiver
        .recv_timeout(Duration::from_secs(seconds))
        .expect("the operation did not finish: it is livelocked")
}

#[cfg(miri)]
fn within<R: Send + 'static>(_seconds: u64, body: impl FnOnce() -> R + Send + 'static) -> R {
    body()
}

fn deadline() -> Instant {
    Instant::now() + Duration::from_secs(if cfg!(miri) { 600 } else { 20 })
}

fn pause() {
    if cfg!(miri) {
        thread::yield_now();
    } else {
        hint::spin_loop();
    }
}

/// Encodes which producer sent an item and its position in that producer's sequence.
fn tag(producer: u64, sequence: u64) -> u64 {
    producer << 32 | sequence
}

/// Checks that every item from `producers` producers arrived exactly once and in per-producer order.
fn assert_exactly_once_and_ordered(received: &[u64], producers: u64, per_producer: u64) {
    assert_eq!(received.len() as u64, producers * per_producer);
    let mut next: HashMap<u64, u64> = HashMap::new();
    for item in received {
        let (producer, sequence) = (item >> 32, item & 0xFFFF_FFFF);
        let expected = next.entry(producer).or_insert(0);
        assert_eq!(
            sequence, *expected,
            "producer {producer} out of order or duplicated"
        );
        *expected += 1;
    }
    assert_eq!(next.len() as u64, producers);
    assert!(next.values().all(|count| *count == per_producer));
}

#[test]
fn a_single_thread_gets_fifo_order_across_chunk_rollovers() {
    let count = if cfg!(miri) { 20 } else { 100 };
    let (queue, queue_producer, queue_consumer) = MpscQueue::new_with_handles(4);
    let (producer, mut consumer) = (queue_producer, queue_consumer);

    for value in 0..count {
        assert_eq!(producer.offer(value), Ok(()));
    }
    assert_eq!(queue.size_long(), count as u64);
    for value in 0..count {
        assert_eq!(consumer.poll(), Some(value));
    }
    assert_eq!(consumer.poll(), None);
}

#[test]
fn a_bounded_queue_holds_exactly_its_capacity() {
    for capacity in [1, 2, 3, 4, 5, 8, 9] {
        let queue = MpscQueue::bounded(capacity);
        let producer = queue.producer();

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
fn a_bounded_queue_wraps_its_ring_many_times() {
    let rounds = if cfg!(miri) { 20 } else { 300 };
    let (queue, queue_producer, queue_consumer) = MpscQueue::bounded_with_handles(3);
    let (producer, mut consumer) = (queue_producer, queue_consumer);
    let (mut next_in, mut next_out) = (0, 0);

    for _ in 0..rounds {
        while producer.offer(next_in).is_ok() {
            next_in += 1;
        }
        assert_eq!(queue.size_long(), 3);
        for _ in 0..2 {
            assert_eq!(consumer.poll(), Some(next_out));
            next_out += 1;
        }
    }
}

#[test]
fn fill_moves_everything_into_an_unbounded_queue_in_order() {
    let (_, queue_producer, queue_consumer) = MpscQueue::new_with_handles(4);
    let (producer, mut consumer) = (queue_producer, queue_consumer);
    let mut items: Vec<u32> = (0..50).collect();

    assert_eq!(producer.fill(&mut items), 50);

    assert!(items.is_empty());
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..50).collect::<Vec<_>>());
}

#[test]
fn fill_into_a_full_bounded_queue_returns_zero_instead_of_spinning() {
    // Upstream mpFill claimed zero slots, counted that as success, and looped forever.
    let queue = MpscQueue::bounded(3);
    let producer = queue.producer();
    for value in 0..3 {
        producer.offer(value).unwrap();
    }

    let inserted = within(5, move || {
        let mut items = vec![99];
        let inserted = producer.fill(&mut items);
        (inserted, items)
    });

    assert_eq!(inserted, (0, vec![99]));
}

#[test]
fn fill_into_an_unbounded_queue_that_has_just_run_out_of_ring_succeeds() {
    // Upstream hit the same zero-claim spin when three scalar offers had filled a chunk of four.
    let (_, producer, mut consumer) = MpscQueue::new_with_handles(4);
    for value in 0..3 {
        producer.offer(value).unwrap();
    }

    let (inserted, rest) = within(5, move || {
        let mut items = vec![3];
        (producer.fill(&mut items), items)
    });

    assert_eq!((inserted, rest), (1, vec![]));
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, [0, 1, 2, 3]);
}

#[test]
fn an_oversized_first_fill_does_not_overwrite_its_own_items() {
    // Upstream claimed the whole input on a fresh queue, wrapping the ring over items it had just written.
    let (_, queue_producer, queue_consumer) = MpscQueue::new_with_handles(4);
    let (producer, mut consumer) = (queue_producer, queue_consumer);
    let mut items: Vec<u32> = (0..8).collect();

    let inserted = within(5, move || {
        let inserted = producer.fill(&mut items);
        (inserted, items)
    });

    assert_eq!(inserted, (8, vec![]));
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..8).collect::<Vec<_>>());
}

#[test]
fn an_oversized_first_fill_into_a_bounded_queue_takes_only_what_fits() {
    let (_, queue_producer, queue_consumer) = MpscQueue::bounded_with_handles(4);
    let (producer, mut consumer) = (queue_producer, queue_consumer);
    let mut items: Vec<u32> = (0..8).collect();

    let inserted = within(5, move || {
        let inserted = producer.fill(&mut items);
        (inserted, items)
    });

    assert_eq!(inserted, (4, vec![4, 5, 6, 7]));
    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, [0, 1, 2, 3]);
}

#[test]
fn fill_and_offer_interleave_in_order() {
    let (_, queue_producer, queue_consumer) = MpscQueue::new_with_handles(2);
    let (producer, mut consumer) = (queue_producer, queue_consumer);

    producer.offer(0).unwrap();
    producer.fill(&mut vec![1, 2, 3, 4, 5]);
    producer.offer(6).unwrap();
    producer.fill(&mut vec![7, 8]);

    let mut seen = Vec::new();
    consumer.drain_all(|v| seen.push(v));
    assert_eq!(seen, (0..9).collect::<Vec<_>>());
}

#[test]
fn producers_are_cloneable_and_many_can_exist() {
    fn assert_clone_send_sync<T: Clone + Send + Sync>() {}
    assert_clone_send_sync::<Producer<String, Multi>>();

    let (_, first, mut consumer) = MpscQueue::new_with_handles(4);
    let second = first.clone();
    let third = first.clone();
    first.offer(1).unwrap();
    second.offer(2).unwrap();
    third.offer(3).unwrap();

    assert_eq!(
        (consumer.poll(), consumer.poll(), consumer.poll()),
        (Some(1), Some(2), Some(3))
    );
}

#[test]
fn only_one_consumer_may_exist() {
    let (queue, _, _first) = MpscQueue::<i32>::new_with_handles(4);
    assert!(queue.try_consumer().is_none());
}

#[test]
fn the_consumer_handle_can_move_to_another_thread() {
    fn assert_send<T: Send>() {}
    assert_send::<Consumer<String, Single>>();
}

#[test]
fn many_producers_deliver_every_item_once_and_in_per_producer_order() {
    let (producers, per_producer, chunk_size, drain_limit) = if cfg!(miri) {
        (3_u64, 20_u64, 8, 16)
    } else {
        (8_u64, 20_000_u64, 64, 256)
    };
    let (queue, queue_producer, mut consumer) = MpscQueue::new_with_handles(chunk_size);
    let start = Arc::new(Barrier::new(producers as usize + 1));

    let mut received = Vec::new();
    thread::scope(|scope| {
        for id in 0..producers {
            let (producer, start) = (queue_producer.clone(), Arc::clone(&start));
            scope.spawn(move || {
                start.wait();
                for sequence in 0..per_producer {
                    producer.offer(tag(id, sequence)).unwrap();
                }
            });
        }
        start.wait();
        let limit = deadline();
        while (received.len() as u64) < producers * per_producer {
            if consumer.drain(|v| received.push(v), drain_limit) == 0 {
                assert!(
                    Instant::now() < limit,
                    "consumer timed out after {} items",
                    received.len()
                );
                pause();
            }
        }
    });

    assert_exactly_once_and_ordered(&received, producers, per_producer);
    assert!(queue.is_empty());
}

#[test]
fn heavy_resizing_with_the_smallest_chunks_loses_nothing() {
    let (producers, per_producer) = if cfg!(miri) {
        (3_u64, 16_u64)
    } else {
        (8_u64, 10_000_u64)
    };
    let (_, producer, mut consumer) = MpscQueue::with_pool_and_handles(2, 4);
    let mut received = Vec::new();

    thread::scope(|scope| {
        for id in 0..producers {
            let producer = producer.clone();
            scope.spawn(move || {
                for sequence in 0..per_producer {
                    producer.offer(tag(id, sequence)).unwrap();
                }
            });
        }
        let limit = deadline();
        while (received.len() as u64) < producers * per_producer {
            if consumer.poll().map(|v| received.push(v)).is_none() {
                assert!(
                    Instant::now() < limit,
                    "consumer timed out after {} items",
                    received.len()
                );
                pause();
            }
        }
    });

    assert_exactly_once_and_ordered(&received, producers, per_producer);
}

#[test]
fn concurrent_bulk_fills_keep_every_item_and_each_producers_order() {
    // Upstream wrote fill items through the *current* tail chunk, not the one it had reserved from, so a
    // concurrent resize could send them to the wrong chunk.
    let (producers, batches, batch_len) = if cfg!(miri) {
        (3_u64, 4_u64, 5_u64)
    } else {
        (6_u64, 400_u64, 7_u64)
    };
    let per_producer = batches * batch_len;
    let (_, producer, mut consumer) = MpscQueue::with_pool_and_handles(4, 4);
    let mut received = Vec::new();

    thread::scope(|scope| {
        for id in 0..producers {
            let producer = producer.clone();
            scope.spawn(move || {
                for batch in 0..batches {
                    let mut items: Vec<u64> = (0..batch_len)
                        .map(|i| tag(id, batch * batch_len + i))
                        .collect();
                    while !items.is_empty() {
                        producer.fill(&mut items);
                    }
                }
            });
        }
        let limit = deadline();
        while (received.len() as u64) < producers * per_producer {
            if consumer.drain(|v| received.push(v), 64) == 0 {
                assert!(
                    Instant::now() < limit,
                    "consumer timed out after {} items",
                    received.len()
                );
                pause();
            }
        }
    });

    assert_exactly_once_and_ordered(&received, producers, per_producer);
}

#[test]
fn offers_and_fills_from_different_producers_mix_safely() {
    let per_producer = if cfg!(miri) { 24_u64 } else { 30_000_u64 };
    let (queue, _, mut consumer) = MpscQueue::new_with_handles(8);
    let mut received = Vec::new();

    thread::scope(|scope| {
        let offering = queue.producer();
        scope.spawn(move || {
            for sequence in 0..per_producer {
                offering.offer(tag(0, sequence)).unwrap();
            }
        });
        let filling = queue.producer();
        scope.spawn(move || {
            let mut sequence = 0;
            while sequence < per_producer {
                let len = 5.min(per_producer - sequence);
                let mut items: Vec<u64> = (sequence..sequence + len).map(|s| tag(1, s)).collect();
                sequence += len;
                while !items.is_empty() {
                    filling.fill(&mut items);
                }
            }
        });
        let limit = deadline();
        while (received.len() as u64) < 2 * per_producer {
            if consumer.drain(|v| received.push(v), 128) == 0 {
                assert!(Instant::now() < limit, "consumer timed out");
                pause();
            }
        }
    });

    assert_exactly_once_and_ordered(&received, 2, per_producer);
}

#[test]
fn a_bounded_queue_carries_every_item_from_many_producers() {
    let (producers, per_producer) = if cfg!(miri) {
        (3_u64, 16_u64)
    } else {
        (4_u64, 15_000_u64)
    };
    let (_, producer, mut consumer) = MpscQueue::bounded_with_handles(8);
    let mut received = Vec::new();

    thread::scope(|scope| {
        for id in 0..producers {
            let producer = producer.clone();
            scope.spawn(move || {
                let limit = deadline();
                for sequence in 0..per_producer {
                    let mut pending = tag(id, sequence);
                    while let Err(rejected) = producer.offer(pending) {
                        assert!(
                            Instant::now() < limit,
                            "producer {id} timed out at {sequence}"
                        );
                        pending = rejected;
                        pause();
                    }
                }
            });
        }
        let limit = deadline();
        while (received.len() as u64) < producers * per_producer {
            if consumer.poll().map(|v| received.push(v)).is_none() {
                assert!(
                    Instant::now() < limit,
                    "consumer timed out after {} items",
                    received.len()
                );
                pause();
            }
        }
    });

    assert_exactly_once_and_ordered(&received, producers, per_producer);
}

#[test]
fn heap_data_written_before_offer_is_visible_to_drain_and_poll() {
    // Upstream's drain did not acquire the slot it read; here every consuming path does.
    struct Payload {
        id: u64,
        data: Vec<u64>,
        text: String,
    }

    let (producers, per_producer, vec_len) = if cfg!(miri) {
        (2_u64, 16_u64, 4)
    } else {
        (4_u64, 10_000_u64, 12)
    };
    let (_, producer, mut consumer) = MpscQueue::new_with_handles(8);
    let mut checked = 0_u64;

    thread::scope(|scope| {
        for id in 0..producers {
            let producer = producer.clone();
            scope.spawn(move || {
                for n in 0..per_producer {
                    let value = tag(id, n);
                    let payload = Payload {
                        id: value,
                        data: vec![value; vec_len],
                        text: value.to_string(),
                    };
                    assert!(producer.offer(payload).is_ok());
                }
            });
        }
        let limit = deadline();
        let verify = |payload: Payload| {
            assert!(
                payload.data.iter().all(|v| *v == payload.id),
                "torn vector for {}",
                payload.id
            );
            assert_eq!(payload.text, payload.id.to_string());
        };
        while checked < producers * per_producer {
            let before = checked;
            if checked.is_multiple_of(2) {
                checked += consumer.drain(verify, 32);
            } else if let Some(payload) = consumer.poll() {
                verify(payload);
                checked += 1;
            }
            if checked == before {
                assert!(
                    Instant::now() < limit,
                    "consumer timed out after {checked} items"
                );
                pause();
            }
        }
    });
}

#[test]
fn dropping_a_queue_with_in_flight_producers_drops_each_remaining_item_once() {
    struct Tracked(u64, Arc<Mutex<Vec<u64>>>);
    impl Drop for Tracked {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(self.0);
        }
    }

    let (producers, per_producer, polled) = if cfg!(miri) {
        (3_u64, 12_u64, 10)
    } else {
        (4_u64, 250_u64, 300)
    };
    let dropped = Arc::new(Mutex::new(Vec::new()));
    {
        let (_, queue_producer, mut consumer) = MpscQueue::with_pool_and_handles(4, 2);
        thread::scope(|scope| {
            for id in 0..producers {
                let (producer, dropped) = (queue_producer.clone(), Arc::clone(&dropped));
                scope.spawn(move || {
                    for n in 0..per_producer {
                        assert!(
                            producer
                                .offer(Tracked(id * 1000 + n, Arc::clone(&dropped)))
                                .is_ok()
                        );
                    }
                });
            }
        });
        for _ in 0..polled {
            consumer.poll();
        }
    }

    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    let mut expected: Vec<u64> = (0..producers)
        .flat_map(|id| (0..per_producer).map(move |n| id * 1000 + n))
        .collect();
    expected.sort_unstable();
    assert_eq!(ids, expected);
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

    // 1. Tagged growing MPSC: repeated peek across LINK boundaries followed by every consumer op.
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
        assert_eq!(consumer.peek(), Some(&3));
        // limit == 0 drain keeps the front intact.
        assert_eq!(consumer.drain(|_| panic!("limit 0 must not consume"), 0), 0);
        assert_eq!(consumer.peek(), Some(&3));
        assert_eq!(consumer.poll(), Some(3));
        assert_eq!(consumer.poll(), Some(4));
        assert_eq!(consumer.poll(), Some(5));

        // Second LINK boundary (6): repeated peek, drain_while stopping early, then drain.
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

        // Third LINK boundary (9): repeated peek, drain_to refusal + republish, then Vec sink.
        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.peek(), Some(&9));
        assert_eq!(consumer.drain_to(&mut full_sink, 4), 0);
        assert_eq!(consumer.peek(), Some(&9));
        let mut transferred = Vec::new();
        assert_eq!(consumer.drain_to(&mut transferred, 3), 3);
        assert_eq!(transferred, [9, 10, 11]);

        // Fourth LINK boundary (12): repeated peek, drop handle, re-checkout.
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        drop(consumer);
        let mut consumer = queue.try_consumer().expect("mpsc consumer re-acquired");
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.peek(), Some(&12));
        assert_eq!(consumer.poll(), Some(12));
        assert_eq!(consumer.poll(), Some(13));
        assert_eq!(consumer.poll(), Some(14));

        // Fifth LINK boundary (15): repeated peek then clear().
        assert_eq!(consumer.peek(), Some(&15));
        assert_eq!(consumer.peek(), Some(&15));
        consumer.clear();
        assert_eq!(consumer.peek(), None);
        assert_eq!(consumer.poll(), None);
    }

    // 2. Tagged growing MPSC: drop after crossing LINK drops every remaining item once.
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

    // 3. Growing MpmcQueue peek_with across LINK boundaries.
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
