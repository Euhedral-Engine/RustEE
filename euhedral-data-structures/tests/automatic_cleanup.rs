//! Automatic disposal of queue and pool items with unwinding destructors.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "the test fixture records exact destructor calls"
)]

use euhedral_data_structures::pool::{Pooled, SharedPool, SinglePool};
use euhedral_data_structures::queues::{PartitionedMpmcQueue, PlainQueue, SpscQueue};
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::sync::{Arc, Mutex};

#[derive(Debug, PartialEq, Eq)]
struct ItemPanic(usize);

#[derive(Debug, PartialEq, Eq)]
struct OuterPanic;

struct SecondaryPayload;

type Record = Arc<Mutex<Vec<Event>>>;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Event {
    Item(usize),
    Payload(usize),
}

struct PanickingPayload {
    id: usize,
    record: Record,
}

impl Drop for PanickingPayload {
    fn drop(&mut self) {
        self.record.lock().unwrap().push(Event::Payload(self.id));
        panic_any(SecondaryPayload);
    }
}

#[derive(Debug)]
enum Failure {
    None,
    Item,
    Payload,
}

#[derive(Debug)]
struct Item {
    id: usize,
    record: Record,
    failure: Failure,
}

impl Item {
    fn new(id: usize, record: &Record) -> Self {
        let failure = match id {
            0 => Failure::Payload,
            5 => Failure::Item,
            _ => Failure::None,
        };
        Self {
            id,
            record: Arc::clone(record),
            failure,
        }
    }

    fn reset(&mut self) {}
}

impl Drop for Item {
    fn drop(&mut self) {
        self.record.lock().unwrap().push(Event::Item(self.id));
        match self.failure {
            Failure::None => {}
            Failure::Item => panic_any(ItemPanic(self.id)),
            Failure::Payload => panic_any(PanickingPayload {
                id: self.id,
                record: Arc::clone(&self.record),
            }),
        }
    }
}

fn check_drop<T>(build: impl Fn(&Record) -> T, count: usize) {
    for during_unwind in [false, true] {
        let record = Record::default();
        let result = catch_unwind(AssertUnwindSafe(|| {
            let value = build(&record);
            if during_unwind {
                panic_any(OuterPanic);
            }
            drop(value);
        }));
        if during_unwind {
            assert!(result.unwrap_err().is::<OuterPanic>());
        } else {
            assert!(result.is_ok());
        }
        let mut events = record.lock().unwrap();
        events.sort_unstable();
        let expected: Vec<_> = (0..count)
            .map(Event::Item)
            .chain([Event::Payload(0)])
            .collect();
        assert_eq!(*events, expected);
    }
}

#[test]
fn queue_drop_destroys_each_item_across_chunks_and_partitions() {
    check_drop(
        |record| {
            let mut queue = PlainQueue::new(4);
            for id in 0..8 {
                queue.offer(Item::new(id, record)).unwrap();
            }
            queue
        },
        8,
    );

    check_drop(
        |record| {
            let queue = SpscQueue::with_pool(4, 2);
            let mut producer = queue.producer();
            for id in 0..8 {
                producer.offer(Item::new(id, record)).unwrap();
            }
            queue
        },
        8,
    );

    check_drop(
        |record| {
            let queue = PartitionedMpmcQueue::with_partitions(2, 4);
            let producer = queue.producer();
            for id in 0..8 {
                producer.offer_to(id % 2, Item::new(id, record)).unwrap();
            }
            queue
        },
        8,
    );
}

#[test]
fn pool_drop_destroys_each_buffered_and_queued_item() {
    check_drop(
        |record| {
            let mut pool = SinglePool::with_capacity(4).unwrap();
            for id in 0..4 {
                pool.try_recycle(Item::new(id, record)).unwrap();
            }
            assert_eq!(pool.take().unwrap().id, 3);
            for id in 4..8 {
                pool.try_recycle(Item::new(id, record)).unwrap();
            }
            pool
        },
        8,
    );

    check_drop(
        |record| {
            let pool = SharedPool::with_capacity(8).unwrap();
            for id in 0..8 {
                pool.try_recycle(Item::new(id, record)).unwrap();
            }
            pool
        },
        8,
    );
}

#[test]
fn pooled_drop_contains_rejected_item_panics_after_successful_reset() {
    check_drop(
        |record| {
            let full = SharedPool::with_capacity(1).unwrap();
            full.try_recycle(Box::new(Item::new(1, record))).unwrap();
            let rejected =
                Pooled::new(Box::new(Item::new(0, record)), full.recycler(), Item::reset);
            (rejected, full)
        },
        2,
    );

    check_drop(
        |record| {
            let recycler = SinglePool::with_capacity(1).unwrap().recycler();
            Pooled::new(Box::new(Item::new(0, record)), recycler, Item::reset)
        },
        1,
    );
}

#[test]
fn explicit_plain_queue_clear_propagates_the_first_panic_and_leaves_an_empty_queue() {
    let record = Record::default();
    let mut queue = PlainQueue::new(2);
    for id in [5, 0, 1] {
        queue.offer(Item::new(id, &record)).unwrap();
    }

    let payload = catch_unwind(AssertUnwindSafe(|| queue.clear())).unwrap_err();

    assert_eq!(payload.downcast_ref::<ItemPanic>(), Some(&ItemPanic(5)));
    assert_eq!(
        *record.lock().unwrap(),
        [
            Event::Item(5),
            Event::Item(0),
            Event::Payload(0),
            Event::Item(1)
        ]
    );
    assert!(queue.is_empty());
    queue.offer(Item::new(2, &record)).unwrap();
    assert_eq!(queue.poll().unwrap().id, 2);
}

#[test]
fn explicit_pooled_recycle_propagates_a_rejected_item_panic() {
    let record = Record::default();
    let recycler = SharedPool::with_capacity(1).unwrap().recycler();
    let rejected = Pooled::new(Box::new(Item::new(5, &record)), recycler, Item::reset);

    let payload = catch_unwind(AssertUnwindSafe(|| rejected.recycle())).unwrap_err();

    assert_eq!(payload.downcast_ref::<ItemPanic>(), Some(&ItemPanic(5)));
    assert_eq!(*record.lock().unwrap(), [Event::Item(5)]);
}

#[test]
fn explicit_single_pool_clear_preserves_the_first_panic_and_keeps_queued_items() {
    let record = Record::default();
    let mut pool = SinglePool::with_capacity(4).unwrap();
    for id in [5, 0, 1, 2] {
        pool.try_recycle(Item::new(id, &record)).unwrap();
    }
    drop(pool.take());
    pool.try_recycle(Item::new(3, &record)).unwrap();

    let payload = catch_unwind(AssertUnwindSafe(|| pool.clear())).unwrap_err();

    assert_eq!(payload.downcast_ref::<ItemPanic>(), Some(&ItemPanic(5)));
    assert_eq!(
        *record.lock().unwrap(),
        [
            Event::Item(2),
            Event::Item(5),
            Event::Item(0),
            Event::Payload(0),
            Event::Item(1)
        ]
    );
    assert_eq!(pool.take().unwrap().id, 3);
    assert!(pool.take().is_none());
}
