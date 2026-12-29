use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, QueuedBatch, Single};

fn queue() -> (Producer<u32, Multi>, Consumer<u32, Single>) {
    let (_, queue_producer, queue_consumer) = MpscQueue::<u32>::with_pool_and_handles(16, 2);
    (queue_producer, queue_consumer)
}

#[test]
fn a_batch_takes_what_was_queued_when_it_was_made_in_order() {
    let (tx, mut rx) = queue();
    for n in 0..3 {
        assert!(tx.offer(n).is_ok());
    }
    let mut batch = QueuedBatch::of(&rx);

    let taken: Vec<u32> = std::iter::from_fn(|| batch.next(&mut rx)).collect();

    assert_eq!(taken, [0, 1, 2]);
}

#[test]
fn an_element_offered_during_the_batch_waits_for_the_next_batch() {
    let (tx, mut rx) = queue();
    assert!(tx.offer(0).is_ok());
    let mut batch = QueuedBatch::of(&rx);

    let mut taken = Vec::new();
    while let Some(n) = batch.next(&mut rx) {
        taken.push(n);
        // Each element offers another one: an unbounded visit would never end.
        assert!(tx.offer(n + 1).is_ok());
    }

    assert_eq!(taken, [0]);
    assert_eq!(QueuedBatch::of(&rx).next(&mut rx), Some(1));
}

#[test]
fn a_batch_of_an_empty_queue_is_spent_even_if_elements_arrive_later() {
    let (tx, mut rx) = queue();
    let mut batch = QueuedBatch::of(&rx);
    assert!(tx.offer(5).is_ok());

    assert_eq!(batch.next(&mut rx), None);
}
