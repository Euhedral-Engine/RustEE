use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};

use super::Drain;

fn queue() -> (Producer<u32, Multi>, Consumer<u32, Single>) {
    let queue = MpscQueue::<u32>::with_pool(16, 2);
    (queue.producer(), queue.consumer())
}

#[test]
fn a_drain_takes_what_was_queued_when_it_was_made_in_order() {
    let (tx, mut rx) = queue();
    for n in 0..3 {
        assert!(tx.offer(n).is_ok());
    }
    let mut drain = Drain::of(&rx);

    let taken: Vec<u32> = std::iter::from_fn(|| drain.next(&mut rx)).collect();

    assert_eq!(taken, [0, 1, 2]);
}

#[test]
fn an_event_posted_during_the_drain_waits_for_the_next_drain() {
    let (tx, mut rx) = queue();
    assert!(tx.offer(0).is_ok());
    let mut drain = Drain::of(&rx);

    let mut taken = Vec::new();
    while let Some(n) = drain.next(&mut rx) {
        taken.push(n);
        // Each event posts another one: an unbounded drain would never end.
        assert!(tx.offer(n + 1).is_ok());
    }

    assert_eq!(taken, [0]);
    assert_eq!(Drain::of(&rx).next(&mut rx), Some(1));
}

#[test]
fn a_drain_of_an_empty_queue_is_spent_even_if_events_arrive_later() {
    let (tx, mut rx) = queue();
    let mut drain = Drain::of(&rx);
    assert!(tx.offer(5).is_ok());

    assert_eq!(drain.next(&mut rx), None);
}
