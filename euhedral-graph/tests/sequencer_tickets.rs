//! An ordered sequencer reuses its concluded tickets without changing what concludes or in which order.
#![cfg(not(loom))]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test fixtures run peer threads and record what concluded"
)]

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;

use euhedral_data_structures::pool::{MAX_CAPACITY, PoolCapacityError};
use euhedral_graph::{Sequencer, Slot, Ticket};

type Concluded = Arc<Mutex<Vec<u32>>>;

fn recorder() -> (Concluded, Concluded) {
    let out: Concluded = Arc::new(Mutex::new(Vec::new()));
    (out.clone(), out)
}

fn recording(tickets: usize) -> (Arc<Sequencer<Arc<Ticket<u32>>>>, Concluded) {
    let out: Concluded = Arc::new(Mutex::new(Vec::new()));
    let sink = out.clone();
    let sequencer =
        Sequencer::ordered_with_capacity(move |value| sink.lock().unwrap().push(value), tickets)
            .unwrap();
    (sequencer, out)
}

fn concluded(out: &Concluded) -> Vec<u32> {
    out.lock().unwrap().clone()
}

#[test]
fn a_reused_ticket_is_pending_again_whether_it_was_completed_or_abandoned() {
    let (sequencer, out) = recording(4);
    // One completed and one abandoned ticket go back to the pool.
    sequencer.register().complete(1);
    sequencer.register().abandon();
    assert_eq!(concluded(&out), vec![1]);
    assert!(sequencer.is_empty());

    // The next two registrations reuse them: they must wait for their holders, not conclude on the old state.
    let first = sequencer.register();
    let second = sequencer.register();
    assert_eq!(sequencer.len(), 2);
    second.complete(3);
    assert_eq!(
        concluded(&out),
        vec![1],
        "the second value waits for the first slot"
    );
    first.complete(2);
    assert_eq!(concluded(&out), vec![1, 2, 3]);
    assert!(sequencer.is_empty());
}

#[test]
fn a_full_pool_drops_the_extra_tickets_and_order_still_holds() {
    let (sequencer, out) = recording(1);
    for round in 0..3u32 {
        let base = round * 3;
        let slots: Vec<_> = (0..3).map(|_| sequencer.register()).collect();
        for (index, slot) in slots.into_iter().enumerate().rev() {
            slot.complete(base + u32::try_from(index).unwrap());
        }
        assert!(sequencer.is_empty());
    }
    assert_eq!(concluded(&out), (0..9).collect::<Vec<u32>>());
}

#[test]
fn a_ticket_reused_across_threads_concludes_in_order() {
    const ROUNDS: u32 = 20;
    const SLOTS: u32 = 3;
    let next = Arc::new(AtomicUsize::new(0));
    let out_of_order = Arc::new(AtomicBool::new(false));
    let (count, bad) = (next.clone(), out_of_order.clone());
    let sequencer = Sequencer::ordered_with_capacity(
        move |value: u32| {
            if usize::try_from(value).ok() != Some(count.fetch_add(1, Ordering::Relaxed)) {
                bad.store(true, Ordering::Relaxed);
            }
        },
        2,
    )
    .unwrap();

    for round in 0..ROUNDS {
        let slots: Vec<_> = (0..SLOTS).map(|_| sequencer.register()).collect();
        thread::scope(|scope| {
            for (index, slot) in slots.into_iter().enumerate().rev() {
                let value = round * SLOTS + u32::try_from(index).unwrap();
                scope.spawn(move || slot.complete(value));
            }
        });
    }
    assert!(sequencer.is_empty());
    assert!(
        !out_of_order.load(Ordering::Relaxed),
        "a value concluded out of order"
    );
    assert_eq!(
        next.load(Ordering::Relaxed),
        usize::try_from(ROUNDS * SLOTS).unwrap(),
        "every value concluded once"
    );
}

#[test]
fn ordered_with_capacity_refuses_a_capacity_the_pool_cannot_hold_and_hands_emit_back_unused() {
    let calls = Arc::new(AtomicUsize::new(0));
    for requested in [0, MAX_CAPACITY + 1] {
        let counted = calls.clone();
        let refused = Sequencer::ordered_with_capacity(
            move |_: u32| {
                counted.fetch_add(1, Ordering::Relaxed);
            },
            requested,
        )
        .unwrap_err();
        assert_eq!(refused.capacity, PoolCapacityError { requested });
        (refused.emit)(1);
        assert_eq!(
            calls.swap(0, Ordering::Relaxed),
            1,
            "the refused emit came back and is not consumed"
        );
    }
}

type Order = Sequencer<Arc<Ticket<u32>>>;

#[test]
fn an_emit_that_registers_and_completes_reuses_the_head_ticket_in_order() {
    let (out, sink) = recorder();
    let me: Arc<OnceLock<Arc<Order>>> = Arc::new(OnceLock::new());
    let cell = me.clone();
    let sequencer = Sequencer::ordered_with_capacity(
        move |value: u32| {
            sink.lock().unwrap().push(value);
            if value < 5 {
                let order = cell.get().unwrap().clone();
                // The pool holds exactly the ticket still at the order's head.
                let slot = order.register();
                assert_eq!(
                    order.len(),
                    2,
                    "the head and its reuse are both in the order"
                );
                slot.complete(value + 1);
            }
        },
        1,
    )
    .unwrap();
    me.set(sequencer.clone()).unwrap();
    sequencer.register().complete(0);
    assert_eq!(concluded(&out), vec![0, 1, 2, 3, 4, 5]);
    assert!(sequencer.is_empty());
}

#[test]
fn an_emit_that_registers_and_keeps_the_slot_holds_back_the_values_behind_it() {
    let (out, sink) = recorder();
    let me: Arc<OnceLock<Arc<Order>>> = Arc::new(OnceLock::new());
    let held: Arc<Mutex<Option<Slot<u32>>>> = Arc::new(Mutex::new(None));
    let (cell, keep) = (me.clone(), held.clone());
    let sequencer = Sequencer::ordered_with_capacity(
        move |value: u32| {
            sink.lock().unwrap().push(value);
            if value == 0 {
                // Reuses the head ticket and keeps it pending.
                *keep.lock().unwrap() = Some(cell.get().unwrap().register());
            }
        },
        1,
    )
    .unwrap();
    me.set(sequencer.clone()).unwrap();
    sequencer.register().complete(0);
    assert_eq!(sequencer.len(), 1, "only the reused slot is pending");
    sequencer.register().complete(9);
    assert_eq!(concluded(&out), vec![0], "9 waits for the kept slot");
    held.lock().unwrap().take().unwrap().complete(7);
    assert_eq!(concluded(&out), vec![0, 7, 9]);
    assert!(sequencer.is_empty());
}
