use io_uring::opcode;

use super::*;
use crate::uring::ops::pack_user_data;

fn nop_one(user_data: u64) -> squeue::Entry {
    opcode::Nop::new().build().user_data(user_data)
}

fn nop_linked(user_data: u64) -> Box<[squeue::Entry; 2]> {
    Box::new([
        opcode::Nop::new().build().user_data(user_data),
        opcode::Nop::new().build().user_data(u64::MAX),
    ])
}

#[test]
fn cancel_in_backlog_removes_target_and_preserves_fifo_order() {
    let mut backlog = Backlog::new();
    let a = pack_user_data(0, 1);
    let b = pack_user_data(1, 1);
    let c = pack_user_data(2, 1);
    let d = pack_user_data(3, 1);

    backlog.push_one(nop_one(a));
    backlog.push_linked(nop_linked(b), 500);
    backlog.push_one(nop_one(c));
    backlog.push_linked(nop_linked(d), 200);

    // Cancel middle limited item `b`: ends unsubmitted without queueing a kernel cancel.
    assert!(backlog.push_cancel(b));
    assert_eq!(backlog.front_cancel(), None);
    assert_eq!(backlog.len(), 3);

    // Cancel an item not in backlog: queued for kernel AsyncCancel.
    let in_kernel = pack_user_data(9, 1);
    assert!(!backlog.push_cancel(in_kernel));
    assert_eq!(backlog.pop_cancel(), Some(in_kernel));

    // Expiring at 600 must only see `d` (deadline 200), not already-cancelled `b` (500).
    let mut expired = Vec::new();
    assert_eq!(backlog.expire_before(600, |ud| expired.push(ud)), 1);
    assert_eq!(expired, [d]);
    assert!(!backlog.has_deadlines());

    // Remaining ops pop in strict FIFO order: `a`, then `c`.
    let mut remaining = Vec::new();
    while let Some((idx, item)) = backlog.front_op() {
        let ud = match item {
            WaitingItem::One(e) => e.get_user_data(),
            WaitingItem::Linked(p) => p[0].get_user_data(),
        };
        remaining.push(ud);
        backlog.pop_front_op(idx);
    }
    assert_eq!(remaining, [a, c]);
    assert!(backlog.is_empty());
}

#[test]
fn stale_cancel_does_not_cancel_newer_generation_in_same_slot() {
    let mut backlog = Backlog::new();
    let old_gen = pack_user_data(5, 1);
    let new_gen = pack_user_data(5, 2);

    backlog.push_one(nop_one(new_gen));
    // Stale cancel for generation 1 must NOT remove generation 2 from `ops`.
    assert!(!backlog.push_cancel(old_gen));
    assert_eq!(backlog.pop_cancel(), Some(old_gen));

    let (idx, item) = backlog.front_op().expect("new_gen still waiting");
    let ud = match item {
        WaitingItem::One(e) => e.get_user_data(),
        WaitingItem::Linked(p) => p[0].get_user_data(),
    };
    assert_eq!(ud, new_gen);
    backlog.pop_front_op(idx);
    assert!(backlog.is_empty());
}

#[test]
fn large_backlog_cancel_and_limit_expiry_remove_exact_entries_without_scanning() {
    let mut backlog = Backlog::new();
    const TOTAL: u32 = 4_000;
    for slot in 0..TOTAL {
        let ud = pack_user_data(slot, 1);
        // Deadlines: slots 0..100 expire at 1_000 + slot; rest far in the future.
        let deadline = if slot < 100 {
            1_000 + u64::from(slot)
        } else {
            1_000_000 + u64::from(slot)
        };
        backlog.push_linked(nop_linked(ud), deadline);
    }

    // Before earliest deadline: nothing expires (O(1) peek).
    let mut expired = Vec::new();
    assert_eq!(backlog.expire_before(999, |ud| expired.push(ud)), 0);
    assert!(expired.is_empty());

    // Cancel every even slot in 100..2_100 (1_000 cancels) in O(log B) each.
    for slot in (100..2_100).step_by(2) {
        assert!(backlog.push_cancel(pack_user_data(slot, 1)));
    }
    assert_eq!(backlog.front_cancel(), None);

    // Expire the first 100 deadlines (0..100) in deadline order.
    let count = backlog.expire_before(1_100, |ud| expired.push(ud));
    assert_eq!(count, 100);
    let expected_expired: Vec<u64> = (0..100).map(|s| pack_user_data(s, 1)).collect();
    assert_eq!(expired, expected_expired);

    // Remaining 2_900 ops preserve exact FIFO order.
    let mut drained = Vec::new();
    while let Some((idx, item)) = backlog.front_op() {
        let ud = match item {
            WaitingItem::One(e) => e.get_user_data(),
            WaitingItem::Linked(p) => p[0].get_user_data(),
        };
        drained.push(ud);
        backlog.pop_front_op(idx);
    }
    let expected_remaining: Vec<u64> = (100..TOTAL)
        .filter(|&s| !(s < 2_100 && s % 2 == 0))
        .map(|s| pack_user_data(s, 1))
        .collect();
    assert_eq!(drained, expected_remaining);
    assert!(backlog.is_empty());
    assert!(!backlog.has_deadlines());
}
