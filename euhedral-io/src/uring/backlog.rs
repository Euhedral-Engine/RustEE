//! Single-owner backlog of submission items waiting for room in an `io_uring` ring.
//!
//! Built on [`Slab`], intrusive FIFO [`ListHead`]/[`ListLink`], and [`IndexedHeap`] from
//! `euhedral-data-structures`, so flushing, canceling waiting operations, and expiring passed
//! deadlines avoid linear scans over the backlog:
//! - Enqueuing a regular operation (`One`): `O(1)`.
//! - Enqueuing a time-limited operation (`Linked`): `O(log B)`.
//! - Canceling an operation waiting in the backlog: `O(1)` lookup by slot (plus `O(log B)` if
//!   limited to remove from the deadline heap), removing both the waiting operation and the cancel
//!   without touching the kernel.
//! - Checking passed limits when none have expired: `O(1)` heap peek (and zero clock reads when no
//!   limited item is waiting).
//! - Expiring `K` passed limits out of `B` waiting operations: `O(K log B)`.
//!
//! Accessed exclusively while holding the ring's `sq` [`ClaimCell`](euhedral_data_structures::sync::ClaimCell).

use std::collections::VecDeque;

use euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab};
use io_uring::squeue;

use super::ops::{MAX_OPS, slot_of};

/// Sentinel in `waiting_by_slot` meaning that slot has no operation item currently in `ops`.
const NO_NODE: usize = usize::MAX;

/// A submission item waiting in [`Backlog::ops`] for room in the ring's submission and completion
/// queues.
pub(super) enum WaitingItem {
    One(squeue::Entry),
    Linked(Box<[squeue::Entry; 2]>),
}

impl WaitingItem {
    /// Number of submission-queue (and completion-queue) entries this item consumes.
    pub(super) fn entries(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Linked(_) => 2,
        }
    }
}

struct BacklogNode {
    item: WaitingItem,
    user_data: u64,
    link: ListLink,
}

/// Waiting operations (in FIFO order), their deadline min-heap, and waiting kernel cancels.
pub(super) struct Backlog {
    nodes: Slab<BacklogNode>,
    ops: ListHead,
    deadlines: IndexedHeap<u64>,
    cancels: VecDeque<u64>,
    /// Maps an operation's slot index (`0..MAX_OPS`) to its node index in `nodes`, or [`NO_NODE`].
    /// Each slot has at most one waiting piece in the backlog at a time.
    waiting_by_slot: Vec<usize>,
}

impl Backlog {
    pub(super) fn new() -> Self {
        Self {
            nodes: Slab::new(),
            ops: ListHead::new(),
            deadlines: IndexedHeap::new(),
            cancels: VecDeque::new(),
            waiting_by_slot: Vec::new(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ops.is_empty() && self.cancels.is_empty()
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.ops.len() + self.cancels.len()
    }

    /// Whether any time-limited operation is currently waiting in the backlog.
    pub(super) fn has_deadlines(&self) -> bool {
        !self.deadlines.is_empty()
    }

    /// Appends a single-entry operation item to the FIFO waiting list.
    pub(super) fn push_one(&mut self, entry: squeue::Entry) {
        let user_data = entry.get_user_data();
        self.push_op(WaitingItem::One(entry), user_data, None);
    }

    /// Appends a linked (entry + timeout) operation item with deadline `at_ns` to the FIFO waiting
    /// list and deadline heap.
    pub(super) fn push_linked(&mut self, pair: Box<[squeue::Entry; 2]>, at_ns: u64) {
        let user_data = pair[0].get_user_data();
        self.push_op(WaitingItem::Linked(pair), user_data, Some(at_ns));
    }

    fn push_op(&mut self, item: WaitingItem, user_data: u64, deadline_ns: Option<u64>) {
        let node_idx = self.nodes.insert(BacklogNode {
            item,
            user_data,
            link: ListLink::new(),
        });
        let linked = self
            .ops
            .push_back(&mut self.nodes, node_idx, |n| &mut n.link);
        debug_assert!(linked, "fresh backlog node failed to link");
        if let Some(at_ns) = deadline_ns {
            let pushed = self.deadlines.push(node_idx, at_ns);
            debug_assert!(
                pushed.is_ok(),
                "fresh backlog node already in deadline heap"
            );
        }
        let slot = slot_of(user_data);
        if slot < MAX_OPS {
            let slot = slot as usize;
            if slot >= self.waiting_by_slot.len() {
                self.waiting_by_slot.resize(slot + 1, NO_NODE);
            }
            debug_assert_eq!(
                self.waiting_by_slot[slot], NO_NODE,
                "slot {slot} already has a waiting backlog item"
            );
            self.waiting_by_slot[slot] = node_idx;
        }
    }

    /// Handles a `Cancel(target)` item drained from `incoming`.
    ///
    /// If `target` has an operation piece still waiting in `ops`, removes that piece immediately
    /// in `O(1)` (plus `O(log B)` if limited) and returns `true` so the caller ends it as
    /// unsubmitted without touching the kernel. Otherwise queues `target` for kernel
    /// `IORING_OP_ASYNC_CANCEL` and returns `false`.
    pub(super) fn push_cancel(&mut self, target: u64) -> bool {
        let slot = slot_of(target);
        if slot < MAX_OPS
            && let Some(&node_idx) = self.waiting_by_slot.get(slot as usize)
            && node_idx != NO_NODE
            && self.nodes[node_idx].user_data == target
        {
            self.unlink_and_remove_node(node_idx, true);
            return true;
        }
        self.cancels.push_back(target);
        false
    }

    /// Removes every limited waiting operation whose deadline is at or before `now_ns`, invoking
    /// `on_expired` with each operation's `user_data`. Returns how many expired.
    pub(super) fn expire_before(&mut self, now_ns: u64, mut on_expired: impl FnMut(u64)) -> usize {
        let mut expired = 0;
        while let Some((_, &at_ns)) = self.deadlines.peek() {
            if at_ns > now_ns {
                break;
            }
            let (node_idx, _) = self.deadlines.pop().expect("peeked deadline");
            let user_data = self.unlink_and_remove_node(node_idx, false);
            on_expired(user_data);
            expired += 1;
        }
        expired
    }

    /// The oldest queued kernel cancel target, if any.
    pub(super) fn front_cancel(&self) -> Option<u64> {
        self.cancels.front().copied()
    }

    /// Removes and returns the oldest queued kernel cancel target.
    pub(super) fn pop_cancel(&mut self) -> Option<u64> {
        self.cancels.pop_front()
    }

    /// The oldest waiting operation item and its slab node index, if any.
    pub(super) fn front_op(&self) -> Option<(usize, &WaitingItem)> {
        let idx = self.ops.front()?;
        Some((idx, &self.nodes[idx].item))
    }

    /// Whether `user_data` currently has an unsubmitted item waiting in `ops`.
    pub(super) fn has_waiting(&self, user_data: u64) -> bool {
        let slot = slot_of(user_data);
        slot < MAX_OPS
            && self
                .waiting_by_slot
                .get(slot as usize)
                .is_some_and(|&node_idx| {
                    node_idx != NO_NODE && self.nodes[node_idx].user_data == user_data
                })
    }

    /// Removes the front waiting operation item (`expected_idx` from [`front_op`](Self::front_op))
    /// after it has been pushed into the submission queue.
    pub(super) fn pop_front_op(&mut self, expected_idx: usize) {
        let popped = self.ops.pop_front(&mut self.nodes, |n| &mut n.link);
        debug_assert_eq!(popped, Some(expected_idx));
        self.remove_unlinked_node(expected_idx, true);
    }

    fn unlink_and_remove_node(&mut self, node_idx: usize, remove_deadline: bool) -> u64 {
        let unlinked = self.ops.unlink(&mut self.nodes, node_idx, |n| &mut n.link);
        debug_assert!(unlinked, "waiting backlog node was not linked");
        self.remove_unlinked_node(node_idx, remove_deadline)
    }

    fn remove_unlinked_node(&mut self, node_idx: usize, remove_deadline: bool) -> u64 {
        let node = self.nodes.remove(node_idx).expect("waiting backlog node");
        if remove_deadline && matches!(node.item, WaitingItem::Linked(_)) {
            let removed = self.deadlines.remove(node_idx);
            debug_assert!(
                removed.is_some(),
                "limited backlog node missing from deadline heap"
            );
        }
        let slot = slot_of(node.user_data);
        if slot < MAX_OPS
            && let Some(entry) = self.waiting_by_slot.get_mut(slot as usize)
            && *entry == node_idx
        {
            *entry = NO_NODE;
        }
        node.user_data
    }
}

#[cfg(test)]
#[path = "../../tests/unit/uring/backlog.rs"]
mod tests;
