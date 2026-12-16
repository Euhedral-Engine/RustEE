//! Lock-free retirement queue driven by non-blocking timeline semaphore polling.
//!
//! Thread safety: [`RetireQueue`] is `Send + Sync`, lock-free, and safe inside a `HotScope`.
//! Multiple threads may arm retirements concurrently while any thread polls completions or fails
//! all pending entries on device loss.

use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};

use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, PlainQueue, Producer, Single};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::RetireSlot;

use crate::{POISONED_STATUS, RetireNotify};

/// Batch size popped per claim turn to avoid heap allocation while delivering outside the claim.
const DELIVER_BATCH: usize = 16;

/// Target notified when an armed retirement finishes or fails.
#[derive(Debug)]
pub enum RetireTarget {
    /// One-shot retirement slot filled via [`RetireSlot::arrive`].
    Slot(Arc<RetireSlot>),
    /// Callback invoked via [`RetireNotify::notify`].
    Notify(Arc<dyn RetireNotify>),
}

impl RetireTarget {
    /// Delivers `status` to this target, catching any panic so callback faults cannot corrupt state.
    pub fn deliver(self, status: i32) {
        let _ = catch_unwind(AssertUnwindSafe(|| match self {
            Self::Slot(slot) => slot.arrive(status),
            Self::Notify(notify) => notify.notify(status),
        }));
    }
}

/// One armed retirement tagged with the timeline sequence value it waits on.
#[derive(Debug)]
pub struct PendingRetire {
    pub seq: u64,
    pub target: RetireTarget,
}

impl PendingRetire {
    /// Creates a pending retirement targeting `slot` at timeline `seq`.
    pub fn slot(seq: u64, slot: Arc<RetireSlot>) -> Self {
        Self {
            seq,
            target: RetireTarget::Slot(slot),
        }
    }

    /// Creates a pending retirement targeting `notify` at timeline `seq`.
    pub fn notify(seq: u64, notify: Arc<dyn RetireNotify>) -> Self {
        Self {
            seq,
            target: RetireTarget::Notify(notify),
        }
    }
}

struct RetireState {
    incoming_rx: Consumer<PendingRetire, Single>,
    pending: PlainQueue<PendingRetire>,
    max_seq: u64,
    ordered: bool,
}

impl RetireState {
    fn ingest(&mut self) {
        self.incoming_rx.drain(
            |entry| {
                if self.pending.is_empty() {
                    self.max_seq = entry.seq;
                    self.ordered = true;
                } else if entry.seq < self.max_seq {
                    self.ordered = false;
                } else {
                    self.max_seq = entry.seq;
                }
                let _ = self.pending.offer(entry);
            },
            u64::MAX,
        );
    }

    /// Pops up to `out.len()` entries ready at `completed_seq` (or all entries when `fail_all`).
    /// Returns `(popped_count, more_ready)`.
    fn pop_ready(
        &mut self,
        completed_seq: u64,
        fail_all: bool,
        out: &mut [Option<PendingRetire>; DELIVER_BATCH],
    ) -> (usize, bool) {
        let mut n = 0usize;
        if fail_all {
            while n < DELIVER_BATCH {
                let Some(entry) = self.pending.poll() else {
                    break;
                };
                out[n] = Some(entry);
                n += 1;
            }
            if self.pending.is_empty() {
                self.ordered = true;
                self.max_seq = 0;
            }
            return (n, !self.pending.is_empty());
        }

        if self.ordered {
            while n < DELIVER_BATCH {
                let Some(front) = self.pending.peek() else {
                    break;
                };
                if front.seq > completed_seq {
                    break;
                }
                out[n] = self.pending.poll();
                n += 1;
            }
            if self.pending.is_empty() {
                self.max_seq = 0;
                return (n, false);
            }
            let more = self
                .pending
                .peek()
                .is_some_and(|front| front.seq <= completed_seq);
            return (n, more);
        }

        // Rare out-of-order path (concurrent multi-thread arming across a submission boundary):
        // scan once, collect ready entries up to batch cap, and preserve remaining entries.
        let total = self.pending.size_long() as usize;
        let mut more = false;
        let mut still_ordered = true;
        let mut prev_kept = 0u64;
        let mut has_kept = false;
        for _ in 0..total {
            let Some(entry) = self.pending.poll() else {
                break;
            };
            if entry.seq <= completed_seq {
                if n < DELIVER_BATCH {
                    out[n] = Some(entry);
                    n += 1;
                    continue;
                }
                more = true;
            }
            if has_kept && entry.seq < prev_kept {
                still_ordered = false;
            }
            prev_kept = entry.seq;
            has_kept = true;
            let _ = self.pending.offer(entry);
        }
        self.ordered = still_ordered;
        self.max_seq = if has_kept { prev_kept } else { 0 };
        (n, more)
    }
}

/// Non-blocking, lock-free retirement queue paired with a lane's timeline semaphore.
///
/// Thread safe (`Send + Sync`). Safe inside a `HotScope`.
pub struct RetireQueue {
    incoming_tx: Producer<PendingRetire, Multi>,
    /// Monotonic counter incremented after each `incoming_tx.offer` for Dekker wakeup pairing.
    incoming_epoch: AtomicU64,
    last_completed: AtomicU64,
    /// `0` while healthy; first non-zero failure status set by [`fail_all`](Self::fail_all).
    failed_status: AtomicI32,
    state: ClaimCell<RetireState>,
}

impl fmt::Debug for RetireQueue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetireQueue")
            .field(
                "last_completed",
                &self.last_completed.load(Ordering::Relaxed),
            )
            .field("failed_status", &self.failed_status.load(Ordering::Relaxed))
            .field(
                "incoming_epoch",
                &self.incoming_epoch.load(Ordering::Relaxed),
            )
            .finish()
    }
}

impl Default for RetireQueue {
    fn default() -> Self {
        Self::new()
    }
}

impl RetireQueue {
    /// Creates an empty retirement queue.
    pub fn new() -> Self {
        let queue = MpscQueue::new(64);
        let incoming_tx = queue.producer();
        let incoming_rx = queue.consumer();
        Self {
            incoming_tx,
            incoming_epoch: AtomicU64::new(0),
            last_completed: AtomicU64::new(0),
            failed_status: AtomicI32::new(0),
            state: ClaimCell::new(RetireState {
                incoming_rx,
                pending: PlainQueue::new(32),
                max_seq: 0,
                ordered: true,
            }),
        }
    }

    /// Arms `entry` to deliver status `0` once timeline sequence `entry.seq` completes, or
    /// immediately if `entry.seq` has already completed or the queue has failed.
    pub fn arm(&self, entry: PendingRetire) {
        let failed = self.failed_status.load(Ordering::Acquire);
        if failed != 0 {
            entry.target.deliver(failed);
            return;
        }
        let seq = entry.seq;
        if seq <= self.last_completed.load(Ordering::Acquire) {
            entry.target.deliver(0);
            return;
        }

        // Unbounded MPSC queue never refuses.
        let _ = self.incoming_tx.offer(entry);
        // `SeqCst` pairs with `drain_ready`'s `release_seq_cst` + `incoming_epoch.load(SeqCst)`.
        self.incoming_epoch.fetch_add(1, Ordering::SeqCst);
        if self.failed_status.load(Ordering::SeqCst) != 0
            || seq <= self.last_completed.load(Ordering::SeqCst)
        {
            self.drain_ready();
        }
    }

    /// Arms a [`RetireSlot`] at timeline `seq`.
    pub fn arm_slot(&self, seq: u64, slot: Arc<RetireSlot>) {
        self.arm(PendingRetire::slot(seq, slot));
    }

    /// Arms a [`RetireNotify`] callback at timeline `seq`.
    pub fn arm_notify(&self, seq: u64, notify: Arc<dyn RetireNotify>) {
        self.arm(PendingRetire::notify(seq, notify));
    }

    /// Advances completed watermark to `completed_seq` and delivers every pending entry with
    /// `seq <= completed_seq`.
    pub fn drain_completed(&self, completed_seq: u64) {
        self.last_completed
            .fetch_max(completed_seq, Ordering::SeqCst);
        self.drain_ready();
    }

    /// Marks the queue failed with non-zero `status` and immediately delivers all armed entries
    /// (and any future armed entries) with that status.
    pub fn fail_all(&self, status: i32) {
        let code = if status == 0 { POISONED_STATUS } else { status };
        let _ = self
            .failed_status
            .compare_exchange(0, code, Ordering::SeqCst, Ordering::SeqCst);
        self.drain_ready();
    }

    fn drain_ready(&self) {
        loop {
            let Some(mut guard) = self.state.try_claim() else {
                return;
            };
            let seen_epoch = self.incoming_epoch.load(Ordering::Acquire);
            guard.ingest();
            let failed = self.failed_status.load(Ordering::Acquire);
            let completed = self.last_completed.load(Ordering::Acquire);
            let mut batch: [Option<PendingRetire>; DELIVER_BATCH] = std::array::from_fn(|_| None);
            let (count, more_ready) = guard.pop_ready(completed, failed != 0, &mut batch);
            let status = if failed != 0 { failed } else { 0 };
            guard.release_seq_cst();

            for item in batch.into_iter().take(count) {
                if let Some(entry) = item {
                    entry.target.deliver(status);
                }
            }

            if more_ready
                || self.incoming_epoch.load(Ordering::SeqCst) != seen_epoch
                || self.last_completed.load(Ordering::SeqCst) > completed
                || (failed == 0 && self.failed_status.load(Ordering::SeqCst) != 0)
            {
                continue;
            }
            break;
        }
    }
}
