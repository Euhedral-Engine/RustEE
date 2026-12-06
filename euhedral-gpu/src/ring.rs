//! The marker ring of a lane: a lock-free protocol for any number of threads to make markers on one stream, order
//! behind them from other lanes, and learn which completed. It touches no driver; the backend does the recording and
//! the querying through closures.
//!
//! A lane's markers are numbered 1, 2, 3, ...; marker `v` is recorded in slot `v % n` of a ring of `n` events. The
//! state any thread may touch is atomic, and only that state:
//!
//! - **`claimed`** is the highest number handed out. A marker's number is claimed by compare-and-set, after checking
//!   that the slot's previous record (marker `v - n`) completed, so no two threads ever share a slot.
//! - **`recorded[slot]`** is set, with release ordering, once the claimant's record call returned: `(v << 1) | skipped`.
//!   A claimant that gives its number up (the driver refused the record, or the claim was dropped before the work it
//!   was for) stores it as **skipped**, a hole nobody was given.
//! - **`done`** is the highest number known complete, advanced by whoever scans. A scan walks the numbers after `done`
//!   in order and stops at the first it cannot vouch for: a number whose entry is not stored yet (its claimant is still
//!   inside the record call, and the slot holds an older number's record, which must not be mistaken for it), or one
//!   whose event is not complete. So a number is never counted complete ahead of one before it, and no thread waits for
//!   another: a scan that finds a claimant mid-record stops, and the next scan goes on.
//!
//! **A refusal comes before the work.** A number is claimed ([`MarkerRing::reserve`]) *ahead* of the work it follows, as
//! Java opens a stage's marker before the stage submits, and the only refusal (`Busy`: the ring is full, or an awaiter
//! holds the slot) is answered then. Recording the marker afterwards ([`Claim::record`]) is never refused, so a stage
//! that is told to retry has submitted nothing. A number claimed and not yet recorded holds up the completion count of the
//! numbers after it, and no more.
//!
//! A marker records *after all the work submitted so far on the stream*, which may include another thread's work: that
//! only over-waits. The driver serializes the calls it gets on one stream; the ring keeps their numbers consistent.
//!
//! Awaiters meet the claimants in a Dekker handshake (see [`SlotPins`]): an awaiter that found marker `v` incomplete
//! must enqueue its wait on the slot while it still holds `v`'s record.

#![cfg_attr(
    not(any(feature = "cuda", test)),
    allow(dead_code, reason = "the CUDA backend uses the ring")
)]

use crate::GpuError;
use crate::sync::{AtomicU32, AtomicU64, Ordering};

/// What a query of one marker's event found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Query {
    /// The marker's work completed.
    Done,
    /// It is still to run.
    Pending,
    /// The query failed with this backend code: the walk stops.
    Failed(i32),
}

/// Keeps a marker slot from being re-recorded under an awaiter, without a lock.
///
/// Value `v` is recorded in slot `v % n`; a claimant may record `v + n` there once `v` is complete. An awaiter of `v`
/// that has found `v` incomplete must enqueue its wait on the slot's event *while the slot still holds `v`'s record*,
/// or it would wait for the later value `v + n`, which can deadlock. The two sides meet in a Dekker handshake of
/// sequentially consistent operations:
/// - a **claimant** announces the value it is about to record (`reserved = max(reserved, w)`) and then reads the slot's
///   pin count: a pinned slot is not recorded over until the pin drops;
/// - an **awaiter** raises the slot's pin count and then reads `reserved`: if a claimant is already past `v`
///   (`reserved >= v + n`) the slot is being (or has been) re-recorded, which happens only when `v` is complete, so
///   there is nothing to wait for and the pin is dropped.
///
/// Whichever of the two reads comes second sees the other's write, so an awaiter that keeps its pin always has the slot
/// as `v` left it, until it lowers the pin after its wait is enqueued. A pin is held for one driver call.
#[derive(Debug)]
struct SlotPins {
    pins: Box<[AtomicU32]>,
    reserved: AtomicU64,
}

/// A raised pin on a marker slot; lowers it on drop.
pub(crate) struct Pin<'a>(&'a AtomicU32);

impl Drop for Pin<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

/// See the [module documentation](self).
#[derive(Debug)]
pub(crate) struct MarkerRing {
    claimed: AtomicU64,
    done: AtomicU64,
    /// Per slot: `(v << 1) | skipped` of the number whose record call last finished there.
    recorded: Box<[AtomicU64]>,
    pins: SlotPins,
}

impl MarkerRing {
    /// A ring of `slots` markers (at least one).
    pub(crate) fn new(slots: usize) -> Self {
        assert!(slots > 0, "a ring has a slot");
        Self {
            claimed: AtomicU64::new(0),
            done: AtomicU64::new(0),
            recorded: (0..slots).map(|_| AtomicU64::new(0)).collect(),
            pins: SlotPins {
                pins: (0..slots).map(|_| AtomicU32::new(0)).collect(),
                reserved: AtomicU64::new(0),
            },
        }
    }

    pub(crate) fn slots(&self) -> u64 {
        self.recorded.len() as u64
    }

    /// The slot marker `value` is recorded in.
    pub(crate) fn slot(&self, value: u64) -> usize {
        (value % self.slots()) as usize
    }

    /// The highest number claimed: the markers issued, some perhaps still being recorded.
    pub(crate) fn claimed(&self) -> u64 {
        self.claimed.load(Ordering::Acquire)
    }

    /// The highest number known complete.
    pub(crate) fn done(&self) -> u64 {
        self.done.load(Ordering::Acquire)
    }

    /// Claims the number of the next marker, ahead of the work it will follow: `Err(Busy)` (retry; this never waits for
    /// the device) when every slot holds a marker that has not completed, or an awaiter holds the next slot. `scan` is
    /// called once if the ring looks full, to learn of completions before refusing.
    ///
    /// A refusal is the only failure, and it comes before the caller submits anything: a [`Claim`] is recorded
    /// afterwards ([`Claim::record`]) and cannot be refused. Dropping a claim unrecorded gives its number up as a hole.
    pub(crate) fn reserve(&self, scan: impl FnOnce()) -> Result<Claim<'_>, GpuError> {
        let n = self.slots();
        let mut scan = Some(scan);
        let value = loop {
            let claimed = self.claimed.load(Ordering::Acquire);
            let value = claimed + 1;
            if value > n && value - n > self.done.load(Ordering::Acquire) {
                if let Some(scan) = scan.take() {
                    scan();
                }
                if value - n > self.done.load(Ordering::Acquire) {
                    return Err(GpuError::Busy);
                }
            }
            // An awaiter that holds the slot: the claim is refused now, before the caller's work, not after it.
            if self.pins.pins[self.slot(value)].load(Ordering::SeqCst) != 0 {
                return Err(GpuError::Busy);
            }
            if self
                .claimed
                .compare_exchange(claimed, value, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                break value;
            }
        };
        // The slot's previous marker completed (checked above): an awaiter that comes now sees this and waits for nothing.
        self.pins.reserved.fetch_max(value, Ordering::SeqCst);
        // The model checker does not order SeqCst accesses against each other, which this handshake relies on: a fence
        // stands in for it (see `SlotPins`).
        #[cfg(loom)]
        loom::sync::atomic::fence(Ordering::SeqCst);
        Ok(Claim {
            ring: self,
            value,
            recorded: false,
        })
    }

    /// Makes the next marker: [`reserve`](Self::reserve) and [`record`](Claim::record) in one step.
    #[cfg(test)]
    pub(crate) fn mark(
        &self,
        scan: impl FnOnce(),
        record: impl FnOnce(usize) -> Result<(), GpuError>,
    ) -> Result<u64, GpuError> {
        self.reserve(scan)?.record(record)
    }

    /// Stores number `value`'s entry: from here a scan can vouch for it.
    fn store_entry(&self, value: u64, skipped: bool) {
        self.recorded[self.slot(value)].store((value << 1) | u64::from(skipped), Ordering::Release);
    }

    /// Advances `done` over the markers that completed, asking `query(slot)` about each in order. Returns the code of a
    /// failed query, which stopped the walk.
    pub(crate) fn scan(&self, mut query: impl FnMut(usize) -> Query) -> Option<i32> {
        let claimed = self.claimed.load(Ordering::Acquire);
        let mut done = self.done.load(Ordering::Acquire);
        let mut failed = None;
        while done < claimed {
            let value = done + 1;
            let raw = self.recorded[self.slot(value)].load(Ordering::Acquire);
            let (entry, skipped) = (raw >> 1, raw & 1 == 1);
            // An entry of an older number: the claimant of `value` is still recording, and the event holds the older
            // number's record. Stop; the next scan goes on.
            if entry < value {
                break;
            }
            // An entry of a later number: the slot was claimed again, which happens only once `value` completed. A
            // skipped number has no event.
            if entry > value || skipped {
                done = value;
                continue;
            }
            match query(self.slot(value)) {
                Query::Done => done = value,
                Query::Pending => break,
                Query::Failed(code) => {
                    failed = Some(code);
                    break;
                }
            }
        }
        self.done.fetch_max(done, Ordering::AcqRel);
        failed
    }

    /// An awaiter of marker `value`, which it found incomplete. `Some(pin)`: the slot holds `value`'s record until the
    /// pin drops. `None`: a claimant has started re-recording the slot, so `value` is complete and needs no wait.
    pub(crate) fn pin(&self, value: u64) -> Option<Pin<'_>> {
        let slot = &self.pins.pins[self.slot(value)];
        slot.fetch_add(1, Ordering::SeqCst);
        // As in `reserve`: the model checker needs the fence for the order the handshake relies on.
        #[cfg(loom)]
        loom::sync::atomic::fence(Ordering::SeqCst);
        if self.pins.reserved.load(Ordering::SeqCst) >= value + self.slots() {
            slot.fetch_sub(1, Ordering::SeqCst);
            return None;
        }
        Some(Pin(slot))
    }
}

/// A marker number claimed ahead of the work it will follow (Java's marker opened before the stage submits). Record it
/// once the work is in; dropped without recording, it is given up as a hole nobody was handed.
#[derive(Debug)]
pub(crate) struct Claim<'a> {
    ring: &'a MarkerRing,
    value: u64,
    recorded: bool,
}

impl Claim<'_> {
    #[cfg(test)]
    pub(crate) fn value(&self) -> u64 {
        self.value
    }

    /// Has `record(slot)` record the marker's event after the work submitted so far, and stores its entry. Never
    /// refused: a pin an awaiter placed before the claim is waited out (it is held for one driver call). An `Err` from
    /// `record` gives the number up and is returned.
    pub(crate) fn record(
        mut self,
        record: impl FnOnce(usize) -> Result<(), GpuError>,
    ) -> Result<u64, GpuError> {
        let ring = self.ring;
        let slot = ring.slot(self.value);
        while ring.pins.pins[slot].load(Ordering::SeqCst) != 0 {
            #[cfg(loom)]
            loom::thread::yield_now();
            #[cfg(not(loom))]
            #[allow(
                clippy::disallowed_methods,
                reason = "JAVA-BACKOFF: the wait is for an awaiter inside one driver call, as Java's `SpinWait` waits for a peer's short step"
            )]
            std::hint::spin_loop();
        }
        self.recorded = true;
        match record(slot) {
            Ok(()) => {
                ring.store_entry(self.value, false);
                Ok(self.value)
            }
            Err(error) => {
                ring.store_entry(self.value, true);
                Err(error)
            }
        }
    }
}

impl Drop for Claim<'_> {
    fn drop(&mut self) {
        if !self.recorded {
            self.ring.store_entry(self.value, true);
        }
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../tests/unit/ring.rs"]
mod tests;

/// The ring's handshakes under every interleaving the memory model allows.
#[cfg(all(loom, test))]
#[path = "../tests/unit/ring_loom.rs"]
mod loom_tests;
