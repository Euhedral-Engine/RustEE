//! Lock-free event slot pool, pre-work reservations, and reference-counted pins.

use std::fmt;

use euhedral_data_structures::pool::FreeIndexStack;

use crate::GpuError;
use crate::sync::{AtomicU32, AtomicU64, Ordering};

use super::EventQuery;
use super::slot::{AcquireOutcome, EventSlot, FreeSlots};

/// Lock-free pool of reusable event slots numbered by monotonic sequence values (`1, 2, 3, ...`).
///
/// Callers reserve a slot ahead of work submission via [`reserve`](Self::reserve), record the
/// backend event via [`SlotReservation::record`], advance completions in sequence order via
/// [`scan`](Self::scan), and protect in-flight slots during cross-lane waits via
/// [`pin`](Self::pin).
///
/// Thread safe (`Send + Sync`): all operations are lock-free and never wait on another thread or
/// device.
pub struct EventPool {
    free: FreeSlots,
    slots: Box<[EventSlot]>,
    active_slot: Box<[AtomicU32]>,
    active_seq: Box<[AtomicU64]>,
    next_seq: AtomicU64,
    issued: AtomicU64,
    done: AtomicU64,
}

impl EventPool {
    /// Creates a pool managing `slots` reusable event slots (`0..slots`).
    ///
    /// # Errors
    ///
    /// Returns [`GpuError::Invalid`] when `slots == 0` or `slots > FreeIndexStack::MAX_CAPACITY`.
    pub fn new(slots: usize) -> Result<Self, GpuError> {
        let max = FreeIndexStack::MAX_CAPACITY as usize;
        if slots == 0 || slots > max {
            return Err(GpuError::Invalid(format!(
                "event pool slot count must be in 1..={max}, got {slots}"
            )));
        }
        let capacity =
            u32::try_from(slots).expect("validated against FreeIndexStack::MAX_CAPACITY");
        let free = FreeSlots::new_full(capacity)?;
        Ok(Self {
            free,
            slots: (0..slots).map(|_| EventSlot::new()).collect(),
            active_slot: (0..slots).map(|_| AtomicU32::new(0)).collect(),
            active_seq: (0..slots).map(|_| AtomicU64::new(0)).collect(),
            next_seq: AtomicU64::new(0),
            issued: AtomicU64::new(0),
            done: AtomicU64::new(0),
        })
    }

    /// Returns the fixed number of event slots in this pool.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.free.capacity()
    }

    /// Returns the highest sequence number published by [`SlotReservation::record`].
    #[inline]
    pub fn issued(&self) -> u64 {
        self.issued.load(Ordering::Acquire)
    }

    /// Returns the highest sequence number known complete.
    #[inline]
    pub fn done(&self) -> u64 {
        self.done.load(Ordering::Acquire)
    }

    /// Reserves a free event slot ahead of work submission.
    ///
    /// If no slot is immediately available, calls `scan` once to reclaim completed events and
    /// retries once. Returns `Err(GpuError::Busy)` with no side effects if the pool is still full.
    /// No sequence number is allocated until [`SlotReservation::record`] succeeds; dropping or
    /// cancelling the reservation returns the slot immediately.
    pub fn reserve(&self, scan: impl FnOnce()) -> Result<SlotReservation<'_>, GpuError> {
        let slot = match self.free.pop() {
            Some(idx) => idx,
            None => {
                scan();
                match self.free.pop() {
                    Some(idx) => idx,
                    None => return Err(GpuError::Busy),
                }
            }
        };
        Ok(SlotReservation {
            pool: self,
            slot: slot as usize,
            active: true,
        })
    }

    /// Advances [`done`](Self::done) over completed events in sequence order, calling `query(slot)`
    /// for each live sequence up to the [`issued`](Self::issued) snapshot at entry.
    ///
    /// Returns `Some(code)` if `query` reports [`EventQuery::Failed`], stopping the walk
    /// immediately; returns `None` otherwise. While `query(slot)` runs, `slot` is pinned so it
    /// cannot be reclaimed or re-recorded concurrently.
    pub fn scan(&self, mut query: impl FnMut(usize) -> EventQuery) -> Option<i32> {
        let issued = self.issued.load(Ordering::Acquire);
        let mut done = self.done.load(Ordering::Acquire);
        while done < issued {
            let value = done + 1;
            let ring_idx = self.ring_index(value);
            let seen_seq = self.active_seq[ring_idx].load(Ordering::Acquire);
            if seen_seq < value {
                break;
            }
            if seen_seq > value {
                done = self.done.load(Ordering::Acquire).max(value);
                continue;
            }
            let slot_idx = self.active_slot[ring_idx].load(Ordering::Relaxed) as usize;
            let Some(pin) = self.acquire_slot(slot_idx, value) else {
                let refreshed = self.done.load(Ordering::Acquire);
                if refreshed >= value {
                    done = refreshed;
                    continue;
                }
                break;
            };
            match query(pin.slot()) {
                EventQuery::Pending => {
                    drop(pin);
                    break;
                }
                EventQuery::Failed(code) => {
                    drop(pin);
                    return Some(code);
                }
                EventQuery::Done => {
                    match self.done.compare_exchange(
                        value - 1,
                        value,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            // Exactly one scanner wins `value - 1 -> value` and drops the pool's
                            // owner reference.
                            self.release_slot(slot_idx);
                            drop(pin);
                            done = value;
                        }
                        Err(actual) => {
                            drop(pin);
                            done = actual;
                        }
                    }
                }
            }
        }
        None
    }

    /// Acquires a pin on the slot holding sequence `value`, preventing slot reuse until the
    /// returned [`EventPin`] drops.
    ///
    /// Returns `None` when `value == 0`, when `value` has already completed, or when `value` has
    /// not been published.
    pub fn pin(&self, value: u64) -> Option<EventPin<'_>> {
        if value == 0 || value <= self.done.load(Ordering::Acquire) {
            return None;
        }
        let ring_idx = self.ring_index(value);
        if self.active_seq[ring_idx].load(Ordering::Acquire) != value {
            return None;
        }
        let slot_idx = self.active_slot[ring_idx].load(Ordering::Relaxed) as usize;
        self.acquire_slot(slot_idx, value)
    }

    #[inline]
    fn ring_index(&self, seq: u64) -> usize {
        ((seq - 1) % self.slots.len() as u64) as usize
    }

    fn acquire_slot(&self, slot_idx: usize, expected_seq: u64) -> Option<EventPin<'_>> {
        match self.slots[slot_idx].try_acquire(expected_seq) {
            AcquireOutcome::Acquired => Some(EventPin {
                pool: self,
                slot: slot_idx,
            }),
            AcquireOutcome::NotLive | AcquireOutcome::NotMatching => None,
            AcquireOutcome::ReleasedLast => {
                self.return_free_slot(slot_idx);
                None
            }
        }
    }

    fn release_slot(&self, slot_idx: usize) {
        if self.slots[slot_idx].release() {
            self.return_free_slot(slot_idx);
        }
    }

    fn return_free_slot(&self, slot_idx: usize) {
        let returned = self.free.push(slot_idx as u32);
        debug_assert!(returned, "event pool slot {slot_idx} returned twice");
    }
}

impl fmt::Debug for EventPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EventPool")
            .field("capacity", &self.capacity())
            .field("issued", &self.issued())
            .field("done", &self.done())
            .finish()
    }
}

/// Exclusive reservation of one free slot in an [`EventPool`].
///
/// Record the backend event with [`record`](Self::record), or release the slot without consuming a
/// sequence number by calling [`cancel`](Self::cancel) or dropping the reservation.
#[must_use = "record the reservation or cancel it explicitly"]
pub struct SlotReservation<'a> {
    pool: &'a EventPool,
    slot: usize,
    active: bool,
}

impl SlotReservation<'_> {
    /// Returns the reserved slot index in `0..pool.capacity()`.
    #[inline]
    pub fn slot(&self) -> usize {
        self.slot
    }

    /// Returns the reserved slot to the pool without allocating a sequence number.
    pub fn cancel(mut self) {
        if self.active {
            self.active = false;
            self.pool.return_free_slot(self.slot);
        }
    }

    /// Runs `record(slot)` to record the backend event and, on `Ok(())`, assigns and publishes the
    /// next monotonic sequence number.
    ///
    /// If `record` returns `Err` (or unwinds), the slot returns immediately to the pool and no
    /// sequence number is consumed.
    pub fn record(
        mut self,
        record: impl FnOnce(usize) -> Result<(), GpuError>,
    ) -> Result<u64, GpuError> {
        let slot = self.slot;
        record(slot)?;
        self.active = false;
        // AcqRel chains sequence allocations so wrap-around writes to `active_slot`/`active_seq`
        // happen-after the prior cycle's completion and slot return.
        let seq = self.pool.next_seq.fetch_add(1, Ordering::AcqRel) + 1;
        self.pool.slots[slot].publish(seq);
        let ring_idx = self.pool.ring_index(seq);
        self.pool.active_slot[ring_idx].store(slot as u32, Ordering::Relaxed);
        self.pool.active_seq[ring_idx].store(seq, Ordering::Release);
        self.pool.issued.fetch_max(seq, Ordering::Release);
        Ok(seq)
    }
}

impl Drop for SlotReservation<'_> {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            self.pool.return_free_slot(self.slot);
        }
    }
}

impl fmt::Debug for SlotReservation<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SlotReservation")
            .field("slot", &self.slot)
            .field("active", &self.active)
            .finish()
    }
}

/// Guard keeping an [`EventPool`] slot from being reclaimed or re-recorded while in use.
///
/// Dropping the guard decrements the slot's reference count and returns the slot to the pool if no
/// references remain.
pub struct EventPin<'a> {
    pool: &'a EventPool,
    slot: usize,
}

impl EventPin<'_> {
    /// Returns the pinned slot index in `0..pool.capacity()`.
    #[inline]
    pub fn slot(&self) -> usize {
        self.slot
    }
}

impl Drop for EventPin<'_> {
    fn drop(&mut self) {
        self.pool.release_slot(self.slot);
    }
}

impl fmt::Debug for EventPin<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EventPin")
            .field("slot", &self.slot)
            .finish()
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/event_pool/pool.rs"]
mod tests;
