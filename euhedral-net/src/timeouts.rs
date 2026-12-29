//! The timeout events of one source: a plain heap ordered by deadline.
//!
//! A source arms a deadline with an event, and a visit pops what is due. The owner cancels with the [`Timer`]
//! [`arm`](Timeouts::arm) returned, which takes the entry and its event out at once; an owner that only forgets the
//! generation instead ignores the event when it reaches the top. Plain state: only the holder of the source's key
//! touches it.

use std::collections::TryReserveError;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use euhedral_data_structures::collections::{IndexedHeap, Slab};

static NEXT_QUEUE_ID: AtomicU64 = AtomicU64::new(0);

/// What [`Timeouts::arm`] returns: the generation, which is never reused, and where the entry lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timer {
    /// Monotonic generation token distinguishing this timer from any later reuse of the same slot.
    pub generation: u64,
    slot: usize,
    queue_id: u64,
}

impl Timer {
    /// Returns this timer's generation token.
    #[inline]
    pub const fn generation(&self) -> u64 {
        self.generation
    }
}

/// A min-heap of `(deadline, event)`; equal deadlines come out in the order they were armed. The heap holds only
/// the deadline and the arming order: the event waits in a slab under the same slot.
pub struct Timeouts<E> {
    due: IndexedHeap<(Instant, u64)>,
    events: Slab<E>,
    next_generation: Option<u64>,
    queue_id: u64,
    limit: Option<usize>,
}

/// A timeout slot could not be reserved.
#[derive(Debug)]
pub enum TimeoutCapacityError {
    /// The requested slots exceed the configured limit.
    Limit(usize),
    /// Storage could not be reserved.
    Allocation(TryReserveError),
}

impl fmt::Display for TimeoutCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(limit) => write!(f, "timeout capacity is limited to {limit}"),
            Self::Allocation(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl std::error::Error for TimeoutCapacityError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Limit(_) => None,
            Self::Allocation(err) => Some(err),
        }
    }
}

impl<E> Default for Timeouts<E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<E> fmt::Debug for Timeouts<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Timeouts")
            .field("len", &self.len())
            .field("next_deadline", &self.next_deadline())
            .finish()
    }
}

impl<E> Timeouts<E> {
    /// Creates an empty timeout heap.
    pub fn new() -> Self {
        Self {
            due: IndexedHeap::new(),
            events: Slab::new(),
            next_generation: Some(0),
            queue_id: NEXT_QUEUE_ID
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .expect("Timeouts identity counter exhausted"),
            limit: None,
        }
    }

    /// Allocates a timeout heap with a hard bound on pending timers.
    pub fn with_capacity(capacity: usize) -> Result<Self, TimeoutCapacityError> {
        let mut timeouts = Self::new();
        timeouts.reserve_slots(capacity)?;
        timeouts.limit = Some(capacity);
        Ok(timeouts)
    }

    /// Reserves room to keep at least `capacity` timers concurrently armed.
    pub fn reserve_slots(&mut self, capacity: usize) -> Result<(), TimeoutCapacityError> {
        if let Some(limit) = self.limit
            && capacity > limit
        {
            return Err(TimeoutCapacityError::Limit(limit));
        }
        self.due
            .reserve_slots(capacity)
            .map_err(TimeoutCapacityError::Allocation)?;
        self.events
            .reserve(capacity.saturating_sub(self.events.len()))
            .map_err(TimeoutCapacityError::Allocation)
    }

    /// Arms `event_of(generation)` for `at`, or returns the uncalled factory if capacity or generations are exhausted.
    pub fn arm<F: FnOnce(u64) -> E>(&mut self, at: Instant, event_of: F) -> Result<Timer, F> {
        if self.next_generation.is_none() {
            return Err(event_of);
        }
        let Some(needed) = self.len().checked_add(1) else {
            return Err(event_of);
        };
        if needed > self.capacity() && self.reserve_slots(needed).is_err() {
            return Err(event_of);
        }
        self.arm_reserved(at, event_of)
    }

    /// Arms only from already reserved capacity.
    pub(crate) fn arm_reserved<F: FnOnce(u64) -> E>(
        &mut self,
        at: Instant,
        event_of: F,
    ) -> Result<Timer, F> {
        if self.len() >= self.capacity() {
            return Err(event_of);
        }
        let Some(generation) = self.next_generation else {
            return Err(event_of);
        };
        self.next_generation = generation.checked_add(1);
        let Ok(slot) = self.events.insert(event_of(generation)) else {
            unreachable!("timer slot has already been reserved");
        };
        let pushed = self.due.push(slot, (at, generation));
        debug_assert!(pushed.is_ok(), "a slab slot is in the heap once");
        Ok(Timer {
            generation,
            slot,
            queue_id: self.queue_id,
        })
    }

    fn capacity(&self) -> usize {
        self.due.slot_capacity().min(self.events.capacity())
    }

    /// Takes the event of `timer` out if it is still armed: false for a foreign, fired, or cancelled timer.
    pub fn cancel(&mut self, timer: Timer) -> bool {
        if timer.queue_id != self.queue_id {
            return false;
        }
        if self
            .due
            .get(timer.slot)
            .is_none_or(|&(_, live)| live != timer.generation)
        {
            return false;
        }
        self.due.remove(timer.slot);
        self.events.remove(timer.slot);
        true
    }

    /// The earliest deadline, if any is armed.
    pub fn next_deadline(&self) -> Option<Instant> {
        self.due.peek().map(|(_, &(at, _))| at)
    }

    /// The event of the earliest deadline at or before `now`.
    pub fn pop_due(&mut self, now: Instant) -> Option<E> {
        if self.next_deadline()? > now {
            return None;
        }
        let (slot, _) = self.due.pop()?;
        self.events.remove(slot)
    }

    /// Returns the number of armed timers.
    #[inline]
    pub fn len(&self) -> usize {
        self.due.len()
    }

    /// Returns `true` when no timers are armed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.due.is_empty()
    }
}

#[cfg(test)]
#[path = "../tests/unit/timeouts.rs"]
mod tests;
