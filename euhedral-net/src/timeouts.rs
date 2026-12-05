//! The timeout events of one source: a plain heap ordered by deadline.
//!
//! A source arms a deadline with an event, and a visit pops what is due. The owner cancels with the [`Timer`]
//! [`arm`](Timeouts::arm) returned, which takes the entry and its event out at once; an owner that only forgets the
//! generation instead ignores the event when it reaches the top. Plain state: only the holder of the source's key
//! touches it.

use std::time::Instant;

use euhedral_data_structures::collections::{IndexedHeap, Slab};

/// What [`Timeouts::arm`] returns: the generation, which is never reused, and where the entry lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Timer {
    pub(crate) generation: u64,
    slot: usize,
}

/// A min-heap of `(deadline, event)`; equal deadlines come out in the order they were armed. The heap holds only
/// the deadline and the arming order: the event waits in a slab under the same slot.
pub(crate) struct Timeouts<E> {
    due: IndexedHeap<(Instant, u64)>,
    events: Slab<E>,
    next_generation: u64,
}

impl<E> Timeouts<E> {
    pub(crate) fn new() -> Self {
        Self {
            due: IndexedHeap::new(),
            events: Slab::new(),
            next_generation: 0,
        }
    }

    /// Arms `event_of(generation)` for `at`; the generation is never reused.
    pub(crate) fn arm(&mut self, at: Instant, event_of: impl FnOnce(u64) -> E) -> Timer {
        let generation = self.next_generation;
        self.next_generation += 1;
        let slot = self.events.insert(event_of(generation));
        let pushed = self.due.push(slot, (at, generation));
        debug_assert!(pushed.is_ok(), "a slab slot is in the heap once");
        Timer { generation, slot }
    }

    /// Takes the event of `timer` out if it is still armed: false once it came out or was cancelled.
    pub(crate) fn cancel(&mut self, timer: Timer) -> bool {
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
    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.due.peek().map(|(_, &(at, _))| at)
    }

    /// The event of the earliest deadline at or before `now`.
    pub(crate) fn pop_due(&mut self, now: Instant) -> Option<E> {
        if self.next_deadline()? > now {
            return None;
        }
        let (slot, _) = self.due.pop()?;
        self.events.remove(slot)
    }
}

#[cfg(test)]
#[path = "../tests/unit/timeouts.rs"]
mod tests;
