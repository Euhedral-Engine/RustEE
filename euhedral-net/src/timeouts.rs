//! The timeout events of one source: a plain heap ordered by deadline.
//!
//! A source arms a deadline with an event, and a visit pops what is due. Cancelling is the owner's: it forgets the
//! generation [`arm`](Timeouts::arm) returned, and an event of a generation it no longer holds is ignored when it
//! reaches the top. Plain state: only the holder of the source's key touches it.

use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::time::Instant;

struct Entry<E> {
    at: Instant,
    generation: u64,
    event: E,
}

impl<E> PartialEq for Entry<E> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl<E> Eq for Entry<E> {}

impl<E> PartialOrd for Entry<E> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<E> Ord for Entry<E> {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.at, self.generation).cmp(&(other.at, other.generation))
    }
}

/// A min-heap of `(deadline, event)`; equal deadlines come out in the order they were armed.
pub(crate) struct Timeouts<E> {
    heap: BinaryHeap<Reverse<Entry<E>>>,
    next_generation: u64,
}

impl<E> Timeouts<E> {
    pub(crate) fn new() -> Self {
        Self {
            heap: BinaryHeap::new(),
            next_generation: 0,
        }
    }

    /// Arms `event_of(generation)` for `at` and returns the generation, which is never reused.
    pub(crate) fn arm(&mut self, at: Instant, event_of: impl FnOnce(u64) -> E) -> u64 {
        let generation = self.next_generation;
        self.next_generation += 1;
        self.heap.push(Reverse(Entry {
            at,
            generation,
            event: event_of(generation),
        }));
        generation
    }

    /// The earliest deadline, if any is armed.
    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.heap.peek().map(|Reverse(entry)| entry.at)
    }

    /// The event of the earliest deadline at or before `now`.
    pub(crate) fn pop_due(&mut self, now: Instant) -> Option<E> {
        if self.next_deadline()? > now {
            return None;
        }
        self.heap.pop().map(|Reverse(entry)| entry.event)
    }
}

#[cfg(test)]
#[path = "../tests/unit/timeouts.rs"]
mod tests;
