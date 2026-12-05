//! A bounded drain of a source's queue: what was queued when the visit began, and no more.

use euhedral_data_structures::queues::{Consumer, Single};

/// The events a visit may take from one queue: the count read when the drain was made. An event posted while the
/// visit runs waits for the next one, so a stream of posts cannot hold the rest of the visit (a due timeout) back.
/// Plain state: the holder of the queue's consumer owns it.
pub(crate) struct Drain {
    left: u64,
}

impl Drain {
    /// A drain of what `queue` holds now.
    pub(crate) fn of<E>(queue: &Consumer<E, Single>) -> Self {
        Self {
            left: queue.size_long(),
        }
    }

    /// The next event of the drain, or `None` once the drain is spent or the queue is empty.
    pub(crate) fn next<E>(&mut self, queue: &mut Consumer<E, Single>) -> Option<E> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let event = queue.poll();
        if event.is_none() {
            self.left = 0;
        }
        event
    }
}

#[cfg(test)]
#[path = "../tests/unit/drain.rs"]
mod tests;
