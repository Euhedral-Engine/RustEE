//! Single-producer and single-consumer handle operations.

use super::{Consumer, Producer, Queue, Role, Single, Sink, SlotStorage};

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Single, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

impl<T, C: Role, S: SlotStorage<T>> Queue<T, Single, C, S> {
    /// Takes the single producer if no live handle owns it.
    pub fn try_producer(&self) -> Option<Producer<T, Single, S>> {
        self.try_issue_producer()
    }
}

impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Single, S> {
    /// Takes the single consumer if no live handle owns it.
    pub fn try_consumer(&self) -> Option<Consumer<T, Single, S>> {
        self.try_issue_consumer()
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&mut self, item: T) -> Result<(), T> {
        // SAFETY: this is the only live single-producer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sp_offer(item) }
    }

    /// Moves items from the front of `items` into the queue and returns how many it took. Items it
    /// could not take (a bounded queue filled up) stay in `items`, in order.
    #[inline]
    pub fn fill(&mut self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.sp_fill(items) }
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Removes and returns the first item if it has been published.
    #[inline]
    pub fn poll(&mut self) -> Option<T> {
        // SAFETY: this is the only live single-consumer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sc_poll() }
    }

    /// Borrows the first item if it has been published. The borrow ends before the next poll or drain.
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        // SAFETY: as for `poll`; the returned borrow keeps `&mut self` alive, so nothing can consume it.
        unsafe { self.core.sc_peek() }
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item.
    #[inline]
    pub fn drain(&mut self, mut consume: impl FnMut(T), limit: u64) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_drain(&mut consume, &mut |_| false, limit) }
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    pub fn drain_all(&mut self, consume: impl FnMut(T)) -> u64 {
        self.drain(consume, u64::MAX)
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    pub fn drain_while(
        &mut self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_drain(&mut consume, &mut stop, limit) }
    }

    /// Removes items in FIFO order until a drain makes no progress.
    /// An unpublished front item can leave later items queued.
    pub fn clear(&mut self) {
        while self.drain_all(drop) > 0 {}
    }

    /// Moves up to `limit` elements in FIFO order into `sink` and returns how many moved.
    /// Stops at an unavailable front item or a sink refusal. A refused item stays at the front.
    #[inline]
    pub fn drain_to(&mut self, sink: &mut impl Sink<T>, limit: u64) -> u64 {
        self.drain_to_inspect(sink, |_| {}, limit)
    }

    /// Like [`drain_to`](Self::drain_to), calling `inspect` on each element just before it is pushed.
    /// An element the sink rejects has been inspected already and is inspected again on the next call.
    #[inline]
    pub fn drain_to_inspect(
        &mut self,
        sink: &mut impl Sink<T>,
        mut inspect: impl FnMut(&T),
        limit: u64,
    ) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_transfer(sink, &mut inspect, limit) }
    }
}
