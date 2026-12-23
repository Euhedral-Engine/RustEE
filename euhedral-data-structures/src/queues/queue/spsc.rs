//! Single-producer and single-consumer handle operations.

use super::{Consumer, Producer, Single, Sink, SlotStorage};

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Single, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Appends `item`. If the producer sees no free slot, a bounded queue may return
    /// `Err(item)` with the original item unchanged. A consumer may still be publishing
    /// free space or may free it after the check.
    /// On an unbounded queue, a normal return is always `Ok(())`. If the producer sees no
    /// usable slot, the queue may grow even if space exists or opens before linking.
    #[inline]
    pub fn offer(&mut self, item: T) -> Result<(), T> {
        // SAFETY: this is the only live single-producer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sp_offer(item) }
    }

    /// Moves a prefix of `items` into the queue and returns the number moved.
    /// A bounded queue may stop when the producer sees no free slot, leaving the remaining
    /// items in order. A consumer may still be publishing free space or may free it later.
    /// An unbounded queue may grow when the producer sees no usable slot. On normal
    /// return it takes all the items and returns the original length.
    #[inline]
    pub fn fill(&mut self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.sp_fill(items) }
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` at an unpublished front even if a later item is ready.
    #[inline]
    pub fn poll(&mut self) -> Option<T> {
        // SAFETY: this is the only live single-consumer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sc_poll() }
    }

    /// Borrows the first item if it has been published, leaving it queued.
    /// Returns `None` at an unpublished front even if a later item is ready.
    /// The borrow ends before the next poll or drain.
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        // SAFETY: as for `poll`; the returned borrow keeps `&mut self` alive, so nothing can consume it.
        unsafe { self.core.sc_peek() }
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item.
    /// Publishes progress at chunk crossings and when each batch ends.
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
