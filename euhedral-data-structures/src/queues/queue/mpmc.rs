//! Multi-producer and multi-consumer handle operations.

use super::{Consumer, Multi, Producer, Queue, Role, Sink, SlotStorage};
use std::sync::Arc;

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Multi, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Multi, S> {
    /// Caps how many elements one consumer takes per lock hold. A `drain` above the cap releases the
    /// lock between batches so other consumers can interleave.
    ///
    /// # Panics
    ///
    /// Panics if `batch` is zero, or if a producer or consumer handle has already been created.
    pub fn with_max_consume_batch(mut self, batch: u64) -> Self {
        assert!(batch > 0, "max consume batch must be positive");
        Arc::get_mut(&mut self.core)
            .expect("configure the queue before creating its handles")
            .set_max_consume_batch(batch);
        self
    }

    pub fn max_consume_batch(&self) -> u64 {
        self.core.max_consume_batch()
    }
}

impl<T, S: SlotStorage<T>> Clone for Producer<T, Multi, S> {
    fn clone(&self) -> Self {
        self.clone_handle()
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Appends `item`. If the producer sees no free slot, a bounded queue may return
    /// `Err(item)` with the original item unchanged. A consumer may still be publishing
    /// free space or may free it after the check.
    /// On an unbounded queue, a normal return is always `Ok(())`. If the producer sees no
    /// usable slot, the queue may grow even if space exists or opens before linking.
    #[inline]
    pub fn offer(&self, item: T) -> Result<(), T> {
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        unsafe { self.core.mp_offer(item) }
    }

    /// Moves a prefix of `items` into the queue and returns the number moved.
    /// A bounded queue may stop when the producer sees no free slot, leaving the remaining
    /// items in order. A consumer may still be publishing free space or may free it later.
    /// An unbounded queue may grow when the producer sees no usable slot. On normal
    /// return it takes all the items and returns the original length.
    #[inline]
    pub fn fill(&self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.mp_fill(items) }
    }
}

impl<T, S: SlotStorage<T>> Clone for Consumer<T, Multi, S> {
    fn clone(&self) -> Self {
        self.clone_handle()
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn poll(&self) -> Option<T> {
        self.core.with_consumer_lock(None, || {
            // SAFETY: The guard stays live until this callback returns.
            unsafe { self.core.sc_poll() }
        })
    }

    /// Runs `look` on the first item if it has been published, leaving it queued.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        self.core.with_consumer_lock(None, || {
            // SAFETY: The shared borrow ends before the callback releases the guard.
            unsafe { self.core.sc_peek() }.map(look)
        })
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item or when another consumer is active.
    /// Publishes progress at chunk crossings and when each batch ends.
    #[inline]
    pub fn drain(&self, consume: impl FnMut(T), limit: u64) -> u64 {
        self.drain_while(consume, |_| false, limit)
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    pub fn drain_all(&self, consume: impl FnMut(T)) -> u64 {
        self.drain(consume, u64::MAX)
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    pub fn drain_while(
        &self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        let mut total = 0;
        while total < limit {
            let completed = self.core.with_consumer_lock(false, || {
                let batch = (limit - total).min(self.core.max_consume_batch());
                // SAFETY: The guard stays live until this callback returns.
                let drained = unsafe { self.core.sc_drain(&mut consume, &mut stop, batch) };
                total += drained;
                drained >= batch
            });
            if !completed {
                break;
            }
        }
        total
    }
}
