//! Multi-producer and multi-consumer handle operations.

use super::{Consumer, Multi, Producer, Queue, Role, Sink, SlotStorage};
use std::marker::PhantomData;
use std::sync::Arc;

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Multi, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

impl<T, C: Role, S: SlotStorage<T>> Queue<T, Multi, C, S> {
    /// Creates a producer handle.
    pub fn producer(&self) -> Producer<T, Multi, S> {
        self.producer_handle()
    }
}

impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Multi, S> {
    /// Creates a consumer handle.
    pub fn consumer(&self) -> Consumer<T, Multi, S> {
        self.consumer_handle()
    }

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
        Self {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&self, item: T) -> Result<(), T> {
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        unsafe { self.core.mp_offer(item) }
    }

    /// Moves items from the front of `items` into the queue and returns how many it took. Items it
    /// could not take (a bounded queue filled up) stay in `items`, in order.
    #[inline]
    pub fn fill(&self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.mp_fill(items) }
    }
}

impl<T, S: SlotStorage<T>> Clone for Consumer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn poll(&self) -> Option<T> {
        let _lock = self.core.try_lock_consumers()?;
        // SAFETY: the lock makes this thread the only consumer until `_lock` drops.
        unsafe { self.core.sc_poll() }
    }

    /// Runs `look` on the first item if it has been published, leaving it queued.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        let _lock = self.core.try_lock_consumers()?;
        // SAFETY: as for `poll`; the borrow ends inside `look`, before the lock is released.
        unsafe { self.core.sc_peek() }.map(look)
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item or when another consumer is active.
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
            let Some(_lock) = self.core.try_lock_consumers() else {
                break;
            };
            let batch = (limit - total).min(self.core.max_consume_batch());
            // SAFETY: as for `poll`.
            let drained = unsafe { self.core.sc_drain(&mut consume, &mut stop, batch) };
            total += drained;
            if drained < batch {
                break;
            }
        }
        total
    }
}
