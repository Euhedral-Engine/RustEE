use super::CachePadded;
use std::sync::atomic::{AtomicI64, Ordering};

/// An `i64` atomic alone on its cache line (`PaddedAtomicLong` upstream).
///
/// Java's volatile access is sequentially consistent, `*Opaque`/`*Plain` map to relaxed, and
/// `*Acquire`/`*Release` map to the same orderings. Arithmetic wraps on overflow like Java `long`.
#[derive(Debug, Default)]
pub struct PaddedAtomicLong {
    value: CachePadded<AtomicI64>,
}

impl PaddedAtomicLong {
    /// Creates a 128-byte cache-padded `i64` atomic initialized to `value`.
    pub fn new(value: i64) -> Self {
        Self {
            value: CachePadded::new(AtomicI64::new(value)),
        }
    }

    // ----- Get -----

    /// Loads the current value with `SeqCst` ordering (Java volatile read).
    #[inline]
    pub fn get(&self) -> i64 {
        self.value.load(Ordering::SeqCst)
    }

    /// Loads the current value with `Acquire` ordering.
    #[inline]
    pub fn get_acquire(&self) -> i64 {
        self.value.load(Ordering::Acquire)
    }

    /// Loads the current value with `Relaxed` ordering (Java opaque read).
    #[inline]
    pub fn get_opaque(&self) -> i64 {
        self.value.load(Ordering::Relaxed)
    }

    /// Stores `val` with `Relaxed` ordering (Java opaque write).
    #[inline]
    pub fn set_opaque(&self, val: i64) {
        self.value.store(val, Ordering::Relaxed);
    }

    /// Loads the current value with `Relaxed` ordering (standing in for Java plain read on `&self`).
    #[inline]
    pub fn get_plain(&self) -> i64 {
        self.value.load(Ordering::Relaxed)
    }

    // ----- Set -----

    /// Stores `val` with `Relaxed` ordering (standing in for Java plain write on `&self`).
    #[inline]
    pub fn set_plain(&self, val: i64) {
        self.value.store(val, Ordering::Relaxed);
    }

    /// Atomically swaps in `val` with `SeqCst` ordering and returns the previous value.
    #[inline]
    pub fn get_and_set(&self, val: i64) -> i64 {
        self.value.swap(val, Ordering::SeqCst)
    }

    /// Stores `val` with `SeqCst` ordering (Java volatile write).
    #[inline]
    pub fn set(&self, val: i64) {
        self.value.store(val, Ordering::SeqCst);
    }

    /// Stores `val` with `Release` ordering (Java `lazySet` alias for [`set_release`](Self::set_release)).
    #[inline]
    pub fn lazy_set(&self, val: i64) {
        self.set_release(val);
    }

    /// Stores `val` with `Release` ordering.
    #[inline]
    pub fn set_release(&self, val: i64) {
        self.value.store(val, Ordering::Release);
    }

    // ----- RMW -----

    /// Wrapping `SeqCst` increment by `1`, returning the previous value.
    #[inline]
    pub fn get_and_increment(&self) -> i64 {
        self.get_and_add(1)
    }

    /// Wrapping `SeqCst` decrement by `1`, returning the previous value.
    #[inline]
    pub fn get_and_decrement(&self) -> i64 {
        self.get_and_add(-1)
    }

    /// Wrapping `SeqCst` increment by `1`, returning the updated value.
    #[inline]
    pub fn increment_and_get(&self) -> i64 {
        self.add_and_get(1)
    }

    /// Wrapping `SeqCst` decrement by `1`, returning the updated value.
    #[inline]
    pub fn decrement_and_get(&self) -> i64 {
        self.add_and_get(-1)
    }

    /// Wrapping `SeqCst` `fetch_add(val)`, returning the previous value.
    #[inline]
    pub fn get_and_add(&self, val: i64) -> i64 {
        self.value.fetch_add(val, Ordering::SeqCst)
    }

    /// Wrapping `Release` `fetch_add(val)`, returning the previous value.
    #[inline]
    pub fn get_and_add_release(&self, val: i64) -> i64 {
        self.value.fetch_add(val, Ordering::Release)
    }

    /// Wrapping `SeqCst` add of `val`, returning the updated value.
    #[inline]
    pub fn add_and_get(&self, val: i64) -> i64 {
        self.get_and_add(val).wrapping_add(val)
    }

    // ----- CAS -----

    /// Atomically updates the value with `update` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_update(&self, mut update: impl FnMut(i64) -> i64) -> i64 {
        loop {
            let prev = self.get();
            if self.weak_compare_and_set(prev, update(prev)) {
                return prev;
            }
        }
    }

    /// Atomically updates the value with `update` (`SeqCst` CAS loop) and returns the new value.
    #[inline]
    pub fn update_and_get(&self, mut update: impl FnMut(i64) -> i64) -> i64 {
        loop {
            let prev = self.get();
            let next = update(prev);
            if self.weak_compare_and_set(prev, next) {
                return next;
            }
        }
    }

    /// Atomically combines the current value with `val` via `accumulator` (`SeqCst` CAS loop) and
    /// returns the previous value.
    #[inline]
    pub fn get_and_accumulate(
        &self,
        val: i64,
        mut accumulator: impl FnMut(i64, i64) -> i64,
    ) -> i64 {
        loop {
            let prev = self.get();
            if self.compare_and_set(prev, accumulator(prev, val)) {
                return prev;
            }
        }
    }

    /// Atomically combines the current value with `val` via `accumulator` (`SeqCst` CAS loop) and
    /// returns the updated value.
    #[inline]
    pub fn accumulate_and_get(
        &self,
        val: i64,
        mut accumulator: impl FnMut(i64, i64) -> i64,
    ) -> i64 {
        loop {
            let prev = self.get();
            let next = accumulator(prev, val);
            if self.compare_and_set(prev, next) {
                return next;
            }
        }
    }

    /// Strong `SeqCst` compare-and-exchange: stores `next` iff the current value equals `curr`.
    #[inline]
    pub fn compare_and_set(&self, curr: i64, next: i64) -> bool {
        self.value
            .compare_exchange(curr, next, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// Weak `SeqCst` compare-and-exchange that may fail spuriously inside retry loops.
    #[inline]
    pub fn weak_compare_and_set(&self, curr: i64, next: i64) -> bool {
        self.value
            .compare_exchange_weak(curr, next, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// Returns the witness value: equal to `curr` exactly when the exchange happened.
    #[inline]
    pub fn compare_and_exchange(&self, curr: i64, next: i64) -> i64 {
        match self
            .value
            .compare_exchange(curr, next, Ordering::SeqCst, Ordering::SeqCst)
        {
            Ok(witness) | Err(witness) => witness,
        }
    }
}
