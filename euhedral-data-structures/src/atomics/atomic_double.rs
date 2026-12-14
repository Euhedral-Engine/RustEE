use std::sync::atomic::{AtomicU64, Ordering};

/// An atomic `f64` stored as its IEEE-754 bits (`AtomicDouble` upstream).
///
/// Like a Java `VarHandle` on a `double`, compare-and-set compares raw bits, so `NaN` matches itself
/// and `0.0` does not match `-0.0`. Add is a compare-and-set loop.
#[derive(Debug, Default)]
pub struct AtomicDouble {
    bits: AtomicU64,
}

impl AtomicDouble {
    /// Creates an [`AtomicDouble`] initialized to the raw IEEE-754 bits of `value`.
    pub fn new(value: f64) -> Self {
        Self {
            bits: AtomicU64::new(value.to_bits()),
        }
    }

    // ----- Get -----

    /// Loads the current value with `SeqCst` ordering (Java volatile read).
    #[inline]
    pub fn get(&self) -> f64 {
        f64::from_bits(self.bits.load(Ordering::SeqCst))
    }

    /// Loads the current value with `Acquire` ordering.
    #[inline]
    pub fn get_acquire(&self) -> f64 {
        f64::from_bits(self.bits.load(Ordering::Acquire))
    }

    /// Loads the current value with `Relaxed` ordering (Java opaque read).
    #[inline]
    pub fn get_opaque(&self) -> f64 {
        f64::from_bits(self.bits.load(Ordering::Relaxed))
    }

    /// Stores `val` with `Relaxed` ordering (Java opaque write).
    #[inline]
    pub fn set_opaque(&self, val: f64) {
        self.bits.store(val.to_bits(), Ordering::Relaxed);
    }

    /// Loads the current value with `Relaxed` ordering (standing in for Java plain read on `&self`).
    #[inline]
    pub fn get_plain(&self) -> f64 {
        f64::from_bits(self.bits.load(Ordering::Relaxed))
    }

    // ----- Set -----

    /// Stores `val` with `Relaxed` ordering (standing in for Java plain write on `&self`).
    #[inline]
    pub fn set_plain(&self, val: f64) {
        self.bits.store(val.to_bits(), Ordering::Relaxed);
    }

    /// Atomically swaps in `val` with `SeqCst` ordering and returns the previous value.
    #[inline]
    pub fn get_and_set(&self, val: f64) -> f64 {
        f64::from_bits(self.bits.swap(val.to_bits(), Ordering::SeqCst))
    }

    /// Stores `val` with `SeqCst` ordering (Java volatile write).
    #[inline]
    pub fn set(&self, val: f64) {
        self.bits.store(val.to_bits(), Ordering::SeqCst);
    }

    /// Stores `val` with `Release` ordering (Java `lazySet` alias for [`set_release`](Self::set_release)).
    #[inline]
    pub fn lazy_set(&self, val: f64) {
        self.set_release(val);
    }

    /// Stores `val` with `Release` ordering.
    #[inline]
    pub fn set_release(&self, val: f64) {
        self.bits.store(val.to_bits(), Ordering::Release);
    }

    // ----- RMW -----

    /// Atomically adds `1.0` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_increment(&self) -> f64 {
        self.get_and_add(1.0)
    }

    /// Atomically subtracts `1.0` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_decrement(&self) -> f64 {
        self.get_and_add(-1.0)
    }

    /// Atomically adds `1.0` (`SeqCst` CAS loop) and returns the updated value.
    #[inline]
    pub fn increment_and_get(&self) -> f64 {
        self.add_and_get(1.0)
    }

    /// Atomically subtracts `1.0` (`SeqCst` CAS loop) and returns the updated value.
    #[inline]
    pub fn decrement_and_get(&self) -> f64 {
        self.add_and_get(-1.0)
    }

    /// Atomically adds `val` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_add(&self, val: f64) -> f64 {
        self.add_with(val, Ordering::SeqCst)
    }

    /// Atomically adds `val` (`Release` on success, `Relaxed` on failure) and returns the previous
    /// value.
    #[inline]
    pub fn get_and_add_release(&self, val: f64) -> f64 {
        self.add_with(val, Ordering::Release)
    }

    #[inline]
    fn add_with(&self, val: f64, success: Ordering) -> f64 {
        let mut prev = self.bits.load(Ordering::Relaxed);
        loop {
            let next = (f64::from_bits(prev) + val).to_bits();
            match self
                .bits
                .compare_exchange_weak(prev, next, success, Ordering::Relaxed)
            {
                Ok(_) => return f64::from_bits(prev),
                Err(witness) => prev = witness,
            }
        }
    }

    /// Atomically adds `val` (`SeqCst` CAS loop) and returns `prev + val`.
    #[inline]
    pub fn add_and_get(&self, val: f64) -> f64 {
        self.get_and_add(val) + val
    }

    // ----- CAS -----

    /// Atomically updates the value with `update` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_update(&self, mut update: impl FnMut(f64) -> f64) -> f64 {
        loop {
            let prev = self.get();
            if self.weak_compare_and_set(prev, update(prev)) {
                return prev;
            }
        }
    }

    /// Atomically updates the value with `update` (`SeqCst` CAS loop) and returns the new value.
    #[inline]
    pub fn update_and_get(&self, mut update: impl FnMut(f64) -> f64) -> f64 {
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
        val: f64,
        mut accumulator: impl FnMut(f64, f64) -> f64,
    ) -> f64 {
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
        val: f64,
        mut accumulator: impl FnMut(f64, f64) -> f64,
    ) -> f64 {
        loop {
            let prev = self.get();
            let next = accumulator(prev, val);
            if self.compare_and_set(prev, next) {
                return next;
            }
        }
    }

    /// Bitwise `SeqCst` compare-and-exchange: stores `next` iff current bits equal `curr.to_bits()`
    /// (`NaN` matches identical `NaN` bits; `0.0` does not match `-0.0`).
    #[inline]
    pub fn compare_and_set(&self, curr: f64, next: f64) -> bool {
        self.bits
            .compare_exchange(
                curr.to_bits(),
                next.to_bits(),
                Ordering::SeqCst,
                Ordering::SeqCst,
            )
            .is_ok()
    }

    /// Weak bitwise `SeqCst` compare-and-exchange that may fail spuriously inside retry loops.
    #[inline]
    pub fn weak_compare_and_set(&self, curr: f64, next: f64) -> bool {
        self.bits
            .compare_exchange_weak(
                curr.to_bits(),
                next.to_bits(),
                Ordering::SeqCst,
                Ordering::SeqCst,
            )
            .is_ok()
    }

    /// Returns the witness value: bitwise equal to `curr` exactly when the exchange happened.
    #[inline]
    pub fn compare_and_exchange(&self, curr: f64, next: f64) -> f64 {
        let witness = match self.bits.compare_exchange(
            curr.to_bits(),
            next.to_bits(),
            Ordering::SeqCst,
            Ordering::SeqCst,
        ) {
            Ok(witness) | Err(witness) => witness,
        };
        f64::from_bits(witness)
    }
}
