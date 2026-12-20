use super::AtomicDouble;
use super::padded_slots::PaddedSlots;
use std::fmt;

/// A fixed-length array of `f64` atomics with each element on its own cache line
/// (`PaddedAtomicDoubleArray` upstream).
///
/// With `bounds_check` on, indexes are logical (`0..length`). With it off, indexes are physical slots,
/// as returned by [`physical_idx_for_raw`](Self::physical_idx_for_raw); padding starts at zero. Physical mode permits access to every
/// backing slot, including padding. Fill updates only logical elements. Compare-and-set compares raw bits.
pub struct PaddedAtomicDoubleArray {
    pub(crate) slots: PaddedSlots<AtomicDouble>,
}

impl PaddedAtomicDoubleArray {
    /// Creates an array of `length` zero-initialized [`AtomicDouble`] slots with logical bounds
    /// checks on and 64-byte slot spacing.
    pub fn new(length: usize) -> Self {
        Self::with_options(length, true, false)
    }

    /// Creates an array of `length` zero-initialized [`AtomicDouble`] slots (`bounds_check`:
    /// logical vs. physical indexing; `pad128`: 128-byte vs. 64-byte slot stride).
    pub fn with_options(length: usize, bounds_check: bool, pad128: bool) -> Self {
        Self {
            slots: PaddedSlots::new(length, bounds_check, pad128, |_| AtomicDouble::default()),
        }
    }

    // ----- Get -----

    /// Loads slot `idx` with `SeqCst` ordering (Java volatile read).
    #[inline]
    pub fn get(&self, idx: usize) -> f64 {
        self.slots.slot(idx).get()
    }

    /// Loads slot `idx` with `Acquire` ordering.
    #[inline]
    pub fn get_acquire(&self, idx: usize) -> f64 {
        self.slots.slot(idx).get_acquire()
    }

    /// Loads slot `idx` with `Relaxed` ordering (Java opaque read).
    #[inline]
    pub fn get_opaque(&self, idx: usize) -> f64 {
        self.slots.slot(idx).get_opaque()
    }

    /// Loads slot `idx` with `Relaxed` ordering (standing in for Java plain read on `&self`).
    #[inline]
    pub fn get_plain(&self, idx: usize) -> f64 {
        self.slots.slot(idx).get_plain()
    }

    /// Atomically swaps `val` into slot `idx` (`SeqCst`) and returns the previous value.
    #[inline]
    pub fn get_and_set(&self, idx: usize, val: f64) -> f64 {
        self.slots.slot(idx).get_and_set(val)
    }

    // ----- Set -----

    /// Stores `val` into slot `idx` with `SeqCst` ordering (Java volatile write).
    #[inline]
    pub fn set(&self, idx: usize, val: f64) {
        self.slots.slot(idx).set(val);
    }

    /// Stores `val` into slot `idx` with `Release` ordering (alias for [`set_release`](Self::set_release)).
    #[inline]
    pub fn lazy_set(&self, idx: usize, val: f64) {
        self.set_release(idx, val);
    }

    /// Stores `val` into slot `idx` with `Release` ordering.
    #[inline]
    pub fn set_release(&self, idx: usize, val: f64) {
        self.slots.slot(idx).set_release(val);
    }

    /// Stores `val` into slot `idx` with `Relaxed` ordering (Java opaque write).
    #[inline]
    pub fn set_opaque(&self, idx: usize, val: f64) {
        self.slots.slot(idx).set_opaque(val);
    }

    /// Stores `val` into slot `idx` with `Relaxed` ordering (standing in for Java plain write on `&self`).
    #[inline]
    pub fn set_plain(&self, idx: usize, val: f64) {
        self.slots.slot(idx).set_plain(val);
    }

    /// Stores `val` into every logical slot with `SeqCst` ordering.
    pub fn fill(&self, val: f64) {
        (0..self.length())
            .map(|idx| self.slots.logical_slot(idx))
            .for_each(|slot| slot.set(val));
    }

    /// Stores `val` into every logical slot with `Release` ordering (alias for [`fill_release`](Self::fill_release)).
    pub fn lazy_fill(&self, val: f64) {
        self.fill_release(val);
    }

    /// Stores `val` into every logical slot with `Release` ordering.
    pub fn fill_release(&self, val: f64) {
        (0..self.length())
            .map(|idx| self.slots.logical_slot(idx))
            .for_each(|slot| slot.set_release(val));
    }

    /// Stores `val` into every logical slot with `Relaxed` ordering (Java opaque write).
    pub fn fill_opaque(&self, val: f64) {
        (0..self.length())
            .map(|idx| self.slots.logical_slot(idx))
            .for_each(|slot| slot.set_opaque(val));
    }

    /// Stores `val` into every logical slot with `Relaxed` ordering (Java plain write).
    pub fn fill_plain(&self, val: f64) {
        (0..self.length())
            .map(|idx| self.slots.logical_slot(idx))
            .for_each(|slot| slot.set_plain(val));
    }

    // ----- RMW -----

    /// Atomically adds `1.0` to slot `idx` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_increment(&self, idx: usize) -> f64 {
        self.get_and_add(idx, 1.0)
    }

    /// Atomically subtracts `1.0` from slot `idx` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_decrement(&self, idx: usize) -> f64 {
        self.get_and_add(idx, -1.0)
    }

    /// Atomically adds `1.0` to slot `idx` (`SeqCst` CAS loop) and returns the updated value.
    #[inline]
    pub fn increment_and_get(&self, idx: usize) -> f64 {
        self.add_and_get(idx, 1.0)
    }

    /// Atomically subtracts `1.0` from slot `idx` (`SeqCst` CAS loop) and returns the updated value.
    #[inline]
    pub fn decrement_and_get(&self, idx: usize) -> f64 {
        self.add_and_get(idx, -1.0)
    }

    /// Atomically adds `val` to slot `idx` (`SeqCst` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_add(&self, idx: usize, val: f64) -> f64 {
        self.slots.slot(idx).get_and_add(val)
    }

    /// Atomically adds `val` to slot `idx` (`SeqCst` CAS loop) and returns `prev + val`.
    #[inline]
    pub fn add_and_get(&self, idx: usize, val: f64) -> f64 {
        self.get_and_add(idx, val) + val
    }

    /// Atomically adds `val` to slot `idx` (`Release` CAS loop) and returns the previous value.
    #[inline]
    pub fn get_and_add_release(&self, idx: usize, val: f64) -> f64 {
        self.slots.slot(idx).get_and_add_release(val)
    }

    /// Atomically adds `val` to slot `idx` (`Release` CAS loop) and returns `prev + val`.
    #[inline]
    pub fn add_release_and_get(&self, idx: usize, val: f64) -> f64 {
        self.get_and_add_release(idx, val) + val
    }

    // ----- CAS -----

    /// Atomically updates slot `idx` with `update` (`Acquire` load, `SeqCst` bitwise CAS) and
    /// returns the previous value.
    #[inline]
    pub fn get_and_update(&self, idx: usize, mut update: impl FnMut(f64) -> f64) -> f64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.get_acquire();
            if slot.weak_compare_and_set(prev, update(prev)) {
                return prev;
            }
        }
    }

    /// Atomically updates slot `idx` with `update` (`Acquire` load, `SeqCst` bitwise CAS) and
    /// returns the updated value.
    #[inline]
    pub fn update_and_get(&self, idx: usize, mut update: impl FnMut(f64) -> f64) -> f64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.get_acquire();
            let next = update(prev);
            if slot.weak_compare_and_set(prev, next) {
                return next;
            }
        }
    }

    /// Atomically combines slot `idx` with `val` via `accumulator` (`Acquire` load, `SeqCst`
    /// bitwise CAS) and returns the previous value.
    #[inline]
    pub fn get_and_accumulate(
        &self,
        idx: usize,
        val: f64,
        mut accumulator: impl FnMut(f64, f64) -> f64,
    ) -> f64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.get_acquire();
            if slot.compare_and_set(prev, accumulator(prev, val)) {
                return prev;
            }
        }
    }

    /// Atomically combines slot `idx` with `val` via `accumulator` (`Acquire` load, `SeqCst`
    /// bitwise CAS) and returns the updated value.
    #[inline]
    pub fn accumulate_and_get(
        &self,
        idx: usize,
        val: f64,
        mut accumulator: impl FnMut(f64, f64) -> f64,
    ) -> f64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.get_acquire();
            let next = accumulator(prev, val);
            if slot.compare_and_set(prev, next) {
                return next;
            }
        }
    }

    /// Bitwise `SeqCst` compare-and-exchange on slot `idx` (`NaN` matches identical `NaN` bits;
    /// `0.0` does not match `-0.0`).
    #[inline]
    pub fn compare_and_set(&self, idx: usize, expect: f64, update: f64) -> bool {
        self.slots.slot(idx).compare_and_set(expect, update)
    }

    /// Weak bitwise `SeqCst` compare-and-exchange on slot `idx` that may fail spuriously.
    #[inline]
    pub fn weak_compare_and_set(&self, idx: usize, expect: f64, update: f64) -> bool {
        self.slots.slot(idx).weak_compare_and_set(expect, update)
    }

    /// Returns the witness value: bitwise equal to `expect` exactly when the exchange happened.
    #[inline]
    pub fn compare_and_exchange(&self, idx: usize, expect: f64, update: f64) -> f64 {
        self.slots.slot(idx).compare_and_exchange(expect, update)
    }

    /// Maps a hash or counter onto the physical slot of one of the elements.
    #[inline]
    pub fn physical_idx_for_raw(&self, raw_idx: i64) -> usize {
        self.slots.physical_idx_for_raw(raw_idx)
    }

    /// Returns the number of logical elements in this array.
    #[inline]
    pub fn length(&self) -> usize {
        self.slots.length()
    }
}

impl fmt::Debug for PaddedAtomicDoubleArray {
    /// Lists the logical elements, or every physical slot when bounds checks are off.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        if self.slots.logical_indexing() {
            list.entries(
                (0..self.length())
                    .map(|idx| self.slots.logical_slot(idx))
                    .map(AtomicDouble::get_acquire),
            );
        } else {
            list.entries(self.slots.array.iter().map(AtomicDouble::get_acquire));
        }
        list.finish()
    }
}
