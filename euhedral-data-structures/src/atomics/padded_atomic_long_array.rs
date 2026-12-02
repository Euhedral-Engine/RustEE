use super::padded_slots::PaddedSlots;
use std::fmt;
use std::sync::atomic::{AtomicI64, Ordering};

/// A fixed-length array of `i64` atomics with each element on its own cache line
/// (`PaddedAtomicLongArray` upstream).
///
/// With `bounds_check` on, indexes are logical (`0..length`). With it off, indexes are physical slots,
/// as returned by [`physical_idx_for_raw`](Self::physical_idx_for_raw); the unused padding slots between elements stay
/// zero and are reachable.
pub struct PaddedAtomicLongArray {
    pub(crate) slots: PaddedSlots<AtomicI64>,
}

impl PaddedAtomicLongArray {
    /// Creates an array of `length` zero-initialized `i64` slots with logical bounds checks on and
    /// 64-byte slot spacing.
    pub fn new(length: usize) -> Self {
        Self::with_options(length, true, false)
    }

    /// Creates an array of `length` zero-initialized `i64` slots (`bounds_check`: logical vs.
    /// physical indexing; `pad128`: 128-byte vs. 64-byte slot stride).
    pub fn with_options(length: usize, bounds_check: bool, pad128: bool) -> Self {
        Self {
            slots: PaddedSlots::new(length, bounds_check, pad128),
        }
    }

    // ----- Get -----

    /// Loads slot `idx` with `SeqCst` ordering (Java volatile read).
    #[inline]
    pub fn get(&self, idx: usize) -> i64 {
        self.slots.slot(idx).load(Ordering::SeqCst)
    }

    /// Loads slot `idx` with `Acquire` ordering.
    #[inline]
    pub fn get_acquire(&self, idx: usize) -> i64 {
        self.slots.slot(idx).load(Ordering::Acquire)
    }

    /// Loads slot `idx` with `Relaxed` ordering (Java opaque read).
    #[inline]
    pub fn get_opaque(&self, idx: usize) -> i64 {
        self.slots.slot(idx).load(Ordering::Relaxed)
    }

    /// Loads slot `idx` with `Relaxed` ordering (standing in for Java plain read on `&self`).
    #[inline]
    pub fn get_plain(&self, idx: usize) -> i64 {
        self.slots.slot(idx).load(Ordering::Relaxed)
    }

    /// Atomically swaps `val` into slot `idx` (`SeqCst`) and returns the previous value.
    #[inline]
    pub fn get_and_set(&self, idx: usize, val: i64) -> i64 {
        self.slots.slot(idx).swap(val, Ordering::SeqCst)
    }

    // ----- Set -----

    /// Stores `val` into slot `idx` with `SeqCst` ordering (Java volatile write).
    #[inline]
    pub fn set(&self, idx: usize, val: i64) {
        self.slots.slot(idx).store(val, Ordering::SeqCst);
    }

    /// Stores `val` into slot `idx` with `Release` ordering (alias for [`set_release`](Self::set_release)).
    #[inline]
    pub fn lazy_set(&self, idx: usize, val: i64) {
        self.set_release(idx, val);
    }

    /// Stores `val` into slot `idx` with `Release` ordering.
    #[inline]
    pub fn set_release(&self, idx: usize, val: i64) {
        self.slots.slot(idx).store(val, Ordering::Release);
    }

    /// Stores `val` into slot `idx` with `Relaxed` ordering (Java opaque write).
    #[inline]
    pub fn set_opaque(&self, idx: usize, val: i64) {
        self.slots.slot(idx).store(val, Ordering::Relaxed);
    }

    /// Stores `val` into slot `idx` with `Relaxed` ordering (standing in for Java plain write on `&self`).
    #[inline]
    pub fn set_plain(&self, idx: usize, val: i64) {
        self.slots.slot(idx).store(val, Ordering::Relaxed);
    }

    /// Stores `val` into every logical slot with `SeqCst` ordering.
    pub fn fill(&self, val: i64) {
        self.fill_with(val, Ordering::SeqCst);
    }

    /// Stores `val` into every logical slot with `Release` ordering (alias for [`fill_release`](Self::fill_release)).
    pub fn lazy_fill(&self, val: i64) {
        self.fill_release(val);
    }

    /// Stores `val` into every logical slot with `Release` ordering.
    pub fn fill_release(&self, val: i64) {
        self.fill_with(val, Ordering::Release);
    }

    /// Stores `val` into every logical slot with `Relaxed` ordering (Java opaque write).
    pub fn fill_opaque(&self, val: i64) {
        self.fill_with(val, Ordering::Relaxed);
    }

    /// Stores `val` into every logical slot with `Relaxed` ordering (Java plain write).
    pub fn fill_plain(&self, val: i64) {
        self.fill_with(val, Ordering::Relaxed);
    }

    fn fill_with(&self, val: i64, order: Ordering) {
        for slot in self.slots.logical_slots() {
            slot.store(val, order);
        }
    }

    // ----- RMW -----

    /// Wrapping `SeqCst` increment of slot `idx` by `1`, returning the previous value.
    #[inline]
    pub fn get_and_increment(&self, idx: usize) -> i64 {
        self.get_and_add(idx, 1)
    }

    /// Wrapping `SeqCst` decrement of slot `idx` by `1`, returning the previous value.
    #[inline]
    pub fn get_and_decrement(&self, idx: usize) -> i64 {
        self.get_and_add(idx, -1)
    }

    /// Wrapping `SeqCst` increment of slot `idx` by `1`, returning the updated value.
    #[inline]
    pub fn increment_and_get(&self, idx: usize) -> i64 {
        self.add_and_get(idx, 1)
    }

    /// Wrapping `SeqCst` decrement of slot `idx` by `1`, returning the updated value.
    #[inline]
    pub fn decrement_and_get(&self, idx: usize) -> i64 {
        self.add_and_get(idx, -1)
    }

    /// Wrapping `SeqCst` `fetch_add(val)` on slot `idx`, returning the previous value.
    #[inline]
    pub fn get_and_add(&self, idx: usize, val: i64) -> i64 {
        self.slots.slot(idx).fetch_add(val, Ordering::SeqCst)
    }

    /// Wrapping `SeqCst` add of `val` on slot `idx`, returning the updated value.
    #[inline]
    pub fn add_and_get(&self, idx: usize, val: i64) -> i64 {
        self.get_and_add(idx, val).wrapping_add(val)
    }

    /// Wrapping `Release` `fetch_add(val)` on slot `idx`, returning the previous value.
    #[inline]
    pub fn get_and_add_release(&self, idx: usize, val: i64) -> i64 {
        self.slots.slot(idx).fetch_add(val, Ordering::Release)
    }

    /// Wrapping `Release` add of `val` on slot `idx`, returning the updated value.
    #[inline]
    pub fn add_release_and_get(&self, idx: usize, val: i64) -> i64 {
        self.get_and_add_release(idx, val).wrapping_add(val)
    }

    /// Applies `f` to slot `idx` with a relaxed load followed by a release store, returning the
    /// stored value.
    ///
    /// Intended for single-writer slots (no concurrent writers), resolving `idx` once and avoiding
    /// a locked read-modify-write instruction.
    #[inline]
    pub fn update_owned_release(&self, idx: usize, f: impl FnOnce(i64) -> i64) -> i64 {
        let slot = self.slots.slot(idx);
        let next = f(slot.load(Ordering::Relaxed));
        slot.store(next, Ordering::Release);
        next
    }

    /// Increments slot `idx` by 1 (wrapping) with a relaxed load followed by a release store.
    ///
    /// Intended for single-writer slots (no concurrent writers), resolving `idx` once and avoiding
    /// a locked read-modify-write instruction.
    #[inline]
    pub fn increment_owned_release(&self, idx: usize) {
        let slot = self.slots.slot(idx);
        let next = slot.load(Ordering::Relaxed).wrapping_add(1);
        slot.store(next, Ordering::Release);
    }

    // ----- CAS -----

    /// Atomically updates slot `idx` with `update` (`Acquire` load, `SeqCst` CAS) and returns the
    /// previous value.
    #[inline]
    pub fn get_and_update(&self, idx: usize, mut update: impl FnMut(i64) -> i64) -> i64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.load(Ordering::Acquire);
            let next = update(prev);
            if slot
                .compare_exchange_weak(prev, next, Ordering::SeqCst, Ordering::Relaxed)
                .is_ok()
            {
                return prev;
            }
        }
    }

    /// Atomically updates slot `idx` with `update` (`Acquire` load, `SeqCst` CAS) and returns the
    /// updated value.
    #[inline]
    pub fn update_and_get(&self, idx: usize, mut update: impl FnMut(i64) -> i64) -> i64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.load(Ordering::Acquire);
            let next = update(prev);
            if slot
                .compare_exchange_weak(prev, next, Ordering::SeqCst, Ordering::Relaxed)
                .is_ok()
            {
                return next;
            }
        }
    }

    /// Atomically combines slot `idx` with `val` via `accumulator` (`Acquire` load, `SeqCst` CAS)
    /// and returns the previous value.
    #[inline]
    pub fn get_and_accumulate(
        &self,
        idx: usize,
        val: i64,
        mut accumulator: impl FnMut(i64, i64) -> i64,
    ) -> i64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.load(Ordering::Acquire);
            let next = accumulator(prev, val);
            if slot
                .compare_exchange(prev, next, Ordering::SeqCst, Ordering::Relaxed)
                .is_ok()
            {
                return prev;
            }
        }
    }

    /// Atomically combines slot `idx` with `val` via `accumulator` (`Acquire` load, `SeqCst` CAS)
    /// and returns the updated value.
    #[inline]
    pub fn accumulate_and_get(
        &self,
        idx: usize,
        val: i64,
        mut accumulator: impl FnMut(i64, i64) -> i64,
    ) -> i64 {
        let slot = self.slots.slot(idx);
        loop {
            let prev = slot.load(Ordering::Acquire);
            let next = accumulator(prev, val);
            if slot
                .compare_exchange(prev, next, Ordering::SeqCst, Ordering::Relaxed)
                .is_ok()
            {
                return next;
            }
        }
    }

    /// Strong `SeqCst` compare-and-exchange on slot `idx`.
    #[inline]
    pub fn compare_and_set(&self, idx: usize, expect: i64, update: i64) -> bool {
        self.slots
            .slot(idx)
            .compare_exchange(expect, update, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// Weak `SeqCst` compare-and-exchange on slot `idx` that may fail spuriously.
    #[inline]
    pub fn weak_compare_and_set(&self, idx: usize, expect: i64, update: i64) -> bool {
        self.slots
            .slot(idx)
            .compare_exchange_weak(expect, update, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// Returns the witness value: equal to `expect` exactly when the exchange happened.
    #[inline]
    pub fn compare_and_exchange(&self, idx: usize, expect: i64, update: i64) -> i64 {
        match self.slots.slot(idx).compare_exchange(
            expect,
            update,
            Ordering::SeqCst,
            Ordering::SeqCst,
        ) {
            Ok(witness) | Err(witness) => witness,
        }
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

impl fmt::Debug for PaddedAtomicLongArray {
    /// Lists the logical elements, or every physical slot when bounds checks are off.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        if self.slots.bounds_check {
            list.entries(
                self.slots
                    .logical_slots()
                    .map(|slot| slot.load(Ordering::Acquire)),
            );
        } else {
            list.entries(
                self.slots
                    .array
                    .iter()
                    .map(|slot| slot.load(Ordering::Acquire)),
            );
        }
        list.finish()
    }
}
