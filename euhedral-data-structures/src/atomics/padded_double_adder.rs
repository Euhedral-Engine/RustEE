use super::thread_random;
use super::{AtomicDouble, PaddedAtomicDoubleArray};
use std::ops::Deref;

/// A striped `f64` counter (`PaddedDoubleAdder` upstream). Non-finite slots are ignored by every
/// reduction. All [`PaddedAtomicDoubleArray`] operations are reached through `Deref`.
#[derive(Debug)]
pub struct PaddedDoubleAdder {
    array: PaddedAtomicDoubleArray,
}

impl PaddedDoubleAdder {
    /// One slot per available CPU.
    pub fn new() -> Self {
        let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
        Self::with_length(cpus)
    }

    /// Creates a striped `f64` counter with `length` slots, bounds checks on, and 64-byte slot
    /// spacing.
    pub fn with_length(length: usize) -> Self {
        Self::with_options(length, true, false)
    }

    /// Creates a striped `f64` counter with `length` slots (`bounds_check`: logical vs. physical
    /// indexing; `pad128`: 128-byte vs. 64-byte slot stride).
    pub fn with_options(length: usize, bounds_check: bool, pad128: bool) -> Self {
        Self {
            array: PaddedAtomicDoubleArray::with_options(length, bounds_check, pad128),
        }
    }

    /// Adds to a randomly chosen slot.
    #[inline]
    pub fn increment(&self) {
        self.add(1.0);
    }

    /// Adds `1.0` (`Release` CAS loop) to slot `idx`.
    #[inline]
    pub fn increment_at(&self, idx: usize) {
        self.add_at(idx, 1.0);
    }

    /// Subtracts `1.0` (`Release` CAS loop) from a randomly chosen slot.
    #[inline]
    pub fn decrement(&self) {
        self.add(-1.0);
    }

    /// Subtracts `1.0` (`Release` CAS loop) from slot `idx`.
    #[inline]
    pub fn decrement_at(&self, idx: usize) {
        self.add_at(idx, -1.0);
    }

    /// Adds `value` (`Release` CAS loop) to a slot selected from the per-thread random stream.
    #[inline]
    pub fn add(&self, value: f64) {
        self.random_slot().get_and_add_release(value);
    }

    /// Adds `value` (`Release` CAS loop) to slot `idx`.
    #[inline]
    pub fn add_at(&self, idx: usize, value: f64) {
        self.array.get_and_add_release(idx, value);
    }

    /// The smallest finite slot, or `f64::MAX` when there is none.
    pub fn min(&self) -> f64 {
        self.finite_slots().fold(f64::MAX, f64::min)
    }

    /// The largest finite slot, or `f64::MIN` when there is none.
    pub fn max(&self) -> f64 {
        self.finite_slots().fold(f64::MIN, f64::max)
    }

    /// The mean of the finite slots, or `0.0` when there are none.
    pub fn mean(&self) -> f64 {
        let (sum, count) = self
            .finite_slots()
            .fold((0.0, 0_u32), |(sum, count), v| (sum + v, count + 1));
        if count == 0 {
            return 0.0;
        }
        sum / f64::from(count)
    }

    /// The sum of the finite slots.
    pub fn sum(&self) -> f64 {
        // Not `Iterator::sum`, which starts from -0.0 and would return it when no slot is finite.
        self.finite_slots().fold(0.0, |sum, value| sum + value)
    }

    /// Returns the sum of the finite slots and zeroes every slot, finite or not.
    pub fn sum_and_reset(&self) -> f64 {
        (0..self.length())
            .map(|idx| self.array.slots.logical_slot(idx))
            .map(|slot| slot.get_and_set(0.0))
            .filter(|value| value.is_finite())
            .fold(0.0, |sum, value| sum + value)
    }

    /// Stores `0.0` (`Release`) into every logical slot.
    pub fn reset(&self) {
        self.array.fill_release(0.0);
    }

    fn finite_slots(&self) -> impl Iterator<Item = f64> + '_ {
        (0..self.length())
            .map(|idx| self.array.slots.logical_slot(idx))
            .map(AtomicDouble::get_acquire)
            .filter(|value| value.is_finite())
    }

    /// A physical slot selected from the per-thread random stream.
    #[inline]
    fn random_slot(&self) -> &AtomicDouble {
        self.array
            .slots
            .physical_slot_for_raw(thread_random::next_u64() as i64)
    }
}

impl Default for PaddedDoubleAdder {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for PaddedDoubleAdder {
    type Target = PaddedAtomicDoubleArray;

    #[inline]
    fn deref(&self) -> &PaddedAtomicDoubleArray {
        &self.array
    }
}
