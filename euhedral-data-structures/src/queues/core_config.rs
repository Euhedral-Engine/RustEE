// verus: proven
//! Queue geometry and initial capacity.

use super::queue_utils::{RingLayout, SHIFT};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::queue_utils::{MAX_SIZE, rounded_slots};

verus! {

pub(super) struct Config {
    ring: RingLayout,
    /// How far past the head a producer may write, in counter units.
    window: i64,
    bounded: bool,
    capacity: u64,
    max_consume_batch: u64,
}

impl Config {
    pub(super) closed spec fn ring_layout(&self) -> RingLayout { self.ring }

    pub(super) closed spec fn credit_window(&self) -> i64 { self.window }

    pub(super) closed spec fn bounded_mode(&self) -> bool { self.bounded }

    pub(super) closed spec fn configured_capacity(&self) -> u64 { self.capacity }

    pub(super) closed spec fn batch_limit(&self) -> u64 { self.max_consume_batch }

    #[verifier::type_invariant]
    closed spec fn capacity_matches_mode(&self) -> bool {
        &&& self.valid_credit_window()
        &&& self.batch_limit() > 0
        &&& self.bounded_mode() ==> self.credit_window() as int == 2 * self.configured_capacity() as int
        &&& !self.bounded_mode() ==> self.configured_capacity() == u64::MAX
            && self.credit_window() as int == 2 * (self.ring_layout().slots() as int - 1)
    }

    pub(super) proof fn size_geometry(tracked &self)
        ensures
            self.valid_credit_window(),
            self.bounded_mode() ==> self.credit_window() as int == 2 * self.configured_capacity() as int,
            !self.bounded_mode() ==> self.credit_window() as int == 2 * (self.ring_layout().slots() as int - 1),
    {
        use_type_invariant(self);
    }

    pub(super) closed spec fn with_batch_limit(self, batch: u64) -> Self {
        Self { max_consume_batch: batch, ..self }
    }

    pub(super) proof fn with_batch_limit_fields(self, batch: u64)
        ensures
            self.with_batch_limit(batch).batch_limit() == batch,
            self.with_batch_limit(batch).ring_layout() == self.ring_layout(),
            self.with_batch_limit(batch).credit_window() == self.credit_window(),
            self.with_batch_limit(batch).bounded_mode() == self.bounded_mode(),
            self.with_batch_limit(batch).configured_capacity() == self.configured_capacity(),
            self.with_batch_limit(batch).valid_credit_window() == self.valid_credit_window(),
    {}

    pub(in crate::queues) open spec fn valid_credit_window(&self) -> bool {
        let window = self.credit_window() as int;
        &&& 0 < window <= 2 * ((MAX_SIZE as int) - 1)
        &&& window % 2 == 0
    }

    pub(super) fn new(chunk_size: usize) -> (config: Self)
        ensures
            !config.bounded_mode(),
            config.valid_credit_window(),
            config.ring_layout().slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
            config.ring_layout().slots() >= 2,
            config.credit_window() as int == 2 * (config.ring_layout().slots() as int - 1),
            config.configured_capacity() == u64::MAX,
            config.batch_limit() == u64::MAX,
    {
        let minimum = if chunk_size < 2 { 2 } else { chunk_size };
        let ring = RingLayout::new(minimum as u64);
        let mask = ring.mask();
        proof { assert(MAX_SIZE <= i64::MAX / 2) by (compute); }
        let window = mask as i64;
        Self { ring, window, bounded: false, capacity: u64::MAX, max_consume_batch: u64::MAX }
    }

    pub(super) fn bounded(capacity: usize) -> (config: Self)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            config.bounded_mode(),
            config.valid_credit_window(),
            config.ring_layout().slots() == rounded_slots((capacity as u64 + 1) as u64),
            config.ring_layout().slots() > capacity,
            config.credit_window() as int == 2 * capacity as int,
            config.configured_capacity() == capacity,
            config.batch_limit() == u64::MAX,
    {
        // The spare slot distinguishes a full ring from an empty one.
        let ring = RingLayout::new(capacity as u64 + 1);
        let window = (capacity as i64) << SHIFT;
        proof {
            assert(window == 2 * capacity as i64) by (bit_vector)
                requires window == (capacity as i64) << SHIFT, capacity < MAX_SIZE;
        }
        Self { ring, window, bounded: true, capacity: capacity as u64, max_consume_batch: u64::MAX }
    }

    #[inline]
    pub(super) fn ring(&self) -> (ring: &RingLayout)
        ensures *ring == self.ring_layout(),
        opens_invariants none
        no_unwind
    {
        &self.ring
    }

    #[inline]
    pub(super) fn window(&self) -> (window: i64)
        ensures window == self.credit_window(),
            self.valid_credit_window(),
            self.bounded_mode() ==> window as int == 2 * self.configured_capacity() as int,
            !self.bounded_mode() ==> window as int == 2 * (self.ring_layout().slots() as int - 1),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        self.window
    }

    #[inline]
    pub(super) fn is_bounded(&self) -> (bounded: bool)
        ensures bounded == self.bounded_mode(),
        opens_invariants none
        no_unwind
    {
        self.bounded
    }

    #[inline]
    pub(super) fn capacity(&self) -> (capacity: u64)
        ensures
            capacity == self.configured_capacity(),
            !self.bounded_mode() ==> capacity == u64::MAX,
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        self.capacity
    }

    #[inline]
    pub(super) fn max_consume_batch(&self) -> (batch: u64)
        ensures
            batch == self.batch_limit(),
            batch > 0,
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        self.max_consume_batch
    }

    #[inline]
    pub(super) fn set_max_consume_batch(&mut self, batch: u64)
        requires batch > 0,
        ensures
            *final(self) == old(self).with_batch_limit(batch),
            final(self).batch_limit() == batch,
            final(self).configured_capacity() == old(self).configured_capacity(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).credit_window() == old(self).credit_window(),
            final(self).bounded_mode() == old(self).bounded_mode(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.max_consume_batch = batch;
    }
}

} // verus!
