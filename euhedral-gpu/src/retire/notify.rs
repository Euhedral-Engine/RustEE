//! Retirement callback trait and `RetireSlot` adapter.

use std::fmt;
use std::sync::Arc;

use euhedral_graph::RetireSlot;

/// Callback target invoked once when an armed GPU retirement finishes.
///
/// Runs on the backend's callback thread (on CUDA, the driver's `cuStreamAddCallback` thread).
/// Implementations must make no driver calls, take no locks, and never execute or drop lattice
/// frames.
///
/// Thread safe (`Send + Sync`).
pub trait RetireNotify: Send + Sync + fmt::Debug + 'static {
    /// Delivers the retirement completion `status` (`0` on success, a non-zero backend error code
    /// on fault, or [`POISONED_STATUS`](crate::POISONED_STATUS)).
    fn notify(&self, status: i32);
}

/// [`RetireNotify`] adapter that writes the completion status into an [`Arc<RetireSlot>`].
///
/// Thread safe (`Send + Sync`).
#[derive(Clone, Debug)]
pub struct SlotNotify {
    slot: Arc<RetireSlot>,
}

impl SlotNotify {
    /// Wraps `slot` as a [`RetireNotify`] target.
    pub fn new(slot: Arc<RetireSlot>) -> Self {
        Self { slot }
    }

    /// Returns the underlying retirement slot.
    pub fn slot(&self) -> &Arc<RetireSlot> {
        &self.slot
    }
}

impl RetireNotify for SlotNotify {
    fn notify(&self, status: i32) {
        self.slot.arrive(status);
    }
}
