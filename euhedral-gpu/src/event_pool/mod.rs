//! Lock-free pool of reusable event slots with monotonic marker numbers and reference-counted pins.
//!
//! [`EventPool`] manages a fixed set of dense slot indices `0..capacity`, assigning monotonic
//! sequence numbers (`1, 2, 3, ...`) when a reserved slot is recorded and reclaiming each slot once
//! its sequence completes and all [`EventPin`] guards for it drop.
//!
//! Thread safe: [`EventPool`] is `Send + Sync`; any number of threads may concurrently reserve,
//! record, scan, and pin slots without locks or blocking.

#![cfg_attr(not(all(loom, test)), forbid(unsafe_code))]

mod pool;
mod slot;

pub use pool::{EventPin, EventPool, SlotReservation};

/// Outcome of querying one event slot's backend state during [`EventPool::scan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventQuery {
    /// The recorded event has completed.
    Done,
    /// The recorded event is still pending.
    Pending,
    /// Querying the event failed with this backend error code; the scan stops immediately.
    Failed(i32),
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/event_pool/pool.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/event_pool/loom.rs"]
mod loom_tests;
