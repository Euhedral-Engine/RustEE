//! Shared lane coordination: typed lane pools, submission gating, device poison, timed spans,
//! and value holds.
//!
//! - [`SharedLanes`] and [`open_shared_lanes`]: open a device's lanes as a typed shared pool.
//! - [`SubmitGate`]: writer-prioritized shared/exclusive atomic gate coordinating concurrent
//!   plain launches with exclusive graph replays and library stream loans.
//! - [`Poison`]: lock-free once-set sticky device fault.
//! - [`Span`] and [`SpanBook`]: single-owner timed span slot bookkeeping.
//! - [`GraphHold`]: caller-owned retention container for values read by shared-lane work.

pub mod hold;
#[cfg(any(test, feature = "fake", feature = "cuda"))]
pub(crate) mod kept;
pub mod poison;
pub mod shared;
pub mod spans;
pub mod submit_gate;

pub use hold::GraphHold;
pub use poison::Poison;
pub use shared::{SharedLanes, open_shared_lanes};
pub use spans::{Span, SpanBook};
pub use submit_gate::{ExclusiveSubmitGuard, SharedSubmitGuard, SubmitGate};
