//! Callback-fed GPU retirement pool and continuation frames.
//!
//! - [`RetireNotify`] and [`SlotNotify`]: backend callback trait and [`RetireSlot`](euhedral_graph::RetireSlot) adapter.
//! - [`RetirePool`] and [`RetirePoolSpec`]: direct callback-fed pullable [`LatticeSource`](euhedral_core::generics::LatticeSource)
//!   with forced [`complete`](RetirePool::complete), graceful [`complete_gracefully`](RetirePool::complete_gracefully),
//!   and [`on_complete`](RetirePool::on_complete) notifications.
//! - [`retire_into`] and [`retire_into_with`]: arm a retirement on an owned stream whose
//!   continuation runs on a lattice worker once the backend callback fires or the device is
//!   declared dead.
//! - [`Continuation`], [`Parcel`], [`RetireError`], and [`Retirements`]: continuation frame,
//!   refusal payload, and per-stream retirement sequence counter.

#![forbid(unsafe_code)]

pub mod continuation;
pub mod notify;
pub mod pool;

pub use continuation::{Continuation, Parcel, RetireError};
pub use notify::{RetireNotify, SlotNotify};
pub use pool::{
    DEFAULT_RETIRE_CHUNK_SIZE, RetirePool, RetirePoolSpec, Retirements, retire_into,
    retire_into_with,
};
