// verus: trusted
//! Cache-line padded atomics and lock-free queues used by Euhedral.
//!
//! Upstream pads fields with dead `long` members; here a `#[repr(align(128))]` wrapper does the same
//! job, applied to the same groups of fields in the same order. Java's `getPlain`/`setPlain` have no
//! atomic-free counterpart on a shared `&self`, so they map to relaxed operations.
//!
//! A [`queues::Queue`] issues at most one live handle for a single role. Producing or consuming items
//! through that handle requires `&mut self`. Multi-role handles can be cloned.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]

// Verus requires its prelude at the crate root.
#[allow(
    unused_imports,
    reason = "cargo verus checks that the crate imports the prelude"
)]
use vstd::prelude::*;

pub mod atomics;
mod box_lease;
mod cleanup;
pub mod collections;
pub mod pool;
pub mod queues;
pub mod sync;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/collections_client.rs"]
mod collections_client;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/plain_queue_client.rs"]
mod plain_queue_client;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/queue_checkout.rs"]
mod queue_checkout;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/spsc_consumer_client.rs"]
mod spsc_consumer_client;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/mpmc_consumer_client.rs"]
mod mpmc_consumer_client;

#[cfg(verus_keep_ghost)]
#[path = "../tests/unit/partitioned_queue_client.rs"]
mod partitioned_queue_client;

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
