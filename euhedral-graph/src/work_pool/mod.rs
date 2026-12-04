//! Partitioned work for a lattice: see the module README.

mod pool;
mod source;
mod waiting;

pub use pool::{WorkPool, WorkPoolError, WorkPoolSpec};
pub use source::{Readiness, WorkSource};
pub use waiting::{Deferrable, Wait};

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
