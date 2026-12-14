//! Partitioned work for a lattice: see the module README.

pub mod pool;
pub mod source;
pub mod waiting;

pub use pool::{DEFAULT_CHUNK, WorkPool, WorkPoolError, WorkPoolSpec};
pub use source::{Readiness, WorkSource, WorkSourceSpec};
pub use waiting::{Deferrable, Deferred, Wait};

#[cfg(test)]
#[path = "../../tests/unit/work_pool.rs"]
mod tests;

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
