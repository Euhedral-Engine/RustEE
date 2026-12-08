//! Partitioned work for a lattice: see the module README.

mod pool;
mod source;
mod waiting;

pub(crate) use pool::DEFAULT_CHUNK;
pub use pool::{WorkPool, WorkPoolError, WorkPoolSpec};
pub use source::{Readiness, WorkSource, WorkSourceSpec};
pub use waiting::{Deferrable, Wait};

#[cfg(test)]
#[path = "../../tests/unit/work_pool.rs"]
mod tests;

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
