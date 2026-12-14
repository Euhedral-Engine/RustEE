//! Atomics backing the lock-free event pool. A build with `--cfg loom` swaps them for the `loom`
//! model checker's equivalents to explore every interleaving the memory model allows.

#[cfg(loom)]
pub(crate) use loom::sync::atomic::{AtomicU32, AtomicU64, Ordering};
#[cfg(not(loom))]
pub(crate) use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
