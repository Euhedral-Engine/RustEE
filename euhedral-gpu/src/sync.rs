//! The atomics the lock-free marker ring and handle pool are built from. A build with `--cfg loom`
//! swaps them for the `loom` model checker's, which explores every interleaving the memory model allows.

#[cfg(all(loom, test))]
pub(crate) use loom::cell::UnsafeCell;
#[cfg(loom)]
pub(crate) use loom::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
#[cfg(not(loom))]
pub(crate) use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
