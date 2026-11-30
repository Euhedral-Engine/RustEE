//! Plain, zero-steady-state-allocation collections for single-owner hot paths.
//!
//! - [`IndexedHeap`]: tombstone-free binary min-heap keyed by dense `usize` slot indices (use
//!   `std::cmp::Reverse` for max-heap ordering).
//! - [`Slab`]: dense slot table with stable `usize` indices and an intrusive `O(1)` free list.
//! - [`ListHead`] and [`ListLink`]: index-based intrusive doubly-linked lists operating over a
//!   [`Slab`], `Vec`, or slice via [`SlotStore`].
//! - [`IndexPool`]: preallocated fixed-capacity free-index stack with `O(1)` double-release
//!   protection.

mod index_pool;
mod indexed_heap;
mod intrusive_list;
mod slab;

pub use index_pool::IndexPool;
pub use indexed_heap::{IndexedHeap, IndexedHeapIter};
pub use intrusive_list::{ListHead, ListIter, ListLink, SlotStore};
pub use slab::{Slab, SlabDrain, SlabIter, SlabIterMut};

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
