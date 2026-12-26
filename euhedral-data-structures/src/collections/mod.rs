// verus: trusted
//! Plain, zero-steady-state-allocation collections for single-owner hot paths.
//!
//! - [`IndexedHeap`]: tombstone-free binary min-heap keyed by dense `usize` slot indices (use
//!   `std::cmp::Reverse` for max-heap ordering).
//! - [`Slab`]: dense slot table with stable `usize` indices and an intrusive `O(1)` free list.
//! - [`ListHead`] and [`ListLink`]: index-based intrusive doubly-linked lists operating over a
//!   [`Slab`], `Vec`, or slice via [`SlotStore`].
//! - [`IndexPool`]: preallocated fixed-capacity free-index stack with `O(1)` double-release
//!   protection.
//! - [`U32SlotMap`]: fixed power-of-two capacity open-addressing `u32 -> usize` hash map with
//!   bitmask indexing and tombstone-free backward-shift deletion.

pub mod index_pool;
pub mod indexed_heap;
pub mod intrusive_list;
pub mod slab;
pub mod u32_slot_map;
mod u32_slot_map_support;
pub(crate) mod vec_support;
#[cfg(verus_keep_ghost)]
mod verus;

pub use index_pool::IndexPool;
pub use indexed_heap::{IndexedHeap, IndexedHeapIter};
#[cfg(verus_keep_ghost)]
pub use intrusive_list::LinkProjection;
pub use intrusive_list::{ListHead, ListIter, ListLink, SlotStore};
pub use slab::{Slab, SlabDrain, SlabIter, SlabIterMut};
pub use u32_slot_map::{SlotMapCapacityError, SlotMapFull, U32SlotMap, U32SlotMapIter};

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
