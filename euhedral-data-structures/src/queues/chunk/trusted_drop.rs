// verus: trusted
//! Destructor, concurrency auto-trait, Loom switching, layout, and erased-type boundaries for chunks.

#[cfg(not(loom))]
#[path = "access.rs"]
pub(super) mod access;
#[cfg(loom)]
#[path = "loom_access.rs"]
pub(super) mod loom_access;

#[cfg(not(loom))]
pub(super) use access::{Cell, Cursor};
#[cfg(loom)]
pub(super) use loom_access::{Cell, Cursor};

#[path = "../../../tests/unit/queues/chunk/growing_boundary/linked_handoff.rs"]
pub(in crate::queues) mod linked_handoff;

#[cfg(not(loom))]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicPtr, AtomicU8};

use super::{ByteTag, Chunk, ChunkNext, ChunkPool, PointerTag, SlotStorage};

#[cfg(verus_keep_ghost)]
pub use super::compact_payload::{
    CompactPublication as CompactPublished, CompactRead as CompactReadable,
};
#[cfg(verus_keep_ghost)]
pub use super::tagged_payload::{
    PublishedValue as TaggedPublished, ReadableValue as TaggedReadable,
};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use crate::cleanup::Dropped as SlotDropped;

#[cfg(not(verus_keep_ghost))]
pub type CompactPublished<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub type CompactReadable<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub type TaggedPublished<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub type TaggedReadable<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SlotDropped<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(not(loom))]
const _: () = assert!(size_of::<Cursor>() == size_of::<AtomicUsize>());
#[cfg(not(loom))]
const _: () = assert!(align_of::<Cursor>() == align_of::<AtomicUsize>());
#[cfg(not(loom))]
const _: () = assert!(size_of::<Cell<()>>() == size_of::<AtomicPtr<()>>());
#[cfg(not(loom))]
const _: () = assert!(align_of::<Cell<()>>() == align_of::<AtomicPtr<()>>());
const _: () = assert!(size_of::<ChunkNext<()>>() == size_of::<AtomicPtr<()>>());
const _: () = assert!(align_of::<ChunkNext<()>>() == align_of::<AtomicPtr<()>>());
const _: () = assert!(size_of::<ByteTag>() == size_of::<AtomicU8>());
const _: () = assert!(align_of::<ByteTag>() == align_of::<AtomicU8>());
const _: () = assert!(size_of::<PointerTag>() == size_of::<AtomicPtr<u8>>());
const _: () = assert!(align_of::<PointerTag>() == align_of::<AtomicPtr<u8>>());

impl<T, S: SlotStorage<T>> Drop for Chunk<T, S> {
    fn drop(&mut self) {
        self.drop_slots();
    }
}

impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S> {
    fn drop(&mut self) {
        self.ring.destroy(self.ring_mask);
    }
}

unsafe impl<T: Send, S: SlotStorage<T>> Send for ChunkPool<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for ChunkPool<T, S> {}

vstd::prelude::verus! {

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unchecked in-bounds slice indexing with `no_unwind`, matching `vstd::std_specs::slice::get_unchecked`.
#[verifier::external_body]
#[inline(always)]
pub(super) unsafe fn slice_get_unchecked<T>(slice: &[T], index: usize) -> (slot: &T)
    requires index < slice@.len(),
    ensures *slot == slice@[index as int],
    opens_invariants none
    no_unwind
{
    debug_assert!(index < slice.len());
    // SAFETY: The caller proved `index < slice.len()`.
    unsafe { slice.get_unchecked(index) }
}

} // verus!

#[cfg(all(loom, test))]
#[path = "../../../tests/unit/queues/chunk_loom.rs"]
mod loom_tests;
