// verus: trusted
//! Build glue for read-modify-write history proofs shared by the pool allocators.

#[cfg(verus_keep_ghost)]
#[path = "verus/history.rs"]
pub(super) mod history;

#[cfg(verus_keep_ghost)]
#[path = "free_index_stack/verus/bitmap.rs"]
pub(super) mod free_index_bitmap;

#[cfg(verus_keep_ghost)]
#[path = "free_index_stack/verus/construction.rs"]
pub(super) mod free_index_construction;

#[cfg(verus_keep_ghost)]
pub(super) use super::banked_lifo::trusted::LinkDirectory as FreeIndexBitmapDirectory;
#[cfg(verus_keep_ghost)]
pub(super) use euhedral_weak_memory::thread_view::ViewSeen as FreeIndexBitmapView;
#[cfg(verus_keep_ghost)]
pub(super) use free_index_bitmap::{
    Key as FreeIndexBitmapKey, Owners as FreeIndexBitmapOwners, State as FreeIndexBitmapState,
    bitmap_owners::Instance as FreeIndexBitmapInstance,
};
#[cfg(verus_keep_ghost)]
pub(super) use vstd::shared::Shared as FreeIndexBitmapHandle;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::tokens::InstanceId as FreeIndexBitmapCatalog;
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapHandle<T> = T;
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapKey = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapState = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapInstance = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapDirectory = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapOwners = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapView = ();

#[cfg(not(verus_keep_ghost))]
pub(super) type FreeIndexBitmapCatalog = ();
