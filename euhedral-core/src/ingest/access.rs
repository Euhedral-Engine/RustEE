// verus: trusted
//! The ownership permission exists only in proof builds and occurs only in erased fields.

#[cfg(verus_keep_ghost)]
pub(super) type Permission<T> = euhedral_data_structures::sync::OwnedPermission<Option<T>>;

#[cfg(not(verus_keep_ghost))]
pub(super) type Permission<T> = vstd::prelude::Ghost<T>;
