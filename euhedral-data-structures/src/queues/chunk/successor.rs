// verus: proven

pub(super) mod native;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;

pub(in crate::queues) use native::ChunkNext;
