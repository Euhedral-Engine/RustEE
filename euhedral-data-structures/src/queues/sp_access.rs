// verus: proven
mod native;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;

pub(super) use native::{ChunkEntry, QueueWord};
