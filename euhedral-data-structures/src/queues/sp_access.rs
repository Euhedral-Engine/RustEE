// verus: proven
mod native;
#[cfg(verus_keep_ghost)]
mod verus;

pub(super) use native::{ChunkEntry, QueueWord, wait_for_entry};
