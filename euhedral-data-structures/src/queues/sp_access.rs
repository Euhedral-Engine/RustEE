// verus: proven
mod native;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;

#[cfg(verus_keep_ghost)]
pub(super) use native::won_ledger;
pub(super) use native::{ChunkEntry, QueueWord};
