// verus: proven
mod native;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;

pub(super) use native::{ChunkEntry, QueueWord};
#[cfg(verus_keep_ghost)]
pub(super) use native::{ReadPermit, RefusalLimit, counter_limits, won_ledger};
