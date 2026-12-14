//! Shared lane pool opening: [`open_shared_lanes`] and [`SharedLanes`].

use std::sync::Arc;

use euhedral_graph::{LaneId, LanePool};

use crate::{Gpu, GpuError, Lane, Stream, StreamOptions};

/// A device's lanes as a typed pool that any worker submits to (`Send + Sync`).
pub struct SharedLanes<L: Lane> {
    /// Typed lane pool: lane `i` matches the `i`-th entry passed to [`open_shared_lanes`].
    pub pool: Arc<LanePool<L>>,
    /// Query-only view of [`pool`](Self::pool) sharing its failure domain and dead flag.
    pub queues: Arc<LanePool>,
}

impl<L: Lane> std::fmt::Debug for SharedLanes<L> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedLanes")
            .field("lanes", &self.pool.len())
            .finish()
    }
}

/// Opens a device's lanes as one typed pool of shared lanes (`1..=64`).
///
/// Drops the single-owner stream handles immediately; each shared lane keeps its underlying queue
/// alive until the last handle drops. Returns `Err(GpuError::Invalid)` for 0 or more than 64 lanes.
pub fn open_shared_lanes<G: Gpu>(
    gpu: &Arc<G>,
    lanes: &[(&str, StreamOptions)],
) -> Result<SharedLanes<<G::Stream as Stream>::Lane>, GpuError> {
    if lanes.is_empty() || lanes.len() > 64 {
        return Err(GpuError::Invalid("a pool has 1 to 64 lanes".into()));
    }
    let names: Vec<&str> = lanes.iter().map(|(name, _)| *name).collect();
    let options: Vec<StreamOptions> = lanes.iter().map(|(_, options)| *options).collect();
    let streams = gpu.open_lanes_at(LaneId(0), &names, &options)?;
    let handles = streams.iter().map(Stream::shared).collect();
    drop(streams);
    let pool = Arc::new(LanePool::typed(handles)?);
    let queues = pool.as_queues();
    Ok(SharedLanes { pool, queues })
}
