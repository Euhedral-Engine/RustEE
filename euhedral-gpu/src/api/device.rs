//! Device trait, device attributes, and stream/compile/kernel option types.

use std::fmt;
use std::path::PathBuf;
use std::sync::Arc;

use euhedral_graph::{LaneId, LanePool};

use crate::{
    Fingerprint, GpuError, Graph, GraphHold, Kernel, Lanes, Module, Rerecorded, Sequence, Stream,
};

/// A device and its backend.
///
/// Thread safe (`Send + Sync`).
pub trait Gpu: Send + Sync + fmt::Debug + Sized + 'static {
    type Stream: Stream<Gpu = Self>;
    type Module: Module<Gpu = Self>;
    type Kernel: Kernel;
    type Graph: Graph<Gpu = Self>;
    type Sequence<'a>: Sequence<Kernel = Self::Kernel>;

    /// Opens streams `names[i]` as lane `i` of a new pool (1 to 64 names), all configured with
    /// `options`. Returns the shared lane pool and the single-owner submitters.
    fn open_lanes(
        self: &Arc<Self>,
        names: &[&str],
        options: StreamOptions,
    ) -> Result<Lanes<Self>, GpuError> {
        let streams = self.open_lanes_at(LaneId(0), names, &vec![options; names.len()])?;
        let queues = streams.iter().map(Stream::queue).collect();
        Ok((Arc::new(LanePool::new(queues)?), streams))
    }

    /// Opens streams for lanes `first..first + names.len()` of an externally built pool
    /// (`LanePoolBuilder::reserve`), applying `options[i]` to `names[i]`.
    ///
    /// Open all streams that need device-side waits against one another (including lanes lent to
    /// external GPU libraries via [`LaneStream::raw_stream`](crate::LaneStream::raw_stream)) in the
    /// same call; markers from other calls or foreign host-advanced `Timeline`s are refused by
    /// [`Stream::await_marker`] with `Err(GpuError::Invalid)`. Owned [`Stream`] submitters cannot
    /// be reopened on an existing lane. CUDA owned streams expose query-only handles. Use
    /// [`open_shared_lanes`](crate::open_shared_lanes) for shared submission. Returns
    /// `Err(GpuError::Invalid)` for empty names, mismatched option counts, or lanes past 63.
    fn open_lanes_at(
        self: &Arc<Self>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
    ) -> Result<Vec<Self::Stream>, GpuError>;

    /// Opens the specified lane range for shared submission without returning owned submitters.
    fn open_shared_lanes_at(
        self: &Arc<Self>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
    ) -> Result<Vec<Arc<<Self::Stream as Stream>::Lane>>, GpuError> {
        let streams = self.open_lanes_at(first, names, options)?;
        Ok(streams.iter().map(Stream::shared).collect())
    }

    /// Fixed device limits queried once when the device is opened. Makes no driver call.
    fn attributes(&self) -> DeviceAttributes;

    /// The device's first sticky fault, once one has been observed.
    fn poisoned(&self) -> Option<GpuError>;

    /// Runs `f` once for real on `streams` and records it as a reusable [`Graph`].
    ///
    /// Pointers named by `f` (including host buffers) must remain valid until the graph drops.
    /// Other streams fork from `streams[0]` at start and join it at end. A capture failure returns
    /// `Err(GpuError::Capture)` while leaving the real submission intact.
    fn record<F>(&self, streams: &mut [&mut Self::Stream], f: F) -> Result<Self::Graph, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Records `f` again into `graph`, updating in place when the shape allows or instantiating a
    /// new executable otherwise.
    fn rerecord<F>(
        &self,
        graph: &mut Self::Graph,
        streams: &mut [&mut Self::Stream],
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Runs `f` once for real over shared `lanes` and records it.
    ///
    /// Kept buffers are added to `hold` regardless of capture outcome so the caller keeps them
    /// alive until the device work finishes.
    fn record_on<F>(
        &self,
        lanes: &[&<Self::Stream as Stream>::Lane],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Self::Graph, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Records `f` again into `graph` over shared `lanes`.
    fn rerecord_on<F>(
        &self,
        graph: &mut Self::Graph,
        lanes: &[&<Self::Stream as Stream>::Lane],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Computes the shape fingerprint of `f` over `streams` streams without touching the device.
    fn fingerprint<F>(&self, streams: usize, f: F) -> Result<Fingerprint, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Applies updated kernel arguments from `f` to `graph`. Returns `Err(GpuError::ShapeChanged)`
    /// without applying anything if the sequence shape differs.
    fn update<F>(&self, graph: &mut Self::Graph, f: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>;

    /// Checks whether `f` matches `graph`'s recorded shape and arguments without applying updates.
    /// Returns `Ok(None)` when the backend cannot tell; returns `Err(GpuError::ShapeChanged)` on
    /// shape mismatch.
    fn unchanged<F>(&self, _graph: &mut Self::Graph, _f: F) -> Result<Option<bool>, GpuError>
    where
        F: FnOnce(&mut Self::Sequence<'_>) -> Result<(), GpuError>,
    {
        Ok(None)
    }
}

/// How the device schedules a stream's work relative to other streams.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StreamPriority {
    /// Default driver priority.
    #[default]
    Normal,
    /// Highest stream priority offered by the device.
    High,
}

/// Fixed device limits used by launch planners and memory budgeters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceAttributes {
    /// Multiprocessor count (`CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT`).
    pub multiprocessors: u32,
    /// Per-block opt-in dynamic shared memory limit in bytes
    /// (`CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN`).
    pub max_shared_memory_per_block_optin: u32,
    /// Maximum resident threads per multiprocessor
    /// (`CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_MULTIPROCESSOR`).
    pub max_threads_per_multiprocessor: u32,
}

impl DeviceAttributes {
    /// Maximum threads that can reside across all multiprocessors at once.
    pub fn max_resident_threads(&self) -> u64 {
        u64::from(self.multiprocessors) * u64::from(self.max_threads_per_multiprocessor)
    }
}

/// Configuration for opening a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamOptions {
    /// Maximum markers outstanding on the stream (size of its event pool).
    pub markers: u32,
    /// Device scheduling priority hint.
    pub priority: StreamPriority,
    /// Maximum timed spans open or unread at once (`0` disables timed spans).
    pub spans: u32,
}

impl Default for StreamOptions {
    fn default() -> Self {
        Self {
            markers: 256,
            priority: StreamPriority::Normal,
            spans: 16,
        }
    }
}

/// Options for runtime kernel compilation (`Module::from_source`).
#[derive(Clone, Debug, Default)]
pub struct CompileOptions {
    /// Program name used in compiler diagnostics (`"module.cu"` when empty).
    pub name: String,
    /// Extra compiler options; the backend supplies the architecture flag.
    pub options: Vec<String>,
    /// Include search directories (not part of the cache key).
    pub include_paths: Vec<PathBuf>,
    /// In-memory headers `(include_name, contents)` (part of the cache key).
    pub headers: Vec<(String, String)>,
    /// Optional on-disk cache directory for compiled images.
    pub cache_dir: Option<PathBuf>,
    /// Explicit runtime compiler library path; uses backend search order when `None`.
    pub compiler: Option<PathBuf>,
    /// Target architecture-specific machine code (`sm_XYa`) with no fallback to generic or PTX.
    pub arch_specific: bool,
}

/// Opt-in limits applied when looking up a kernel (`Module::kernel_with`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KernelOptions {
    /// Maximum dynamic shared memory in bytes a launch may request (`0` leaves driver default).
    pub max_dynamic_shared_bytes: u32,
}
