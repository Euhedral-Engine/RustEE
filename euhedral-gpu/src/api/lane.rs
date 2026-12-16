//! Shared lane submission traits and lane bundle alias.

use std::fmt;
use std::sync::Arc;

use euhedral_graph::{LaneControl, LaneId, LanePool, Marker, Timeline};

use crate::{Args, Enqueue, Gpu, GpuError, GraphHold, Kernel, Launch, RawStream};

/// Pool and single-owner streams returned by [`Gpu::open_lanes`]: stream `i` is lane `i`.
pub type Lanes<G> = (Arc<LanePool>, Vec<<G as Gpu>::Stream>);

/// Shared submit and query handle for one ordered device queue (`Send + Sync`).
///
/// Use a shared `Lane` (via [`open_shared_lanes`](crate::open_shared_lanes) or
/// [`Stream::shared`](crate::Stream::shared)) whenever multiple workers, sessions, or overlapping
/// runtimes submit to the same lane; an owned [`Stream`](crate::Stream) cannot be reopened once
/// opened or dropped. Plain operations run concurrently while cross-lane wait batches, graph
/// replays, and lent raw-stream library calls serialize exclusively on the lane via
/// [`SubmitGate`](crate::SubmitGate). Shared lanes keep no values; callers retain buffers in a
/// [`GraphHold`].
///
/// `euhedral-gpu` provides no blocking host wait on a [`Marker`] by design. To free memory or
/// release host resources once queued work completes without blocking a host thread or
/// synchronizing the device context, arm a [`RetireSlot`](euhedral_graph::RetireSlot) via
/// [`LaneControl::notify_retired`] or retire through [`RetirePool`](crate::RetirePool) (using
/// [`RetirePool::complete_gracefully`](crate::RetirePool::complete_gracefully) and
/// [`RetirePool::on_complete`](crate::RetirePool::on_complete) when draining a pool).
pub trait Lane: Timeline + LaneControl + Sized + 'static {
    type Gpu: Gpu;
    type Enqueue<'a>: LaneEnqueue<Kernel = <Self::Gpu as Gpu>::Kernel> + LaneStream
    where
        Self: 'a;
    /// Enqueue handle for [`submit_held`](Self::submit_held) that routes kept values into a
    /// [`GraphHold`].
    type Held<'a>: Enqueue<Kernel = <Self::Gpu as Gpu>::Kernel> + LaneStream
    where
        Self: 'a;

    /// This lane's id in its pool.
    fn lane(&self) -> LaneId;

    /// Runs `f` to enqueue work on this lane from any worker thread.
    fn submit<R>(
        &self,
        f: impl FnOnce(&mut Self::Enqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError>;

    /// Reserves a marker, runs `f`, and records the marker after `f`'s work.
    ///
    /// Returns `Err(GpuError::Busy)` before running `f` if no marker slot is free. Equivalent to
    /// [`submit_marked_after`](Self::submit_marked_after) with empty `waits`.
    fn submit_marked<R>(
        &self,
        f: impl FnOnce(&mut Self::Enqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.submit_marked_after(&[], f)
    }

    /// Validates `waits`, reserves a marker, orders work behind `waits`, runs `f`, and records the
    /// marker.
    ///
    /// Validation and marker reservation happen before any device wait or call to `f`, so
    /// `Err(GpuError::Invalid)` or `Err(GpuError::Busy)` leaves no waits on the lane and does not
    /// run `f`. When `waits` is non-empty, waits and `f` serialize exclusively on the lane.
    ///
    /// Device waits (`cuStreamWaitEvent` on CUDA) accept only markers from lanes opened in the same
    /// [`Gpu::open_lanes`], [`Gpu::open_lanes_at`], or
    /// [`open_shared_lanes`](crate::open_shared_lanes) call; markers from other pools or foreign
    /// host-advanced `Timeline`s return `Err(GpuError::Invalid)` (wait on the host instead, such as
    /// `EdgeKind::Completion` in `StageGraph`, or open external GPU library lanes in the same call
    /// and lend them via [`LaneStream::raw_stream`]).
    ///
    /// **Non-reentrant when `waits` is non-empty:** do not submit to the same lane again inside
    /// `f` (for example via `lane.submit*`, `lane.mark`, `Graph::replay_on`, or
    /// `SharedGraphCache::run*`) when `waits` is non-empty -- doing so deadlocks on `CudaQueue`
    /// and panics on `FakeQueue`. Callers driving `SharedGraphCache` with cross-lane waits should
    /// pass empty waits to [`submit_marked`](Self::submit_marked) and pass `waits` into
    /// `SharedGraphCache::run_after(..., waits, ...)`.
    fn submit_marked_after<R>(
        &self,
        waits: &[Marker],
        f: impl FnOnce(&mut Self::Enqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError>;

    /// Runs `f` on this lane, adding values kept via [`Enqueue::keep`] into `hold`.
    fn submit_held<R>(
        &self,
        hold: &mut GraphHold,
        f: impl FnOnce(&mut Self::Held<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError>;

    /// Records a marker after work submitted so far. Returns `Err(GpuError::Busy)` if no marker
    /// slot is free.
    ///
    /// Markers are queried non-blockingly through [`LanePool::reached`] or ordered on the device
    /// through [`submit_marked_after`](Self::submit_marked_after); there is no blocking host wait
    /// on a `Marker`. For teardown after queued work, arm a
    /// [`RetireSlot`](euhedral_graph::RetireSlot) via [`LaneControl::notify_retired`] or retire
    /// through [`RetirePool`](crate::RetirePool).
    fn mark(&self) -> Result<Marker, GpuError>;
}

/// Core device operations enqueued on a shared lane, owned stream, or recurring sequence pass.
pub trait LaneEnqueue {
    type Kernel: Kernel;

    /// Launches `kernel`.
    ///
    /// # Safety
    /// `args` must match the kernel's parameter layout and every address accessed by the kernel
    /// must remain valid until the work retires.
    unsafe fn launch(
        &mut self,
        kernel: &Self::Kernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError>;

    /// Copies `bytes` from host memory `src` to device address `dst`.
    ///
    /// # Safety
    /// Both ranges must be valid, unaliased for the access, and stay live until the work retires.
    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError>;

    /// Copies `bytes` from device address `src` to host memory `dst`.
    ///
    /// # Safety
    /// As [`copy_to_device`](Self::copy_to_device).
    unsafe fn copy_to_host(&mut self, dst: *mut u8, src: u64, bytes: usize)
    -> Result<(), GpuError>;

    /// Copies `bytes` between device addresses.
    ///
    /// # Safety
    /// As [`copy_to_device`](Self::copy_to_device).
    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError>;

    /// Copies `rows` rows of `row_bytes` bytes between pitched device buffers.
    ///
    /// Returns `Err(GpuError::Invalid)` if either pitch is shorter than `row_bytes` or the address
    /// span overflows `usize`. Zero `rows` or zero `row_bytes` enqueues nothing on the device.
    ///
    /// # Safety
    /// As [`copy_to_device`](Self::copy_to_device) for every row; source and destination rows must
    /// not overlap.
    unsafe fn copy_pitched_on_device(
        &mut self,
        dst: u64,
        dst_pitch: usize,
        src: u64,
        src_pitch: usize,
        row_bytes: usize,
        rows: usize,
    ) -> Result<(), GpuError>;

    /// Fills `bytes` at device address `dst` with `value`.
    ///
    /// # Safety
    /// As [`copy_to_device`](Self::copy_to_device).
    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError>;

    /// Inserts an explicit memory barrier between preceding and subsequent operations in this
    /// submission. Backends with implicit stream ordering (such as CUDA) treat this as a no-op;
    /// backends that allow independent dispatches to overlap (such as Vulkan) emit a pipeline
    /// barrier so subsequent operations observe prior writes.
    fn barrier(&mut self) -> Result<(), GpuError> {
        Ok(())
    }
}

/// Access to the underlying driver stream for external library calls during a submission.
///
/// On a shared lane, requesting [`raw_stream`](Self::raw_stream) acquires exclusive submission
/// access on the lane's [`SubmitGate`](crate::SubmitGate) for the remainder of the closure and
/// lends the lane's stream directly. Once `raw_stream` has been called on a shared lane, do not
/// re-enter the same lane through another `Lane` or `Graph::replay_on` call before the closure
/// returns -- doing so deadlocks on `CudaQueue` and panics on `FakeQueue`. In a recording, probe,
/// or update pass there is no stream to lend, so `raw_stream` returns `None` and sets
/// [`Sequence::library_stream_requested`](crate::Sequence::library_stream_requested).
///
/// Caller contract for the lent stream:
/// - Enqueue only self-completing work; never synchronize, destroy, or capture the stream.
/// - Keep the backend device context restored if a library call changes it.
/// - Keep every pointer read or written by the library work valid until retirement.
pub trait LaneStream: LaneEnqueue {
    /// Backend stream handle type.
    type Raw: Copy + fmt::Debug;

    /// Returns the stream handle lent for the lifetime of `&self`, or `None` during a sequence pass.
    fn raw_stream(&self) -> Option<RawStream<'_, Self::Raw>>;
}
