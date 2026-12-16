//! Vulkan command queues, streams, timeline-semaphore markers, spans, and submission handles.

use std::any::Any;
use std::cell::{Cell, UnsafeCell};
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_data_structures::queues::{Consumer, PlainQueue, Single};
use euhedral_graph::{
    ControlError, FailureDomain, LaneControl, LaneId, Marker, QueueId, RetireSlot, Timeline,
};
use euhedral_memory::vulkan::{StagingRing, VulkanDevice, ash, vk};

use crate::lanes::Kept;
use crate::lanes::hold::Frozen;
use crate::lanes::spans::{Span, SpanBook};
use crate::retire::Retirements;
use crate::{
    Args, Enqueue, GpuError, GraphHold, Kernel, Lane, LaneEnqueue, LaneStream, Launch,
    POISONED_STATUS, RawStream, RetireNotify, RetireTicket, Stream, StreamOptions, SubmitGate,
};

use super::barrier::{MemoryBarrier, record_barrier};
use super::device::{DeferredDestroy, VulkanGpu};
use super::error::{classify, control_error};
use super::module::{PipelineHandle, VulkanArgsMode, VulkanKernel};
use super::retire::RetireQueue;
use super::transfer::{
    CopyBackChunk, CopyBackProducer, CopyBackQueue, PendingCopyBack, TransferScratch,
    VulkanCopyBackSource, acquire_staging_chunks, ensure_staging, record_copy_on_device,
    record_copy_pitched_on_device, record_copy_to_device, record_copy_to_host, record_memset,
};

/// Reference-counted Vulkan timeline semaphore and atomic sequence counters for one lane.
///
/// Kept alive by its owning [`VulkanQueue`], by peer lanes in the same pool, and by any deferred
/// teardown entry waiting for its submitted work to retire.
pub(crate) struct TimelineState {
    device: Arc<VulkanDevice>,
    id: QueueId,
    lane: LaneId,
    semaphore: vk::Semaphore,
    issued: AtomicU64,
    completed: AtomicU64,
}

// SAFETY: `vk::Semaphore` is a non-dispatchable handle owned by `device`; timeline semaphore
// queries (`vkGetSemaphoreCounterValue`) and waits are thread safe per the Vulkan specification.
unsafe impl Send for TimelineState {}
// SAFETY: as above.
unsafe impl Sync for TimelineState {}

impl fmt::Debug for TimelineState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TimelineState")
            .field("id", &self.id)
            .field("lane", &self.lane)
            .field("semaphore", &self.semaphore)
            .field("issued", &self.issued.load(Ordering::Relaxed))
            .field("completed", &self.completed.load(Ordering::Relaxed))
            .finish()
    }
}

impl TimelineState {
    fn new(gpu: &VulkanGpu, id: QueueId, lane: LaneId) -> Result<Arc<Self>, GpuError> {
        let mut type_info = vk::SemaphoreTypeCreateInfo::default()
            .semaphore_type(vk::SemaphoreType::TIMELINE)
            .initial_value(0);
        let create_info = vk::SemaphoreCreateInfo::default().push_next(&mut type_info);
        // SAFETY: `create_info` and `type_info` stay live across the call on this valid device.
        let semaphore = unsafe { gpu.raw_device().create_semaphore(&create_info, None) }
            .map_err(|code| gpu.check("vkCreateSemaphore", code).unwrap_err())?;
        Ok(Arc::new(Self {
            device: gpu.device().clone(),
            id,
            lane,
            semaphore,
            issued: AtomicU64::new(0),
            completed: AtomicU64::new(0),
        }))
    }

    pub(crate) fn raw(&self) -> vk::Semaphore {
        self.semaphore
    }

    pub(crate) fn issued(&self) -> u64 {
        self.issued.load(Ordering::Acquire)
    }

    pub(crate) fn set_issued(&self, seq: u64) {
        self.issued.store(seq, Ordering::Release);
    }

    pub(crate) fn advance_completed(&self, value: u64) -> u64 {
        self.completed.fetch_max(value, Ordering::AcqRel).max(value)
    }

    /// Queries the timeline semaphore counter non-blockingly and advances cached completion without
    /// running retirement callbacks or poisoning the GPU.
    pub(crate) fn poll_nonblocking_raw(&self, device: &ash::Device) -> Result<u64, vk::Result> {
        // SAFETY: `self.semaphore` is a live timeline semaphore belonging to `device`.
        let value = unsafe { device.get_semaphore_counter_value(self.semaphore) }?;
        Ok(self.advance_completed(value))
    }
}

impl Drop for TimelineState {
    fn drop(&mut self) {
        // SAFETY: last reference to this timeline semaphore; no in-flight wait or signal remains.
        unsafe {
            self.device
                .raw_device()
                .destroy_semaphore(self.semaphore, None)
        };
    }
}

/// Drop guard that destroys a newly created `vk::QueryPool` if lane setup fails before ownership
/// transfers to [`VulkanStream`].
struct QueryPoolGuard {
    device: Arc<VulkanDevice>,
    pool: Option<vk::QueryPool>,
}

impl QueryPoolGuard {
    fn take(mut self) -> Option<vk::QueryPool> {
        self.pool.take()
    }
}

impl Drop for QueryPoolGuard {
    fn drop(&mut self) {
        if let Some(pool) = self.pool.take() {
            // SAFETY: `pool` was never submitted to a queue and belongs to `self.device`.
            unsafe { self.device.raw_device().destroy_query_pool(pool, None) };
        }
    }
}

pub(crate) struct ResolvedWait {
    pub(crate) timeline: Arc<TimelineState>,
    pub(crate) value: u64,
}

/// Outcome of a pre-recorded graph submission closure invoked under `VulkanQueue::lane_gate`.
pub(crate) enum GraphSubmitOutcome {
    /// Every segment and the final timeline signal succeeded.
    Submitted,
    /// Failed before any `vkQueueSubmit2` reached a device queue; lane state is untouched.
    FailedBeforeSubmit(&'static str, vk::Result),
    /// Failed after at least one `vkQueueSubmit2` succeeded. `signaled_seq` is `true` if a
    /// best-effort join signaled the lane's timeline at `seq`.
    FailedPartial {
        call: &'static str,
        code: vk::Result,
        signaled_seq: bool,
    },
}

/// Failure classification returned by [`VulkanQueue::submit_graph_replay`] so callers know whether
/// the submitted instance reached a device queue and whether `timeline` was signaled.
pub(crate) enum GraphSubmitFailure {
    /// No `vkQueueSubmit2` reached a device queue; the instance may be recycled or destroyed now.
    BeforeSubmit,
    /// At least one `vkQueueSubmit2` ran and a best-effort join signaled the lane's timeline at
    /// `seq`; the instance must stay alive until `seq` retires.
    PartialSignaled(u64),
    /// At least one `vkQueueSubmit2` ran without signaling the lane's timeline; the instance and
    /// `kept_waits` must never be recycled or destroyed unless the device is lost.
    PartialUnsignaled { kept_waits: Vec<Arc<TimelineState>> },
}

struct InFlightCmd {
    seq: u64,
    cmd: Option<vk::CommandBuffer>,
    /// Keeps peer timeline semaphores alive until this submission retires on the GPU.
    #[allow(
        dead_code,
        reason = "held to keep peer VkSemaphores alive until retirement"
    )]
    waits: Vec<Arc<TimelineState>>,
    /// Keeps bound compute pipelines alive until this submission retires on the GPU.
    #[allow(
        dead_code,
        reason = "held to keep in-flight VkPipelines alive until retirement"
    )]
    pipelines: Vec<Arc<PipelineHandle>>,
}

/// Error produced inside `lane_gate` so Vulkan fault handling (`gpu.check` / `gpu.fail` and any
/// retirement callbacks) runs strictly after all submission gates are released.
enum LockedError {
    Gpu(GpuError),
    VkCall(&'static str, vk::Result),
    VkFail(&'static str, vk::Result),
}

impl LockedError {
    fn resolve(self, gpu: &VulkanGpu) -> GpuError {
        match self {
            Self::Gpu(err) => err,
            Self::VkCall(call, code) => gpu.check(call, code).unwrap_err(),
            Self::VkFail(call, code) => gpu.fail(call, code),
        }
    }
}

/// Command pool, free command buffer ring, in-flight tracker, pending waits, and lazy host
/// staging ring for one lane.
///
/// Accessed exclusively while holding [`VulkanQueue::lane_gate`] (or `&mut self` in `Drop`).
struct CommandPoolState {
    cmd_pool: vk::CommandPool,
    free_cmds: PlainQueue<vk::CommandBuffer>,
    in_flight: PlainQueue<InFlightCmd>,
    pending_waits: Vec<ResolvedWait>,
    staging: Option<StagingRing>,
    copy_back_tx: CopyBackProducer<VulkanCopyBackSource>,
    returned_rx: Option<Consumer<VulkanCopyBackSource, Single>>,
}

// SAFETY: `CommandPoolState` is only accessed under `VulkanQueue::lane_gate.enter_exclusive()` or
// during `&mut self` drop, satisfying Vulkan's host synchronization rules for `VkCommandPool`,
// its `VkCommandBuffer`s, and the lane-owned `StagingRing`.
unsafe impl Send for CommandPoolState {}

impl CommandPoolState {
    fn new(
        gpu: &VulkanGpu,
        queue_family: u32,
        initial_cmds: usize,
        copy_back_tx: CopyBackProducer<VulkanCopyBackSource>,
        returned_rx: Consumer<VulkanCopyBackSource, Single>,
    ) -> Result<Self, GpuError> {
        let pool_info = vk::CommandPoolCreateInfo::default()
            .queue_family_index(queue_family)
            .flags(vk::CommandPoolCreateFlags::RESET_COMMAND_BUFFER);
        // SAFETY: valid device and compute queue family index.
        let cmd_pool = unsafe { gpu.raw_device().create_command_pool(&pool_info, None) }
            .map_err(|code| gpu.check("vkCreateCommandPool", code).unwrap_err())?;

        let mut state = Self {
            cmd_pool,
            free_cmds: PlainQueue::new(initial_cmds.max(8)),
            in_flight: PlainQueue::new(initial_cmds.max(8)),
            pending_waits: Vec::new(),
            staging: None,
            copy_back_tx,
            returned_rx: Some(returned_rx),
        };

        let alloc_info = vk::CommandBufferAllocateInfo::default()
            .command_pool(cmd_pool)
            .level(vk::CommandBufferLevel::PRIMARY)
            .command_buffer_count(initial_cmds as u32);
        // SAFETY: `cmd_pool` was just created on `gpu.raw_device()`.
        match unsafe { gpu.raw_device().allocate_command_buffers(&alloc_info) } {
            Ok(cmds) => {
                for cmd in cmds {
                    let _ = state.free_cmds.offer(cmd);
                }
                Ok(state)
            }
            Err(code) => {
                // SAFETY: `cmd_pool` has no submitted work and is destroyed before returning error.
                unsafe { gpu.raw_device().destroy_command_pool(cmd_pool, None) };
                Err(gpu.check("vkAllocateCommandBuffers", code).unwrap_err())
            }
        }
    }

    fn reclaim_staging(&mut self, completed: u64) {
        if let Some(ring) = &mut self.staging {
            if let Some(rx) = &mut self.returned_rx {
                rx.drain(
                    |source| {
                        if let VulkanCopyBackSource::Lane(chunk) = source {
                            let _ = ring.release_now(chunk);
                        }
                    },
                    u64::MAX,
                );
            }
            ring.reclaim(completed);
        } else if let Some(rx) = &mut self.returned_rx {
            rx.drain(|_source| {}, u64::MAX);
        }
    }

    fn recycle(&mut self, device: &ash::Device, completed: u64) -> Option<vk::Result> {
        self.reclaim_staging(completed);
        let mut first_err = None;
        while self
            .in_flight
            .peek()
            .is_some_and(|entry| entry.seq <= completed)
        {
            let Some(entry) = self.in_flight.poll() else {
                break;
            };
            drop(entry.pipelines);
            drop(entry.waits);
            if let Some(cmd) = entry.cmd {
                // SAFETY: `entry.seq <= completed` guarantees the GPU has finished executing `cmd`,
                // and `lane_gate` guarantees exclusive host access to `cmd_pool`.
                let reset = unsafe {
                    device.reset_command_buffer(cmd, vk::CommandBufferResetFlags::empty())
                };
                match reset {
                    Ok(()) => {
                        let _ = self.free_cmds.offer(cmd);
                    }
                    Err(code) => {
                        if first_err.is_none() {
                            first_err = Some(code);
                        }
                    }
                }
            }
        }
        first_err
    }

    fn acquire_cmd(
        &mut self,
        device: &ash::Device,
        allocated_counter: &AtomicUsize,
    ) -> Result<vk::CommandBuffer, vk::Result> {
        if let Some(cmd) = self.free_cmds.poll() {
            return Ok(cmd);
        }
        let alloc_info = vk::CommandBufferAllocateInfo::default()
            .command_pool(self.cmd_pool)
            .level(vk::CommandBufferLevel::PRIMARY)
            .command_buffer_count(1);
        // SAFETY: `self.cmd_pool` belongs to `device` and `lane_gate` is held.
        let cmds = unsafe { device.allocate_command_buffers(&alloc_info) }?;
        allocated_counter.fetch_add(cmds.len(), Ordering::Relaxed);
        Ok(cmds[0])
    }
}

/// Drop guard that rolls back acquired staging chunks and resets an unsubmitted command buffer
/// back to `free_cmds` on early error or panic unwind without invoking GPU fault callbacks while
/// holding `lane_gate`.
struct ActiveCmd<'a> {
    state: &'a mut CommandPoolState,
    device: &'a ash::Device,
    cmd: Option<vk::CommandBuffer>,
    scratch: TransferScratch,
}

impl<'a> ActiveCmd<'a> {
    fn new(
        state: &'a mut CommandPoolState,
        device: &'a ash::Device,
        cmd: vk::CommandBuffer,
    ) -> Self {
        Self {
            state,
            device,
            cmd: Some(cmd),
            scratch: TransferScratch::default(),
        }
    }

    fn cmd(&self) -> vk::CommandBuffer {
        self.cmd.expect("ActiveCmd accessed after take")
    }

    fn state(&self) -> &CommandPoolState {
        self.state
    }

    fn parts_mut(
        &mut self,
    ) -> (
        vk::CommandBuffer,
        &mut CommandPoolState,
        &mut TransferScratch,
    ) {
        let cmd = self.cmd.expect("ActiveCmd accessed after take");
        (cmd, self.state, &mut self.scratch)
    }

    fn commit(mut self, seq: u64, waits: Vec<Arc<TimelineState>>) {
        let cmd = self.cmd.take().expect("ActiveCmd committed twice");
        if !self.scratch.dtoh_chunks.is_empty() {
            let chunks = std::mem::take(&mut self.scratch.dtoh_chunks);
            // SAFETY: callers of `LaneEnqueue::copy_to_host` guarantee every destination range
            // stays live and unaliased until retirement; `push` runs strictly before
            // `TimelineState::set_issued(seq)` publishes `seq` to any poller.
            unsafe {
                self.state
                    .copy_back_tx
                    .push(PendingCopyBack { seq, chunks });
            }
        }
        if !self.scratch.htod_chunks.is_empty() {
            let ring = self
                .state
                .staging
                .as_mut()
                .expect("htod staging chunks require an initialized StagingRing");
            for chunk in self.scratch.htod_chunks.drain(..) {
                ring.release_on_retire(seq, chunk)
                    .expect("staging chunk belongs to this lane ring and seq is monotonic");
            }
        }
        let pipelines = std::mem::take(&mut self.scratch.used_pipelines);
        self.state.pending_waits.clear();
        let _ = self.state.in_flight.offer(InFlightCmd {
            seq,
            cmd: Some(cmd),
            waits,
            pipelines,
        });
    }
}

impl Drop for ActiveCmd<'_> {
    fn drop(&mut self) {
        if let Some(ring) = &mut self.state.staging {
            for chunk in self.scratch.htod_chunks.drain(..) {
                let _ = ring.release_now(chunk);
            }
            for seg in self.scratch.dtoh_chunks.drain(..) {
                if let VulkanCopyBackSource::Lane(chunk) = seg.into_chunk() {
                    let _ = ring.release_now(chunk);
                }
            }
        }
        if let Some(cmd) = self.cmd.take() {
            // SAFETY: `cmd` was never submitted to a queue, `cmd_pool` has `RESET_COMMAND_BUFFER`,
            // and `lane_gate` is exclusively held.
            if unsafe {
                self.device
                    .reset_command_buffer(cmd, vk::CommandBufferResetFlags::empty())
            }
            .is_ok()
            {
                let _ = self.state.free_cmds.offer(cmd);
            }
        }
    }
}

/// Shared submit and query handle for one Vulkan lane (`Send + Sync`).
///
/// Implements [`Timeline`], [`LaneControl`], and [`Lane`]. Multiple lanes may share one physical
/// `vk::Queue`; each submission acquires the physical queue's [`SubmitGate`] only across
/// `vkQueueSubmit2`.
///
/// **Non-reentrant:** every [`Lane`] submission (`submit`, `submit_marked`, `submit_marked_after`,
/// `submit_held`) holds exclusive access on this lane across recording and `vkQueueSubmit2` even
/// when `waits` is empty. Do not re-enter the same lane from inside a submission closure.
pub struct VulkanQueue {
    gpu: Arc<VulkanGpu>,
    timeline: Arc<TimelineState>,
    /// Timelines of the lanes opened in the same `open_lanes` / `open_lanes_at` call, indexed by
    /// `LaneId`. Cross-lane waits accept only markers from these lanes.
    lanes: Arc<[Option<Arc<TimelineState>>]>,
    name: String,
    lane: LaneId,
    queue_family: u32,
    queue_index: u32,
    raw_queue: vk::Queue,
    vk_queue_gate: Arc<SubmitGate>,
    lane_gate: SubmitGate,
    pool_state: UnsafeCell<CommandPoolState>,
    allocated_cmds: AtomicUsize,
    copy_backs: Arc<CopyBackQueue<VulkanCopyBackSource>>,
    retires: Arc<RetireQueue>,
}

// SAFETY: `pool_state` is accessed only while holding `lane_gate.enter_exclusive()` or in `&mut self`
// drop; `raw_queue` is submitted to only while holding `vk_queue_gate.enter_exclusive()`; all other
// fields are `Send + Sync`.
unsafe impl Send for VulkanQueue {}
// SAFETY: as above.
unsafe impl Sync for VulkanQueue {}

impl fmt::Debug for VulkanQueue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanQueue")
            .field("name", &self.name)
            .field("id", &self.timeline.id)
            .field("lane", &self.lane)
            .field("queue_family", &self.queue_family)
            .field("queue_index", &self.queue_index)
            .field("raw_queue", &self.raw_queue)
            .field("timeline", &self.timeline)
            .field(
                "allocated_cmds",
                &self.allocated_cmds.load(Ordering::Relaxed),
            )
            .finish()
    }
}

impl VulkanQueue {
    /// Returns the underlying physical `vk::Queue` handle.
    pub fn raw_queue(&self) -> vk::Queue {
        self.raw_queue
    }

    /// Returns the compute queue family index this lane submits to.
    pub fn queue_family_index(&self) -> u32 {
        self.queue_family
    }

    /// Returns the queue index within [`queue_family_index`](Self::queue_family_index).
    pub fn queue_index(&self) -> u32 {
        self.queue_index
    }

    /// Returns the `vk::Semaphore` timeline handle tracking this lane's completions.
    pub fn raw_timeline_semaphore(&self) -> vk::Semaphore {
        self.timeline.raw()
    }

    /// Returns the total number of primary command buffers allocated from this lane's pool.
    pub fn allocated_command_buffers(&self) -> usize {
        self.allocated_cmds.load(Ordering::Relaxed)
    }

    /// Queries the lane's timeline semaphore non-blockingly, drains any finished unpinned
    /// device-to-host staging copies into their destination buffers, advances visible completion,
    /// delivers any newly retired slots or notifications, and returns the visible completed
    /// sequence value.
    ///
    /// Lock-free, non-blocking, and safe inside a `HotScope`.
    pub fn poll_retirements(&self) -> u64 {
        if self.gpu.poison.get().is_some() {
            self.copy_backs.discard_all();
            self.retires.fail_all(POISONED_STATUS);
            return self.timeline.issued();
        }
        let issued = self.timeline.issued();
        match self.timeline.poll_nonblocking_raw(self.gpu.raw_device()) {
            Ok(hw_raw) => {
                let hw = hw_raw.min(issued);
                let visible = self.copy_backs.drain_through(hw);
                if self.gpu.poison.get().is_some() {
                    self.copy_backs.discard_all();
                    self.retires.fail_all(POISONED_STATUS);
                    return self.timeline.issued();
                }
                self.retires.drain_completed(visible);
                visible
            }
            Err(code) => {
                let _ = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                self.copy_backs.discard_all();
                self.retires.fail_all(POISONED_STATUS);
                self.timeline.issued()
            }
        }
    }

    pub(crate) fn fail_retirements(&self, status: i32) {
        self.copy_backs.discard_all();
        self.retires.fail_all(status);
    }

    pub(crate) fn gpu(&self) -> &Arc<VulkanGpu> {
        &self.gpu
    }

    pub(crate) fn timeline(&self) -> &Arc<TimelineState> {
        &self.timeline
    }

    pub(crate) fn copy_backs(&self) -> &Arc<CopyBackQueue<VulkanCopyBackSource>> {
        &self.copy_backs
    }

    pub(crate) fn vk_queue_gate(&self) -> &Arc<SubmitGate> {
        &self.vk_queue_gate
    }

    /// Validates that `marker` belongs to a lane opened in the same pool and has been issued.
    /// Returns `Ok(None)` only for value `0` or a marker of this same lane; never elides waits for
    /// non-zero peer markers so Vulkan device-to-device memory visibility always holds.
    pub(crate) fn validate_wait(&self, marker: Marker) -> Result<Option<ResolvedWait>, GpuError> {
        let target = self
            .lanes
            .get(usize::from(marker.lane.0))
            .and_then(Option::as_ref)
            .filter(|timeline| timeline.id == marker.queue)
            .ok_or_else(|| {
                GpuError::Invalid(format!(
                    "{} lane {} is not a lane of this stream's pool",
                    marker.queue, marker.lane.0
                ))
            })?;
        if marker.value > target.issued() {
            return Err(GpuError::Invalid("a marker that was never made".into()));
        }
        if marker.value == 0 || target.id == self.timeline.id {
            return Ok(None);
        }
        Ok(Some(ResolvedWait {
            timeline: target.clone(),
            value: marker.value,
        }))
    }

    /// Queues a device-side wait on `marker` ahead of subsequent work on this lane.
    pub(crate) fn await_marker_impl(&self, marker: Marker) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let Some(resolved) = self.validate_wait(marker)? else {
            return Ok(());
        };
        let _lane_guard = self.lane_gate.enter_exclusive();
        // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
        let state = unsafe { &mut *self.pool_state.get() };
        state.pending_waits.push(resolved);
        Ok(())
    }

    /// Flushes `state.pending_waits` with a zero-command-buffer `vkQueueSubmit2` so subsequent
    /// `mark()` or retirements cover those waits. Runs inside `lane_gate` without invoking
    /// callbacks; returns `(completed_watermark, reset_err)` to settle after releasing `lane_gate`.
    fn flush_pending_waits_locked(
        &self,
        state: &mut CommandPoolState,
    ) -> Result<(u64, Option<vk::Result>), LockedError> {
        let device = self.gpu.raw_device();
        let prev_seq = self.timeline.issued();
        let hw_raw = self
            .timeline
            .poll_nonblocking_raw(device)
            .map_err(|code| LockedError::VkFail("vkGetSemaphoreCounterValue", code))?;
        let completed = hw_raw.min(prev_seq);
        let _ = self.copy_backs.drain_through(completed);
        let reset_err = state.recycle(device, completed);

        if state.pending_waits.is_empty() {
            return Ok((completed, reset_err));
        }

        let mut wait_infos: Vec<vk::SemaphoreSubmitInfo<'static>> =
            Vec::with_capacity(state.pending_waits.len() + 1);
        let mut kept_waits: Vec<Arc<TimelineState>> = Vec::with_capacity(state.pending_waits.len());

        if prev_seq > 0 {
            wait_infos.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(self.timeline.raw())
                    .value(prev_seq)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
        for wait in &state.pending_waits {
            wait_infos.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(wait.timeline.raw())
                    .value(wait.value)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
            kept_waits.push(wait.timeline.clone());
        }

        let seq = prev_seq + 1;
        let signal_infos = [vk::SemaphoreSubmitInfo::default()
            .semaphore(self.timeline.raw())
            .value(seq)
            .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
        let submit_info = vk::SubmitInfo2::default()
            .wait_semaphore_infos(&wait_infos)
            .signal_semaphore_infos(&signal_infos);

        let submit_res = {
            let _qguard = self.vk_queue_gate.enter_exclusive();
            // SAFETY: `vk_queue_gate` provides external synchronization on `self.raw_queue`;
            // all waited semaphores are kept alive by `kept_waits`, and `self.timeline` is live.
            unsafe {
                self.gpu
                    .queue_submit2_raw(self.raw_queue, &[submit_info], vk::Fence::null())
            }
        };
        submit_res.map_err(|code| LockedError::VkCall("vkQueueSubmit2", code))?;

        state.pending_waits.clear();
        self.timeline.set_issued(seq);
        let _ = state.in_flight.offer(InFlightCmd {
            seq,
            cmd: None,
            waits: kept_waits,
            pipelines: Vec::new(),
        });
        Ok((completed, reset_err))
    }

    /// Validates `waits`, records a primary command buffer via `record`, submits it via
    /// `vkQueueSubmit2` signaling the next timeline sequence, and returns `(result, Marker)`.
    /// All retirement callbacks and device-fault sweeps run strictly after releasing both
    /// `vk_queue_gate` and `lane_gate`.
    fn submit_recorded<R>(
        &self,
        waits: &[Marker],
        record: impl FnOnce(
            vk::CommandBuffer,
            &mut CommandPoolState,
            &mut TransferScratch,
            u64,
        ) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.gpu.poison.check()?;
        let mut explicit_waits: Vec<ResolvedWait> = Vec::with_capacity(waits.len());
        for &marker in waits {
            if let Some(resolved) = self.validate_wait(marker)? {
                explicit_waits.push(resolved);
            }
        }

        let outcome: Result<(R, Marker, u64, Option<vk::Result>), LockedError> = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            let device = self.gpu.raw_device();
            let prev_seq = self.timeline.issued();

            let completed = self
                .timeline
                .poll_nonblocking_raw(device)
                .map(|raw| raw.min(prev_seq))
                .map_err(|code| LockedError::VkFail("vkGetSemaphoreCounterValue", code));
            match completed {
                Err(err) => Err(err),
                Ok(completed) => {
                    if let Err(err) = self.gpu.poison.check() {
                        Err(LockedError::Gpu(err))
                    } else {
                        let _ = self.copy_backs.drain_through(completed);
                        let reset_err = state.recycle(device, completed);
                        match state.acquire_cmd(device, &self.allocated_cmds) {
                            Err(code) => Err(LockedError::VkCall("vkAllocateCommandBuffers", code)),
                            Ok(cmd) => {
                                let mut active = ActiveCmd::new(state, device, cmd);
                                let begin_info = vk::CommandBufferBeginInfo::default()
                                    .flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT);
                                // SAFETY: `cmd` is in the initial state and exclusively owned under `lane_gate`.
                                let began = unsafe {
                                    device.begin_command_buffer(active.cmd(), &begin_info)
                                };
                                match began {
                                    Err(code) => {
                                        Err(LockedError::VkCall("vkBeginCommandBuffer", code))
                                    }
                                    Ok(()) => {
                                        let recorded = {
                                            let (cmd, pool, scratch) = active.parts_mut();
                                            record(cmd, pool, scratch, prev_seq)
                                        };
                                        match recorded {
                                            Err(err) => {
                                                if let Some((call, code)) =
                                                    active.scratch.vk_fail.take()
                                                {
                                                    Err(LockedError::VkFail(call, code))
                                                } else {
                                                    Err(LockedError::Gpu(err))
                                                }
                                            }
                                            Ok(result) => {
                                                if let Some((call, code)) =
                                                    active.scratch.vk_fail.take()
                                                {
                                                    Err(LockedError::VkFail(call, code))
                                                } else {
                                                    // SAFETY: `cmd` is recording; `record` returned `Ok`.
                                                    match unsafe {
                                                        device.end_command_buffer(active.cmd())
                                                    } {
                                                        Err(code) => Err(LockedError::VkCall(
                                                            "vkEndCommandBuffer",
                                                            code,
                                                        )),
                                                        Ok(()) => {
                                                            let seq = prev_seq + 1;
                                                            let pending =
                                                                &active.state().pending_waits;
                                                            let mut wait_infos: Vec<
                                                                vk::SemaphoreSubmitInfo<'static>,
                                                            > = Vec::with_capacity(
                                                                1 + pending.len()
                                                                    + explicit_waits.len(),
                                                            );
                                                            let mut kept_waits: Vec<
                                                                Arc<TimelineState>,
                                                            > = Vec::with_capacity(
                                                                pending.len()
                                                                    + explicit_waits.len(),
                                                            );

                                                            if prev_seq > 0 {
                                                                wait_infos.push(
                                                                    vk::SemaphoreSubmitInfo::default()
                                                                        .semaphore(
                                                                            self.timeline.raw(),
                                                                        )
                                                                        .value(prev_seq)
                                                                        .stage_mask(
                                                                            vk::PipelineStageFlags2::ALL_COMMANDS,
                                                                        ),
                                                                );
                                                            }
                                                            for wait in pending
                                                                .iter()
                                                                .chain(explicit_waits.iter())
                                                            {
                                                                wait_infos.push(
                                                                    vk::SemaphoreSubmitInfo::default()
                                                                        .semaphore(
                                                                            wait.timeline.raw(),
                                                                        )
                                                                        .value(wait.value)
                                                                        .stage_mask(
                                                                            vk::PipelineStageFlags2::ALL_COMMANDS,
                                                                        ),
                                                                );
                                                                kept_waits
                                                                    .push(wait.timeline.clone());
                                                            }

                                                            let cmd_infos =
                                                                [vk::CommandBufferSubmitInfo::default()
                                                                    .command_buffer(active.cmd())];
                                                            let signal_infos = [
                                                                vk::SemaphoreSubmitInfo::default()
                                                                    .semaphore(self.timeline.raw())
                                                                    .value(seq)
                                                                    .stage_mask(
                                                                        vk::PipelineStageFlags2::ALL_COMMANDS,
                                                                    ),
                                                            ];
                                                            let submit_info =
                                                                vk::SubmitInfo2::default()
                                                                    .wait_semaphore_infos(
                                                                        &wait_infos,
                                                                    )
                                                                    .command_buffer_infos(
                                                                        &cmd_infos,
                                                                    )
                                                                    .signal_semaphore_infos(
                                                                        &signal_infos,
                                                                    );

                                                            let submit_res = {
                                                                let _qguard = self
                                                                    .vk_queue_gate
                                                                    .enter_exclusive();
                                                                // SAFETY: `vk_queue_gate` provides external
                                                                // synchronization on `self.raw_queue`; `cmd`
                                                                // is executable, all wait semaphores are
                                                                // retained in `kept_waits`, and
                                                                // `self.timeline` is live.
                                                                unsafe {
                                                                    self.gpu.queue_submit2_raw(
                                                                        self.raw_queue,
                                                                        &[submit_info],
                                                                        vk::Fence::null(),
                                                                    )
                                                                }
                                                            };
                                                            match submit_res {
                                                                Err(code) => {
                                                                    Err(LockedError::VkCall(
                                                                        "vkQueueSubmit2",
                                                                        code,
                                                                    ))
                                                                }
                                                                Ok(()) => {
                                                                    // Commit copy-backs BEFORE publishing
                                                                    // `issued(seq)` so concurrent pollers
                                                                    // clamping `hw` to `issued` always see
                                                                    // pending copy-backs for `seq`.
                                                                    active.commit(seq, kept_waits);
                                                                    self.timeline.set_issued(seq);
                                                                    Ok((
                                                                        result,
                                                                        Marker::new(
                                                                            self.timeline.id,
                                                                            self.lane,
                                                                            seq,
                                                                        ),
                                                                        completed,
                                                                        reset_err,
                                                                    ))
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        };

        // All gates are now released: settle retirement callbacks and any deferred Vulkan errors.
        match outcome {
            Ok((result, marker, completed, reset_err)) => {
                if let Some(code) = reset_err {
                    let _ = self.gpu.check("vkResetCommandBuffer", code);
                }
                let visible = self.copy_backs.drain_through(completed);
                if self.gpu.poison.get().is_some() {
                    self.copy_backs.discard_all();
                    self.retires.fail_all(POISONED_STATUS);
                } else {
                    self.retires.drain_completed(visible);
                }
                Ok((result, marker))
            }
            Err(locked_err) => Err(locked_err.resolve(&self.gpu)),
        }
    }

    pub(crate) fn flush_pending_waits_and_seq(&self) -> Result<u64, GpuError> {
        let locked: Result<(u64, u64, Option<vk::Result>), LockedError> = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            self.flush_pending_waits_locked(state)
                .map(|(completed, reset_err)| (self.timeline.issued(), completed, reset_err))
        };
        match locked {
            Ok((seq, completed, reset_err)) => {
                if let Some(code) = reset_err {
                    let _ = self.gpu.check("vkResetCommandBuffer", code);
                }
                let visible = self.copy_backs.drain_through(completed);
                if self.gpu.poison.get().is_some() {
                    self.copy_backs.discard_all();
                    self.retires.fail_all(POISONED_STATUS);
                } else {
                    self.retires.drain_completed(visible);
                }
                Ok(seq)
            }
            Err(locked_err) => Err(locked_err.resolve(&self.gpu)),
        }
    }

    /// Orders subsequent work on this lane behind `timeline >= value` and advances this lane's
    /// timeline sequence so `mark()` / retirements cover it.
    pub(crate) fn await_timeline_and_advance(
        &self,
        timeline: Arc<TimelineState>,
        value: u64,
    ) -> Result<u64, GpuError> {
        if value == 0 {
            return self.flush_pending_waits_and_seq();
        }
        let locked: Result<(u64, u64, Option<vk::Result>), LockedError> = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            state.pending_waits.push(ResolvedWait { timeline, value });
            self.flush_pending_waits_locked(state)
                .map(|(completed, reset_err)| (self.timeline.issued(), completed, reset_err))
        };
        match locked {
            Ok((seq, completed, reset_err)) => {
                if let Some(code) = reset_err {
                    let _ = self.gpu.check("vkResetCommandBuffer", code);
                }
                let visible = self.copy_backs.drain_through(completed);
                if self.gpu.poison.get().is_some() {
                    self.copy_backs.discard_all();
                    self.retires.fail_all(POISONED_STATUS);
                } else {
                    self.retires.drain_completed(visible);
                }
                Ok(seq)
            }
            Err(locked_err) => Err(locked_err.resolve(&self.gpu)),
        }
    }

    /// Executes a pre-recorded graph replay under this lane's exclusive `lane_gate`, advancing
    /// this lane's timeline and queuing any unpinned host copy-backs strictly before publishing
    /// `issued`. Releases all gates before settling Vulkan errors or retirement callbacks.
    pub(crate) fn submit_graph_replay(
        &self,
        explicit_waits: Vec<ResolvedWait>,
        extra_waits: Vec<ResolvedWait>,
        dtoh_chunks: Vec<CopyBackChunk<VulkanCopyBackSource>>,
        submit_fn: impl FnOnce(
            vk::Queue,
            &SubmitGate,
            &[vk::SemaphoreSubmitInfo<'_>],
            vk::Semaphore,
            u64,
        ) -> GraphSubmitOutcome,
    ) -> Result<u64, (GpuError, GraphSubmitFailure)> {
        let locked: Result<(u64, u64, Option<vk::Result>), (LockedError, GraphSubmitFailure)> = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            let device = self.gpu.raw_device();
            let prev_seq = self.timeline.issued();

            match self
                .timeline
                .poll_nonblocking_raw(device)
                .map(|raw| raw.min(prev_seq))
                .map_err(|code| LockedError::VkFail("vkGetSemaphoreCounterValue", code))
            {
                Err(err) => Err((err, GraphSubmitFailure::BeforeSubmit)),
                Ok(completed) => {
                    if let Err(err) = self.gpu.poison.check() {
                        Err((LockedError::Gpu(err), GraphSubmitFailure::BeforeSubmit))
                    } else {
                        let _ = self.copy_backs.drain_through(completed);
                        let reset_err = state.recycle(device, completed);
                        let seq = prev_seq + 1;
                        let pending = &state.pending_waits;
                        let mut wait_infos: Vec<vk::SemaphoreSubmitInfo<'static>> =
                            Vec::with_capacity(
                                1 + pending.len() + explicit_waits.len() + extra_waits.len(),
                            );
                        let mut kept_waits: Vec<Arc<TimelineState>> = Vec::with_capacity(
                            pending.len() + explicit_waits.len() + extra_waits.len(),
                        );

                        if prev_seq > 0 {
                            wait_infos.push(
                                vk::SemaphoreSubmitInfo::default()
                                    .semaphore(self.timeline.raw())
                                    .value(prev_seq)
                                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
                            );
                        }
                        for wait in pending
                            .iter()
                            .chain(explicit_waits.iter())
                            .chain(extra_waits.iter())
                        {
                            wait_infos.push(
                                vk::SemaphoreSubmitInfo::default()
                                    .semaphore(wait.timeline.raw())
                                    .value(wait.value)
                                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
                            );
                            kept_waits.push(wait.timeline.clone());
                        }

                        match submit_fn(
                            self.raw_queue,
                            &self.vk_queue_gate,
                            &wait_infos,
                            self.timeline.raw(),
                            seq,
                        ) {
                            GraphSubmitOutcome::Submitted => {
                                state.pending_waits.clear();
                                if !dtoh_chunks.is_empty() {
                                    // SAFETY: callers of `LaneEnqueue::copy_to_host` guarantee
                                    // destination ranges remain live until retirement; `push`
                                    // runs strictly before `timeline.set_issued(seq)`.
                                    unsafe {
                                        state.copy_back_tx.push(PendingCopyBack {
                                            seq,
                                            chunks: dtoh_chunks,
                                        });
                                    }
                                }
                                if !kept_waits.is_empty() {
                                    let _ = state.in_flight.offer(InFlightCmd {
                                        seq,
                                        cmd: None,
                                        waits: kept_waits,
                                        pipelines: Vec::new(),
                                    });
                                }
                                self.timeline.set_issued(seq);
                                Ok((seq, completed, reset_err))
                            }
                            GraphSubmitOutcome::FailedBeforeSubmit(call, code) => Err((
                                LockedError::VkCall(call, code),
                                GraphSubmitFailure::BeforeSubmit,
                            )),
                            GraphSubmitOutcome::FailedPartial {
                                call,
                                code,
                                signaled_seq,
                            } => {
                                if signaled_seq {
                                    state.pending_waits.clear();
                                    if !kept_waits.is_empty() {
                                        let _ = state.in_flight.offer(InFlightCmd {
                                            seq,
                                            cmd: None,
                                            waits: kept_waits,
                                            pipelines: Vec::new(),
                                        });
                                    }
                                    self.timeline.set_issued(seq);
                                    Err((
                                        LockedError::VkCall(call, code),
                                        GraphSubmitFailure::PartialSignaled(seq),
                                    ))
                                } else {
                                    Err((
                                        LockedError::VkFail(call, code),
                                        GraphSubmitFailure::PartialUnsignaled { kept_waits },
                                    ))
                                }
                            }
                        }
                    }
                }
            }
        };

        match locked {
            Ok((seq, completed, reset_err)) => {
                if let Some(code) = reset_err {
                    let _ = self.gpu.check("vkResetCommandBuffer", code);
                }
                let visible = self.copy_backs.drain_through(completed);
                if self.gpu.poison.get().is_some() {
                    self.copy_backs.discard_all();
                    self.retires.fail_all(POISONED_STATUS);
                } else {
                    self.retires.drain_completed(visible);
                }
                Ok(seq)
            }
            Err((locked_err, failure)) => Err((locked_err.resolve(&self.gpu), failure)),
        }
    }

    /// Arms `slot` against work submitted so far on this lane.
    pub(crate) fn arm_slot(&self, slot: &Arc<RetireSlot>) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let seq = self.flush_pending_waits_and_seq()?;
        let _ = self.poll_retirements();
        self.gpu.poison.check()?;
        self.retires.arm_slot(seq, slot.clone());
        Ok(())
    }

    /// Arms `notify` against work submitted so far on this lane.
    pub(crate) fn arm_notify(&self, notify: Arc<dyn RetireNotify>) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let seq = self.flush_pending_waits_and_seq()?;
        let _ = self.poll_retirements();
        self.gpu.poison.check()?;
        self.retires.arm_notify(seq, notify);
        Ok(())
    }
}

impl Drop for VulkanQueue {
    /// Non-blocking teardown: destroys the command pool immediately when all submitted work has
    /// retired (or `VK_ERROR_DEVICE_LOST` was observed), or defers destruction (including any
    /// in-flight staging ring and pending host copy-backs) onto [`VulkanGpu`] to be reclaimed by
    /// [`VulkanGpu::poll_retirements`] without ever blocking on the device.
    fn drop(&mut self) {
        let target_seq = self.timeline.issued();
        let hw_raw = if self.gpu.is_device_lost() {
            target_seq
        } else {
            match self.timeline.poll_nonblocking_raw(self.gpu.raw_device()) {
                Ok(value) => value,
                Err(code) => {
                    let _ = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                    if self.gpu.is_device_lost() {
                        target_seq
                    } else {
                        0
                    }
                }
            }
        };
        let completed = hw_raw.min(target_seq);
        let lost = self.gpu.is_device_lost() || self.gpu.poison.get().is_some();

        let state = self.pool_state.get_mut();
        let visible = if lost {
            self.copy_backs.discard_all();
            0
        } else {
            self.copy_backs.drain_through(completed)
        };
        let _ = state.recycle(self.gpu.raw_device(), completed);
        state.free_cmds.clear();
        state.pending_waits.clear();

        if completed >= target_seq || self.gpu.is_device_lost() {
            state.in_flight.clear();
            // SAFETY: all submitted work on this lane has completed (or the device is lost) and no
            // other handle to `VulkanQueue` exists.
            unsafe {
                self.gpu
                    .raw_device()
                    .destroy_command_pool(state.cmd_pool, None);
            }
            if lost {
                self.retires.fail_all(POISONED_STATUS);
            } else {
                self.retires.drain_completed(visible);
            }
        } else {
            let mut waits: Vec<Arc<TimelineState>> = Vec::new();
            let mut pipelines: Vec<Arc<PipelineHandle>> = Vec::new();
            while let Some(entry) = state.in_flight.poll() {
                waits.extend(entry.waits);
                pipelines.extend(entry.pipelines);
            }
            let copy_backs = if self.copy_backs.has_pending() {
                Some(self.copy_backs.clone())
            } else {
                None
            };
            self.gpu.defer_destroy(DeferredDestroy {
                timeline: self.timeline.clone(),
                target_seq,
                cmd_pool: Some(state.cmd_pool),
                extra_cmd_pools: Vec::new(),
                semaphores: Vec::new(),
                query_pool: None,
                waits,
                pipelines,
                staging: state.staging.take(),
                graph_staging: None,
                kept: None,
                copy_backs,
                returned_rx: state.returned_rx.take(),
                retires: Some(self.retires.clone()),
            });
            if lost {
                self.retires.fail_all(POISONED_STATUS);
            } else {
                self.retires.drain_completed(visible);
            }
        }
    }
}

impl Timeline for VulkanQueue {
    fn id(&self) -> QueueId {
        self.timeline.id
    }

    fn completed(&self) -> u64 {
        self.poll_retirements()
    }

    fn issued(&self) -> u64 {
        self.timeline.issued()
    }

    fn name(&self) -> &str {
        &self.name
    }

    fn control(&self) -> Option<&dyn LaneControl> {
        Some(self)
    }

    fn failure_domain(&self) -> Option<Arc<FailureDomain>> {
        Some(self.gpu.failure_domain().clone())
    }
}

impl LaneControl for VulkanQueue {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        self.await_marker_impl(marker).map_err(control_error)
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.arm_slot(slot).map_err(control_error)
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
        let poisoned = || {
            self.gpu
                .poison
                .get()
                .map(|cause| ControlError::Failed(GpuError::Poisoned(Box::new(cause)).to_string()))
        };
        if status == POISONED_STATUS {
            return poisoned()
                .or_else(|| Some(ControlError::Failed(GpuError::DeclaredDead.to_string())));
        }
        if status == 0 {
            return poisoned();
        }
        let err = classify("device work", vk::Result::from_raw(status));
        if matches!(err, GpuError::Fault { .. }) {
            let _ = self.gpu.check("device work", vk::Result::from_raw(status));
            poisoned()
        } else {
            Some(control_error(err))
        }
    }
}

impl Lane for VulkanQueue {
    type Gpu = VulkanGpu;
    type Enqueue<'a> = VulkanLaneEnqueue<'a>;
    type Held<'a> = VulkanEnqueue<'a>;

    fn lane(&self) -> LaneId {
        self.lane
    }

    fn submit<R>(
        &self,
        f: impl FnOnce(&mut VulkanLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        let (result, _) = self.submit_marked_after(&[], f)?;
        Ok(result)
    }

    fn submit_marked_after<R>(
        &self,
        waits: &[Marker],
        f: impl FnOnce(&mut VulkanLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.submit_recorded(waits, |cmd, pool, scratch, prev_seq| {
            let mut enqueue = VulkanLaneEnqueue {
                inner: VulkanEnqueue {
                    gpu: &self.gpu,
                    timeline: &self.timeline,
                    copy_backs: &self.copy_backs,
                    prev_seq,
                    cmd,
                    pool,
                    scratch,
                    bound_pipeline: Cell::new(None),
                    keep: KeepDest::Discard,
                },
            };
            f(&mut enqueue)
        })
    }

    fn submit_held<R>(
        &self,
        hold: &mut GraphHold,
        f: impl FnOnce(&mut VulkanEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        let (result, _) = self.submit_recorded(&[], |cmd, pool, scratch, prev_seq| {
            let mut enqueue = VulkanEnqueue {
                gpu: &self.gpu,
                timeline: &self.timeline,
                copy_backs: &self.copy_backs,
                prev_seq,
                cmd,
                pool,
                scratch,
                bound_pipeline: Cell::new(None),
                keep: KeepDest::Hold(hold),
            };
            f(&mut enqueue)
        })?;
        Ok(result)
    }

    fn mark(&self) -> Result<Marker, GpuError> {
        self.gpu.poison.check()?;
        let seq = self.flush_pending_waits_and_seq()?;
        Ok(Marker::new(self.timeline.id, self.lane, seq))
    }
}

enum KeepDest<'a> {
    Stream { seq: u64, kept: &'a mut Kept },
    Hold(&'a mut GraphHold),
    Discard,
}

impl fmt::Debug for KeepDest<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stream { seq, .. } => f.debug_struct("Stream").field("seq", seq).finish(),
            Self::Hold(_) => f.write_str("Hold"),
            Self::Discard => f.write_str("Discard"),
        }
    }
}

/// Submission handle for an owned [`VulkanStream`] or [`Lane::submit_held`] on a [`VulkanQueue`].
///
/// Records non-serializing compute launches, device/host transfers, and `memset`, lends the
/// recording `vk::CommandBuffer` through [`LaneStream::raw_stream`], and records explicit
/// synchronization2 memory barriers via [`LaneEnqueue::barrier`] or
/// [`VulkanEnqueue::memory_barrier`].
pub struct VulkanEnqueue<'a> {
    gpu: &'a VulkanGpu,
    timeline: &'a TimelineState,
    copy_backs: &'a CopyBackQueue<VulkanCopyBackSource>,
    prev_seq: u64,
    cmd: vk::CommandBuffer,
    pool: &'a mut CommandPoolState,
    scratch: &'a mut TransferScratch,
    bound_pipeline: Cell<Option<vk::Pipeline>>,
    keep: KeepDest<'a>,
}

impl fmt::Debug for VulkanEnqueue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanEnqueue")
            .field("cmd", &self.cmd)
            .field("prev_seq", &self.prev_seq)
            .field("keep", &self.keep)
            .finish()
    }
}

impl VulkanEnqueue<'_> {
    /// Emits a synchronization2 memory barrier onto the recording command buffer.
    pub fn memory_barrier(&mut self, barrier: MemoryBarrier) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        // SAFETY: `self.cmd` is an active recording command buffer belonging to `self.gpu`.
        unsafe { record_barrier(self.gpu, self.cmd, barrier) };
        Ok(())
    }
}

fn poll_and_reclaim_staging(
    gpu: &VulkanGpu,
    timeline: &TimelineState,
    copy_backs: &CopyBackQueue<VulkanCopyBackSource>,
    prev_seq: u64,
    returned_rx: &mut Option<Consumer<VulkanCopyBackSource, Single>>,
    ring: &mut StagingRing,
) -> Result<(), (&'static str, vk::Result)> {
    let hw_raw = timeline
        .poll_nonblocking_raw(gpu.raw_device())
        .map_err(|code| ("vkGetSemaphoreCounterValue", code))?;
    let hw = hw_raw.min(prev_seq);
    let _ = copy_backs.drain_through(hw);
    if let Some(rx) = returned_rx {
        rx.drain(
            |source| {
                if let VulkanCopyBackSource::Lane(chunk) = source {
                    let _ = ring.release_now(chunk);
                }
            },
            u64::MAX,
        );
    }
    ring.reclaim(hw);
    Ok(())
}

impl LaneEnqueue for VulkanEnqueue<'_> {
    type Kernel = VulkanKernel;

    unsafe fn launch(
        &mut self,
        kernel: &VulkanKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        self.gpu.validate_launch(kernel, launch, args)?;

        let raw = args.bytes();
        let mut stack_buf = [0u8; 256];
        let mut heap_buf: Vec<u8> = Vec::new();

        let push_bytes: &[u8] = match kernel.args_mode() {
            VulkanArgsMode::PushConstants => {
                let padded_len = raw.len().next_multiple_of(4);
                if padded_len == 0 {
                    &[]
                } else if (raw.len() & 3) == 0 {
                    raw
                } else if padded_len <= stack_buf.len() {
                    stack_buf[..raw.len()].copy_from_slice(raw);
                    &stack_buf[..padded_len]
                } else {
                    heap_buf.resize(padded_len, 0);
                    heap_buf[..raw.len()].copy_from_slice(raw);
                    &heap_buf
                }
            }
            VulkanArgsMode::IndirectBuffer => {
                if raw.is_empty() {
                    stack_buf[..8].copy_from_slice(&0u64.to_ne_bytes());
                    &stack_buf[..8]
                } else {
                    let staging_options = self.gpu.options().default_staging_options;
                    let gpu = self.gpu;
                    let timeline = self.timeline;
                    let copy_backs = self.copy_backs;
                    let prev_seq = self.prev_seq;
                    let returned_rx = &mut self.pool.returned_rx;
                    let ring = ensure_staging(
                        &mut self.pool.staging,
                        gpu.device(),
                        staging_options,
                        &mut self.scratch.vk_fail,
                    )?;
                    debug_assert!((raw.len() as u64) <= ring.chunk_bytes());
                    let mut chunks = acquire_staging_chunks(
                        ring,
                        1,
                        |ring| {
                            poll_and_reclaim_staging(
                                gpu,
                                timeline,
                                copy_backs,
                                prev_seq,
                                returned_rx,
                                ring,
                            )
                        },
                        &mut self.scratch.vk_fail,
                    )?;
                    let mut chunk = chunks.pop().expect("acquired one staging chunk");
                    let Some(addr) = chunk.device_addr() else {
                        let _ = ring.release_now(chunk);
                        return Err(GpuError::Invalid(format!(
                            "{}: StagingRing chunk has no GPU device address for IndirectBuffer arguments",
                            kernel.name()
                        )));
                    };
                    if (addr & 7) != 0 {
                        let _ = ring.release_now(chunk);
                        return Err(GpuError::Invalid(format!(
                            "{}: StagingRing chunk device address {addr:#x} is not 8-byte aligned",
                            kernel.name()
                        )));
                    }
                    chunk.as_mut_slice()[..raw.len()].copy_from_slice(raw);
                    self.scratch.htod_chunks.push(chunk);
                    stack_buf[..8].copy_from_slice(&addr.to_ne_bytes());
                    &stack_buf[..8]
                }
            }
        };

        let raw_dev = self.gpu.raw_device();
        let pipeline = kernel.raw_pipeline();
        if self.bound_pipeline.get() != Some(pipeline) {
            // SAFETY: `self.cmd` is recording on `self.gpu`; `pipeline` belongs to `self.gpu` and
            // is retained in `self.scratch.used_pipelines` until the submission retires.
            unsafe {
                raw_dev.cmd_bind_pipeline(self.cmd, vk::PipelineBindPoint::COMPUTE, pipeline);
            }
            self.bound_pipeline.set(Some(pipeline));
            let handle = kernel.pipeline_handle();
            if !self
                .scratch
                .used_pipelines
                .iter()
                .any(|existing| Arc::ptr_eq(existing, handle))
            {
                self.scratch.used_pipelines.push(Arc::clone(handle));
            }
        }

        if !push_bytes.is_empty() {
            // SAFETY: `self.cmd` is recording on `self.gpu`; `raw_pipeline_layout()` covers
            // `0..max_push_constants_size` for `COMPUTE`, and `push_bytes.len()` is a non-zero
            // multiple of 4 within `max_push_constants_size`.
            unsafe {
                raw_dev.cmd_push_constants(
                    self.cmd,
                    kernel.raw_pipeline_layout(),
                    vk::ShaderStageFlags::COMPUTE,
                    0,
                    push_bytes,
                );
            }
        }

        // SAFETY: `self.cmd` is recording on `self.gpu`; the compute pipeline is bound, push
        // constants are populated, and `launch.grid` was validated positive and within device limits.
        unsafe {
            raw_dev.cmd_dispatch(self.cmd, launch.grid.x, launch.grid.y, launch.grid.z);
        }
        Ok(())
    }

    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let gpu = self.gpu;
        let timeline = self.timeline;
        let copy_backs = self.copy_backs;
        let prev_seq = self.prev_seq;
        let returned_rx = &mut self.pool.returned_rx;
        // SAFETY: caller upholds `LaneEnqueue::copy_to_device`; `self.cmd` is recording on `gpu`.
        unsafe {
            record_copy_to_device(
                gpu.device(),
                gpu.options().default_staging_options,
                self.cmd,
                dst,
                src,
                bytes,
                &mut self.pool.staging,
                self.scratch,
                |ring| {
                    poll_and_reclaim_staging(gpu, timeline, copy_backs, prev_seq, returned_rx, ring)
                },
            )
        }
    }

    unsafe fn copy_to_host(
        &mut self,
        dst: *mut u8,
        src: u64,
        bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let gpu = self.gpu;
        let timeline = self.timeline;
        let copy_backs = self.copy_backs;
        let prev_seq = self.prev_seq;
        let returned_rx = &mut self.pool.returned_rx;
        // SAFETY: caller upholds `LaneEnqueue::copy_to_host`; `self.cmd` is recording on `gpu`.
        unsafe {
            record_copy_to_host(
                gpu.device(),
                gpu.options().default_staging_options,
                self.cmd,
                dst,
                src,
                bytes,
                &mut self.pool.staging,
                self.scratch,
                |ring| {
                    poll_and_reclaim_staging(gpu, timeline, copy_backs, prev_seq, returned_rx, ring)
                },
            )
        }
    }

    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        // SAFETY: caller upholds `LaneEnqueue::copy_on_device`; `self.cmd` is recording on `gpu`.
        unsafe { record_copy_on_device(self.gpu.device(), self.cmd, dst, src, bytes) }
    }

    unsafe fn copy_pitched_on_device(
        &mut self,
        dst: u64,
        dst_pitch: usize,
        src: u64,
        src_pitch: usize,
        row_bytes: usize,
        rows: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        // SAFETY: caller upholds `LaneEnqueue::copy_pitched_on_device`; `self.cmd` is recording.
        unsafe {
            record_copy_pitched_on_device(
                self.gpu.device(),
                self.cmd,
                dst,
                dst_pitch,
                src,
                src_pitch,
                row_bytes,
                rows,
            )
        }
    }

    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        // SAFETY: caller upholds `LaneEnqueue::memset`; `self.cmd` is recording and `fill_lut` is live.
        unsafe {
            record_memset(
                self.gpu.device(),
                self.gpu.fill_lut_buffer(),
                self.cmd,
                dst,
                value,
                bytes,
            )
        }
    }

    fn barrier(&mut self) -> Result<(), GpuError> {
        self.memory_barrier(MemoryBarrier::full())
    }
}

impl LaneStream for VulkanEnqueue<'_> {
    type Raw = vk::CommandBuffer;

    fn raw_stream(&self) -> Option<RawStream<'_, vk::CommandBuffer>> {
        // External callers using the lent command buffer may bind another pipeline.
        self.bound_pipeline.set(None);
        Some(RawStream::new(self.cmd))
    }
}

impl Enqueue for VulkanEnqueue<'_> {
    fn keep(&mut self, value: Box<dyn Any + Send>) {
        match &mut self.keep {
            KeepDest::Stream { seq, kept } => kept.push(*seq, value),
            KeepDest::Hold(hold) => hold.add_value(value),
            KeepDest::Discard => drop(value),
        }
    }
}

/// Submission handle for a shared [`VulkanQueue`] (`Lane::submit` / `Lane::submit_marked_after`).
#[derive(Debug)]
pub struct VulkanLaneEnqueue<'a> {
    inner: VulkanEnqueue<'a>,
}

impl VulkanLaneEnqueue<'_> {
    /// Emits a synchronization2 memory barrier onto the recording command buffer.
    pub fn memory_barrier(&mut self, barrier: MemoryBarrier) -> Result<(), GpuError> {
        self.inner.memory_barrier(barrier)
    }
}

impl LaneEnqueue for VulkanLaneEnqueue<'_> {
    type Kernel = VulkanKernel;

    unsafe fn launch(
        &mut self,
        kernel: &VulkanKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::launch` contract.
        unsafe { self.inner.launch(kernel, launch, args) }
    }

    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_to_device` contract.
        unsafe { self.inner.copy_to_device(dst, src, bytes) }
    }

    unsafe fn copy_to_host(
        &mut self,
        dst: *mut u8,
        src: u64,
        bytes: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_to_host` contract.
        unsafe { self.inner.copy_to_host(dst, src, bytes) }
    }

    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_on_device` contract.
        unsafe { self.inner.copy_on_device(dst, src, bytes) }
    }

    unsafe fn copy_pitched_on_device(
        &mut self,
        dst: u64,
        dst_pitch: usize,
        src: u64,
        src_pitch: usize,
        row_bytes: usize,
        rows: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_pitched_on_device` contract.
        unsafe {
            self.inner
                .copy_pitched_on_device(dst, dst_pitch, src, src_pitch, row_bytes, rows)
        }
    }

    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::memset` contract.
        unsafe { self.inner.memset(dst, value, bytes) }
    }

    fn barrier(&mut self) -> Result<(), GpuError> {
        self.inner.barrier()
    }
}

impl LaneStream for VulkanLaneEnqueue<'_> {
    type Raw = vk::CommandBuffer;

    fn raw_stream(&self) -> Option<RawStream<'_, vk::CommandBuffer>> {
        self.inner.raw_stream()
    }
}

/// Single-owner Vulkan stream submitter (`Send`, `!Sync`).
///
/// Wraps a [`VulkanQueue`], adds single-owner value retention ([`Kept`]), and owns an optional
/// timestamp `VkQueryPool` for timed spans when `StreamOptions::spans > 0`. Dropping a stream never
/// blocks on the device; any in-flight timestamp query pool is deferred for non-blocking cleanup on
/// [`VulkanGpu::poll_retirements`].
#[derive(Debug)]
pub struct VulkanStream {
    gpu: Arc<VulkanGpu>,
    id: QueueId,
    lane: LaneId,
    queue: Arc<VulkanQueue>,
    retire: Retirements,
    kept: Kept,
    spans: SpanBook,
    span_end_seqs: Vec<u64>,
    last_span_seq: u64,
    query_pool: Option<vk::QueryPool>,
    timestamp_valid_bits: u32,
    timestamp_period: f32,
}

impl VulkanStream {
    pub(crate) fn open(
        gpu: &Arc<VulkanGpu>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
    ) -> Result<Vec<VulkanStream>, GpuError> {
        let first_idx = usize::from(first.0);
        if names.is_empty() || first_idx + names.len() > 64 {
            return Err(GpuError::Invalid(
                "a pool has 1 to 64 lanes, and the streams of a call fit in it".into(),
            ));
        }
        if options.len() != names.len() {
            return Err(GpuError::Invalid("one options entry per lane name".into()));
        }
        for opt in options {
            if opt.markers == 0 {
                return Err(GpuError::Invalid("a lane needs at least one marker".into()));
            }
            if opt.spans.checked_mul(2).is_none() {
                return Err(GpuError::Invalid(format!(
                    "StreamOptions::spans {} overflows Vulkan timestamp query count",
                    opt.spans
                )));
            }
        }
        gpu.poison.check()?;

        let device = gpu.device();
        let compute_family = device.compute_queue_family();
        let compute_count = device.compute_queue_count();
        let timestamp_valid_bits = device
            .queue_families()
            .iter()
            .find(|f| f.family_index == compute_family)
            .map_or(0, |f| f.timestamp_valid_bits);
        let timestamp_period = device.properties().timestamp_period;
        let initial_cmds = gpu.options().initial_command_buffers_per_lane;

        // Pre-create all timeline semaphores so every lane in this pool shares the exact same
        // pool-scoped `lanes` directory for O(1) cross-lane marker validation.
        let mut timelines: Vec<Arc<TimelineState>> = Vec::with_capacity(names.len());
        for i in 0..names.len() {
            let id = QueueId::next();
            let lane = LaneId(u16::try_from(first_idx + i).expect("at most 64 lanes"));
            timelines.push(TimelineState::new(gpu, id, lane)?);
        }
        let mut lane_slots: Vec<Option<Arc<TimelineState>>> = vec![None; first_idx];
        lane_slots.extend(timelines.iter().cloned().map(Some));
        let lanes: Arc<[Option<Arc<TimelineState>>]> = lane_slots.into();

        let mut streams = Vec::with_capacity(names.len());
        let mut registrations = Vec::with_capacity(names.len());

        for (i, name) in names.iter().enumerate() {
            let queue_index = (i as u32) % compute_count;
            let raw_queue = device
                .compute_queue(queue_index)
                .expect("compute_queue_count >= 1");
            let vk_queue_gate = gpu.queue_gate(raw_queue);
            let timeline = timelines[i].clone();
            let id = timeline.id;
            let lane = timeline.lane;

            // Create the optional query pool behind a drop guard before creating the command pool
            // so a failure in either allocation never leaks a Vulkan handle.
            let query_pool_guard = if options[i].spans > 0 && timestamp_valid_bits > 0 {
                let query_count = options[i].spans.checked_mul(2).expect("validated above");
                let qp_info = vk::QueryPoolCreateInfo::default()
                    .query_type(vk::QueryType::TIMESTAMP)
                    .query_count(query_count);
                // SAFETY: `gpu.raw_device()` is live and `query_count > 0`.
                let pool = unsafe { gpu.raw_device().create_query_pool(&qp_info, None) }
                    .map_err(|code| gpu.check("vkCreateQueryPool", code).unwrap_err())?;
                QueryPoolGuard {
                    device: device.clone(),
                    pool: Some(pool),
                }
            } else {
                QueryPoolGuard {
                    device: device.clone(),
                    pool: None,
                }
            };

            let (copy_back_tx, copy_backs, returned_rx) = CopyBackQueue::new();
            let pool_state = CommandPoolState::new(
                gpu,
                compute_family,
                initial_cmds,
                copy_back_tx,
                returned_rx,
            )?;
            let query_pool = query_pool_guard.take();

            let queue = Arc::new(VulkanQueue {
                gpu: gpu.clone(),
                timeline,
                lanes: lanes.clone(),
                name: (*name).to_owned(),
                lane,
                queue_family: compute_family,
                queue_index,
                raw_queue,
                vk_queue_gate,
                lane_gate: SubmitGate::new(),
                pool_state: UnsafeCell::new(pool_state),
                allocated_cmds: AtomicUsize::new(initial_cmds),
                copy_backs,
                retires: Arc::new(RetireQueue::new()),
            });

            registrations.push(Arc::downgrade(&queue));

            streams.push(VulkanStream {
                gpu: gpu.clone(),
                id,
                lane,
                queue,
                retire: Retirements::default(),
                kept: Kept::default(),
                spans: SpanBook::new(id, options[i].spans),
                span_end_seqs: vec![0; options[i].spans as usize],
                last_span_seq: 0,
                query_pool,
                timestamp_valid_bits,
                timestamp_period,
            });
        }

        gpu.register_lanes(registrations);
        Ok(streams)
    }

    /// Returns the underlying physical `vk::Queue` handle.
    pub fn raw_queue(&self) -> vk::Queue {
        self.queue.raw_queue()
    }

    /// Returns the compute queue family index this stream submits to.
    pub fn queue_family_index(&self) -> u32 {
        self.queue.queue_family_index()
    }

    /// Returns the queue index within [`queue_family_index`](Self::queue_family_index).
    pub fn queue_index(&self) -> u32 {
        self.queue.queue_index()
    }

    /// Returns the `vk::Semaphore` timeline handle tracking this stream's completions.
    pub fn raw_timeline_semaphore(&self) -> vk::Semaphore {
        self.queue.raw_timeline_semaphore()
    }

    /// Polls this stream's timeline semaphore non-blockingly and fires any retired completions.
    pub fn poll_retirements(&self) -> u64 {
        self.queue.poll_retirements()
    }

    pub(crate) fn queue_ref(&self) -> &Arc<VulkanQueue> {
        &self.queue
    }

    pub(crate) fn push_kept_frozen(&mut self, frozen: &Frozen) {
        if let Some(kept) = frozen {
            let seq = self.retire.next_seq();
            self.kept.push(seq, Box::new(kept.clone()));
        }
    }
}

impl Drop for VulkanStream {
    /// Non-blocking teardown: clears retained values and destroys the timestamp query pool
    /// immediately if unused or retired (or on `VK_ERROR_DEVICE_LOST`), otherwise defers cleanup
    /// onto [`VulkanGpu::poll_retirements`].
    fn drop(&mut self) {
        self.kept.clear();
        let Some(pool) = self.query_pool.take() else {
            return;
        };
        let target_seq = self.last_span_seq;
        let ready = if target_seq == 0 || self.gpu.is_device_lost() {
            true
        } else {
            match self
                .queue
                .timeline
                .poll_nonblocking_raw(self.gpu.raw_device())
            {
                Ok(completed) => completed >= target_seq,
                Err(code) => {
                    let _ = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                    self.gpu.is_device_lost()
                }
            }
        };
        if ready {
            // SAFETY: no timestamp query in `pool` is still in flight (or the device is lost).
            unsafe { self.gpu.raw_device().destroy_query_pool(pool, None) };
        } else {
            self.gpu.defer_destroy(DeferredDestroy {
                timeline: self.queue.timeline.clone(),
                target_seq,
                cmd_pool: None,
                extra_cmd_pools: Vec::new(),
                semaphores: Vec::new(),
                query_pool: Some(pool),
                waits: Vec::new(),
                pipelines: Vec::new(),
                staging: None,
                graph_staging: None,
                kept: None,
                copy_backs: None,
                returned_rx: None,
                retires: None,
            });
        }
    }
}

impl Stream for VulkanStream {
    type Gpu = VulkanGpu;
    type Enqueue<'a> = VulkanEnqueue<'a>;
    type Lane = VulkanQueue;

    fn gpu(&self) -> &Arc<VulkanGpu> {
        &self.gpu
    }

    fn lane(&self) -> LaneId {
        self.lane
    }

    fn id(&self) -> QueueId {
        self.id
    }

    fn queue(&self) -> Arc<dyn Timeline> {
        self.queue.clone()
    }

    fn shared(&self) -> Arc<VulkanQueue> {
        self.queue.clone()
    }

    fn submit<R>(
        &mut self,
        f: impl FnOnce(&mut VulkanEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        let retire_seq = self.retire.next_seq();
        let kept = &mut self.kept;
        let gpu = &self.gpu;
        let timeline = &self.queue.timeline;
        let copy_backs = &self.queue.copy_backs;
        let (result, _) = self
            .queue
            .submit_recorded(&[], |cmd, pool, scratch, prev_seq| {
                let mut enqueue = VulkanEnqueue {
                    gpu,
                    timeline,
                    copy_backs,
                    prev_seq,
                    cmd,
                    pool,
                    scratch,
                    bound_pipeline: Cell::new(None),
                    keep: KeepDest::Stream {
                        seq: retire_seq,
                        kept,
                    },
                };
                f(&mut enqueue)
            })?;
        Ok(result)
    }

    /// Performs a non-blocking retirement poll on this stream without waiting on the device.
    fn quiesce(&mut self) {
        let _ = self.queue.poll_retirements();
    }

    fn mark(&mut self) -> Result<Marker, GpuError> {
        self.queue.mark()
    }

    fn await_marker(&mut self, marker: Marker) -> Result<(), GpuError> {
        self.queue.await_marker_impl(marker)
    }

    fn arm_retirement_into(&mut self, slot: &Arc<RetireSlot>) -> Result<u64, GpuError> {
        if self.gpu.poison.get().is_some() {
            slot.arrive(POISONED_STATUS);
        } else {
            self.queue.arm_slot(slot)?;
        }
        Ok(self.retire.handoff())
    }

    fn arm_retirement_notify(&mut self, notify: Arc<dyn RetireNotify>) -> Result<u64, GpuError> {
        if self.gpu.poison.get().is_some() {
            notify.notify(POISONED_STATUS);
        } else {
            self.queue.arm_notify(notify)?;
        }
        Ok(self.retire.handoff())
    }

    fn span_begin(&mut self) -> Result<Span, GpuError> {
        self.gpu.poison.check()?;
        let span = self.spans.begin()?;
        let Some(pool) = self.query_pool else {
            let _ = self.spans.release(span);
            return Err(GpuError::Invalid(
                "compute queue family does not support GPU timestamps".into(),
            ));
        };
        let first_query = (span.slot() as u32) * 2;
        let recorded = self.queue.submit_recorded(&[], |cmd, _, _, _| {
            // SAFETY: `cmd` is recording on `self.gpu`; `pool` has `2 * spans` slots and
            // `first_query..first_query + 2` is exclusively owned by `span`.
            unsafe {
                self.gpu
                    .raw_device()
                    .cmd_reset_query_pool(cmd, pool, first_query, 2);
                self.gpu.cmd_write_timestamp2(
                    cmd,
                    vk::PipelineStageFlags2::TOP_OF_PIPE,
                    pool,
                    first_query,
                );
            }
            Ok(())
        });
        match recorded {
            Ok(((), marker)) => {
                self.last_span_seq = self.last_span_seq.max(marker.value);
                Ok(span)
            }
            Err(err) => {
                let _ = self.spans.release(span);
                Err(err)
            }
        }
    }

    fn span_end(&mut self, span: Span) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        // Validate open span and query pool before submitting; only transition to Closed after
        // submission succeeds (refusal contract).
        let slot = self.spans.open(span)?;
        let Some(pool) = self.query_pool else {
            return Err(GpuError::Invalid(
                "compute queue family does not support GPU timestamps".into(),
            ));
        };
        let end_query = (slot as u32) * 2 + 1;
        let ((), marker) = self.queue.submit_recorded(&[], |cmd, _, _, _| {
            // SAFETY: `cmd` is recording on `self.gpu`; `end_query` was reset by `span_begin`.
            unsafe {
                self.gpu.cmd_write_timestamp2(
                    cmd,
                    vk::PipelineStageFlags2::BOTTOM_OF_PIPE,
                    pool,
                    end_query,
                );
            }
            Ok(())
        })?;
        let closed_slot = self.spans.end(span)?;
        debug_assert_eq!(closed_slot, slot);
        self.span_end_seqs[slot] = marker.value;
        self.last_span_seq = self.last_span_seq.max(marker.value);
        Ok(())
    }

    fn span_poll(&mut self, span: Span) -> Result<Option<Duration>, GpuError> {
        let slot = self.spans.closed(span)?;
        if let Some(cause) = self.gpu.poison.get() {
            self.spans.release(span)?;
            return Err(GpuError::Poisoned(Box::new(cause)));
        }
        let Some(pool) = self.query_pool else {
            return Err(GpuError::Invalid(
                "compute queue family does not support GPU timestamps".into(),
            ));
        };
        // Gate `vkGetQueryPoolResults` behind the end-timestamp submission's timeline sequence so
        // an unreset first-use slot or reused slot from an earlier span is never read prematurely.
        let completed = self.queue.poll_retirements();
        if let Some(cause) = self.gpu.poison.get() {
            self.spans.release(span)?;
            return Err(GpuError::Poisoned(Box::new(cause)));
        }
        if completed < self.span_end_seqs[slot] {
            return Ok(None);
        }
        let first_query = (slot as u32) * 2;
        let mut data = [[0u64; 2]; 2];
        let flags = vk::QueryResultFlags::TYPE_64 | vk::QueryResultFlags::WITH_AVAILABILITY;
        // SAFETY: `pool` is valid on `self.gpu.raw_device()`; `data` has 2 elements of `[u64; 2]`
        // (16-byte stride: `[timestamp, availability]`), matching `query_count = 2`.
        let result = unsafe {
            self.gpu
                .raw_device()
                .get_query_pool_results(pool, first_query, &mut data, flags)
        };
        match result {
            Ok(()) => {
                if data[0][1] == 0 || data[1][1] == 0 {
                    return Ok(None);
                }
                let duration = ticks_to_duration(
                    data[0][0],
                    data[1][0],
                    self.timestamp_valid_bits,
                    self.timestamp_period,
                );
                self.spans.release(span)?;
                Ok(Some(duration))
            }
            Err(vk::Result::NOT_READY) => Ok(None),
            Err(code) => Err(self.gpu.fail("vkGetQueryPoolResults", code)),
        }
    }

    fn span_cancel(&mut self, span: Span) -> Result<(), GpuError> {
        self.spans.release(span)
    }

    fn confirm_retired(&mut self, ticket: RetireTicket) -> Option<GpuError> {
        if ticket.stream() != self.id {
            return Some(GpuError::Invalid(
                "a retirement ticket of another stream".into(),
            ));
        }
        let poisoned = || {
            self.gpu
                .poison
                .get()
                .map(|cause| GpuError::Poisoned(Box::new(cause)))
        };
        if ticket.status() == POISONED_STATUS {
            return Some(poisoned().unwrap_or(GpuError::DeclaredDead));
        }
        self.kept.release_through(ticket.seq());
        if ticket.status() == 0 {
            return poisoned();
        }
        let err = classify("device work", vk::Result::from_raw(ticket.status()));
        if matches!(err, GpuError::Fault { .. }) {
            let _ = self
                .gpu
                .check("device work", vk::Result::from_raw(ticket.status()));
            poisoned()
        } else {
            Some(err)
        }
    }
}

/// Converts a pair of Vulkan timestamp counter readings into a [`Duration`].
pub(crate) fn ticks_to_duration(
    start: u64,
    end: u64,
    valid_bits: u32,
    timestamp_period: f32,
) -> Duration {
    if valid_bits == 0 {
        return Duration::ZERO;
    }
    let raw_delta = end.wrapping_sub(start);
    let ticks = if valid_bits >= 64 {
        raw_delta
    } else {
        raw_delta & ((1u64 << valid_bits) - 1)
    };
    let ns = (ticks as f64) * f64::from(timestamp_period);
    if ns.is_finite() && ns >= 0.0 {
        Duration::try_from_secs_f64(ns / 1_000_000_000.0).unwrap_or(Duration::MAX)
    } else {
        Duration::ZERO
    }
}
