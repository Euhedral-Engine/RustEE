//! Vulkan command queues, streams, timeline-semaphore markers, spans, and submission handles.

use std::any::Any;
use std::cell::UnsafeCell;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_data_structures::queues::PlainQueue;
use euhedral_graph::{
    ControlError, FailureDomain, LaneControl, LaneId, Marker, QueueId, RetireSlot, Timeline,
};
use euhedral_memory::vulkan::{VulkanDevice, vk};

use crate::lanes::Kept;
use crate::lanes::spans::{Span, SpanBook};
use crate::retire::Retirements;
use crate::{
    Args, Enqueue, GpuError, GraphHold, Lane, LaneEnqueue, LaneStream, Launch, POISONED_STATUS,
    RawStream, RetireNotify, RetireTicket, Stream, StreamOptions, SubmitGate,
};

use super::barrier::{MemoryBarrier, record_barrier};
use super::device::{RegisteredLane, VulkanGpu};
use super::error::{classify, control_error};
use super::module::VulkanKernel;
use super::retire::RetireQueue;

/// Reference-counted Vulkan timeline semaphore and atomic sequence counters for one lane.
///
/// Kept alive by its owning [`VulkanQueue`] and by any peer lane with an in-flight cross-lane
/// submission waiting on this semaphore.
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

    pub(crate) fn completed_cached(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    pub(crate) fn advance_completed(&self, value: u64) -> u64 {
        self.completed.fetch_max(value, Ordering::AcqRel).max(value)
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

struct ResolvedWait {
    timeline: Arc<TimelineState>,
    value: u64,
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
    #[allow(
        dead_code,
        reason = "held to drop per-submission resources on retirement"
    )]
    kept: Kept,
}

/// Command pool, free command buffer ring, in-flight tracker, and pending waits for one lane.
///
/// Accessed exclusively while holding [`VulkanQueue::lane_gate`] (or `&mut self` in `Drop`).
struct CommandPoolState {
    cmd_pool: vk::CommandPool,
    free_cmds: PlainQueue<vk::CommandBuffer>,
    in_flight: PlainQueue<InFlightCmd>,
    pending_waits: Vec<ResolvedWait>,
}

// SAFETY: `CommandPoolState` is only accessed under `VulkanQueue::lane_gate.enter_exclusive()` or
// during `&mut self` drop, satisfying Vulkan's host synchronization rules for `VkCommandPool` and
// its `VkCommandBuffer`s.
unsafe impl Send for CommandPoolState {}

impl CommandPoolState {
    fn new(gpu: &VulkanGpu, queue_family: u32, initial_cmds: usize) -> Result<Self, GpuError> {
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

    fn recycle(&mut self, gpu: &VulkanGpu, completed: u64) {
        while self
            .in_flight
            .peek()
            .is_some_and(|entry| entry.seq <= completed)
        {
            let Some(entry) = self.in_flight.poll() else {
                break;
            };
            drop(entry.waits);
            drop(entry.kept);
            if let Some(cmd) = entry.cmd {
                // SAFETY: `entry.seq <= completed` guarantees the GPU has finished executing `cmd`,
                // and `lane_gate` guarantees exclusive host access to `cmd_pool`.
                let reset = unsafe {
                    gpu.raw_device()
                        .reset_command_buffer(cmd, vk::CommandBufferResetFlags::empty())
                };
                match reset {
                    Ok(()) => {
                        let _ = self.free_cmds.offer(cmd);
                    }
                    Err(code) => {
                        let _ = gpu.check("vkResetCommandBuffer", code);
                    }
                }
            }
        }
    }

    fn acquire_cmd(
        &mut self,
        gpu: &VulkanGpu,
        allocated_counter: &AtomicUsize,
    ) -> Result<vk::CommandBuffer, GpuError> {
        if let Some(cmd) = self.free_cmds.poll() {
            return Ok(cmd);
        }
        let alloc_info = vk::CommandBufferAllocateInfo::default()
            .command_pool(self.cmd_pool)
            .level(vk::CommandBufferLevel::PRIMARY)
            .command_buffer_count(1);
        // SAFETY: `self.cmd_pool` belongs to `gpu.raw_device()` and `lane_gate` is held.
        let cmds = unsafe { gpu.raw_device().allocate_command_buffers(&alloc_info) }
            .map_err(|code| gpu.check("vkAllocateCommandBuffers", code).unwrap_err())?;
        allocated_counter.fetch_add(cmds.len(), Ordering::Relaxed);
        Ok(cmds[0])
    }
}

/// Drop guard that resets and returns an unsubmitted command buffer to `free_cmds` on early error
/// or unwind.
struct ActiveCmd<'a> {
    state: &'a mut CommandPoolState,
    gpu: &'a VulkanGpu,
    cmd: Option<vk::CommandBuffer>,
}

impl<'a> ActiveCmd<'a> {
    fn new(state: &'a mut CommandPoolState, gpu: &'a VulkanGpu, cmd: vk::CommandBuffer) -> Self {
        Self {
            state,
            gpu,
            cmd: Some(cmd),
        }
    }

    fn cmd(&self) -> vk::CommandBuffer {
        self.cmd.expect("ActiveCmd accessed after take")
    }

    fn state(&self) -> &CommandPoolState {
        self.state
    }

    fn commit(mut self, seq: u64, waits: Vec<Arc<TimelineState>>) {
        let cmd = self.cmd.take().expect("ActiveCmd committed twice");
        self.state.pending_waits.clear();
        let _ = self.state.in_flight.offer(InFlightCmd {
            seq,
            cmd: Some(cmd),
            waits,
            kept: Kept::new(),
        });
    }
}

impl Drop for ActiveCmd<'_> {
    fn drop(&mut self) {
        if let Some(cmd) = self.cmd.take() {
            // SAFETY: `cmd` was never submitted to a queue, `cmd_pool` has `RESET_COMMAND_BUFFER`,
            // and `lane_gate` is exclusively held.
            let reset = unsafe {
                self.gpu
                    .raw_device()
                    .reset_command_buffer(cmd, vk::CommandBufferResetFlags::empty())
            };
            match reset {
                Ok(()) => {
                    let _ = self.state.free_cmds.offer(cmd);
                }
                Err(code) => {
                    let _ = self.gpu.check("vkResetCommandBuffer", code);
                }
            }
        }
    }
}

/// Shared submit and query handle for one Vulkan lane (`Send + Sync`).
///
/// Implements [`Timeline`], [`LaneControl`], and [`Lane`]. Multiple lanes may share one physical
/// `vk::Queue`; each submission acquires the physical queue's [`SubmitGate`] only across
/// `vkQueueSubmit2`.
pub struct VulkanQueue {
    gpu: Arc<VulkanGpu>,
    timeline: Arc<TimelineState>,
    name: String,
    lane: LaneId,
    queue_family: u32,
    queue_index: u32,
    raw_queue: vk::Queue,
    vk_queue_gate: Arc<SubmitGate>,
    lane_gate: SubmitGate,
    pool_state: UnsafeCell<CommandPoolState>,
    allocated_cmds: AtomicUsize,
    retires: RetireQueue,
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

    /// Queries the lane's timeline semaphore non-blockingly, advances cached completion, delivers
    /// any newly retired slots or notifications, and returns the completed sequence value.
    ///
    /// Lock-free and safe inside a `HotScope`.
    pub fn poll_retirements(&self) -> u64 {
        if self.gpu.poison.get().is_some() {
            self.retires.fail_all(POISONED_STATUS);
            return self.timeline.issued();
        }
        // SAFETY: `self.timeline` owns a live timeline `VkSemaphore` on `self.gpu.raw_device()`.
        match unsafe {
            self.gpu
                .raw_device()
                .get_semaphore_counter_value(self.timeline.raw())
        } {
            Ok(value) => {
                let completed = self.timeline.advance_completed(value);
                self.retires.drain_completed(completed);
                completed
            }
            Err(code) => {
                let _ = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                self.retires.fail_all(POISONED_STATUS);
                self.timeline.issued()
            }
        }
    }

    pub(crate) fn fail_retirements(&self, status: i32) {
        self.retires.fail_all(status);
    }

    /// Validates that `marker` belongs to a live lane of the same [`VulkanGpu`] and has been
    /// issued. Returns `Ok(None)` when no GPU wait is required (value 0, self-lane, or already
    /// completed).
    fn validate_wait(&self, marker: Marker) -> Result<Option<ResolvedWait>, GpuError> {
        let Some(target) = self.gpu.lookup_timeline(marker) else {
            return Err(GpuError::Invalid(format!(
                "{} lane {} is not a live lane of this VulkanGpu",
                marker.queue, marker.lane.0
            )));
        };
        if marker.value > target.issued() {
            return Err(GpuError::Invalid("a marker that was never made".into()));
        }
        if marker.value == 0 || target.id == self.timeline.id {
            return Ok(None);
        }
        if marker.value <= target.completed_cached() {
            return Ok(None);
        }
        Ok(Some(ResolvedWait {
            timeline: target,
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

    /// Flushes `state.pending_waits` with a zero-command-buffer `vkQueueSubmit2` if any wait is
    /// still uncompleted, advancing the timeline sequence so subsequent `mark()` or retirements
    /// cover those waits.
    fn flush_pending_waits_locked(&self, state: &mut CommandPoolState) -> Result<(), GpuError> {
        if state.pending_waits.is_empty() {
            return Ok(());
        }
        let completed = self.poll_retirements();
        state.recycle(&self.gpu, completed);

        let mut wait_infos: Vec<vk::SemaphoreSubmitInfo<'static>> =
            Vec::with_capacity(state.pending_waits.len() + 1);
        let mut kept_waits: Vec<Arc<TimelineState>> = Vec::with_capacity(state.pending_waits.len());

        let prev_seq = self.timeline.issued();
        if prev_seq > completed {
            wait_infos.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(self.timeline.raw())
                    .value(prev_seq)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
        for wait in &state.pending_waits {
            if wait.value > wait.timeline.completed_cached() {
                wait_infos.push(
                    vk::SemaphoreSubmitInfo::default()
                        .semaphore(wait.timeline.raw())
                        .value(wait.value)
                        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
                );
                kept_waits.push(wait.timeline.clone());
            }
        }
        if kept_waits.is_empty() {
            state.pending_waits.clear();
            return Ok(());
        }

        let seq = prev_seq + 1;
        let signal_infos = [vk::SemaphoreSubmitInfo::default()
            .semaphore(self.timeline.raw())
            .value(seq)
            .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
        let submit_info = vk::SubmitInfo2::default()
            .wait_semaphore_infos(&wait_infos)
            .signal_semaphore_infos(&signal_infos);

        {
            let _qguard = self.vk_queue_gate.enter_exclusive();
            // SAFETY: `vk_queue_gate` provides external synchronization on `self.raw_queue`;
            // all waited semaphores are kept alive by `kept_waits`, and `self.timeline` is live.
            unsafe {
                self.gpu
                    .queue_submit2(self.raw_queue, &[submit_info], vk::Fence::null())
            }?;
        }

        state.pending_waits.clear();
        self.timeline.set_issued(seq);
        let _ = state.in_flight.offer(InFlightCmd {
            seq,
            cmd: None,
            waits: kept_waits,
            kept: Kept::new(),
        });
        Ok(())
    }

    /// Validates `waits`, records a primary command buffer via `record`, submits it via
    /// `vkQueueSubmit2` signaling the next timeline sequence, and returns `(result, Marker)`.
    fn submit_recorded<R>(
        &self,
        waits: &[Marker],
        record: impl FnOnce(vk::CommandBuffer) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.gpu.poison.check()?;
        let mut explicit_waits: Vec<ResolvedWait> = Vec::with_capacity(waits.len());
        for &marker in waits {
            if let Some(resolved) = self.validate_wait(marker)? {
                explicit_waits.push(resolved);
            }
        }

        let _lane_guard = self.lane_gate.enter_exclusive();
        // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
        let state = unsafe { &mut *self.pool_state.get() };

        let completed = self.poll_retirements();
        self.gpu.poison.check()?;
        state.recycle(&self.gpu, completed);

        let cmd = state.acquire_cmd(&self.gpu, &self.allocated_cmds)?;
        let active = ActiveCmd::new(state, &self.gpu, cmd);

        let begin_info = vk::CommandBufferBeginInfo::default()
            .flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT);
        // SAFETY: `cmd` is in the initial state and exclusively owned under `lane_gate`.
        unsafe {
            self.gpu
                .raw_device()
                .begin_command_buffer(active.cmd(), &begin_info)
        }
        .map_err(|code| self.gpu.check("vkBeginCommandBuffer", code).unwrap_err())?;

        let result = record(active.cmd())?;

        // SAFETY: `cmd` is in the recording state; `record` returned `Ok`.
        unsafe { self.gpu.raw_device().end_command_buffer(active.cmd()) }
            .map_err(|code| self.gpu.check("vkEndCommandBuffer", code).unwrap_err())?;

        let prev_seq = self.timeline.issued();
        let seq = prev_seq + 1;

        let pending = &active.state().pending_waits;
        let mut wait_infos: Vec<vk::SemaphoreSubmitInfo<'static>> =
            Vec::with_capacity(1 + pending.len() + explicit_waits.len());
        let mut kept_waits: Vec<Arc<TimelineState>> =
            Vec::with_capacity(pending.len() + explicit_waits.len());

        if prev_seq > completed {
            wait_infos.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(self.timeline.raw())
                    .value(prev_seq)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
        for wait in pending.iter().chain(explicit_waits.iter()) {
            if wait.value > wait.timeline.completed_cached() {
                wait_infos.push(
                    vk::SemaphoreSubmitInfo::default()
                        .semaphore(wait.timeline.raw())
                        .value(wait.value)
                        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
                );
                kept_waits.push(wait.timeline.clone());
            }
        }

        let cmd_infos = [vk::CommandBufferSubmitInfo::default().command_buffer(active.cmd())];
        let signal_infos = [vk::SemaphoreSubmitInfo::default()
            .semaphore(self.timeline.raw())
            .value(seq)
            .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
        let submit_info = vk::SubmitInfo2::default()
            .wait_semaphore_infos(&wait_infos)
            .command_buffer_infos(&cmd_infos)
            .signal_semaphore_infos(&signal_infos);

        {
            let _qguard = self.vk_queue_gate.enter_exclusive();
            // SAFETY: `vk_queue_gate` provides external synchronization on `self.raw_queue`;
            // `cmd` is executable, all wait semaphores are retained in `kept_waits`, and
            // `self.timeline` is live.
            unsafe {
                self.gpu
                    .queue_submit2(self.raw_queue, &[submit_info], vk::Fence::null())
            }?;
        }

        self.timeline.set_issued(seq);
        active.commit(seq, kept_waits);

        Ok((result, Marker::new(self.timeline.id, self.lane, seq)))
    }

    /// Arms `slot` against work submitted so far on this lane.
    pub(crate) fn arm_slot(&self, slot: &Arc<RetireSlot>) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let seq = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            self.flush_pending_waits_locked(state)?;
            self.timeline.issued()
        };
        let completed = self.poll_retirements();
        self.gpu.poison.check()?;
        if completed >= seq {
            slot.arrive(0);
            return Ok(());
        }
        self.retires.arm_slot(seq, slot.clone());
        Ok(())
    }

    /// Arms `notify` against work submitted so far on this lane.
    pub(crate) fn arm_notify(&self, notify: Arc<dyn RetireNotify>) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let seq = {
            let _lane_guard = self.lane_gate.enter_exclusive();
            // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
            let state = unsafe { &mut *self.pool_state.get() };
            self.flush_pending_waits_locked(state)?;
            self.timeline.issued()
        };
        let completed = self.poll_retirements();
        self.gpu.poison.check()?;
        if completed >= seq {
            notify.notify(0);
            return Ok(());
        }
        self.retires.arm_notify(seq, notify);
        Ok(())
    }

    /// Waits on the lane's timeline semaphore for submitted work to finish, drains retirements,
    /// and recycles in-flight command buffers. Shutdown / drop path only.
    pub(crate) fn quiesce_queue(&self) {
        let completed = self.poll_retirements();
        let target = self.timeline.issued();
        if target > completed && self.gpu.poison.get().is_none() {
            let semaphores = [self.timeline.raw()];
            let values = [target];
            let wait_info = vk::SemaphoreWaitInfo::default()
                .semaphores(&semaphores)
                .values(&values);
            // SAFETY: `self.timeline` is a live timeline semaphore on `self.gpu.raw_device()`.
            let wait_res = unsafe { self.gpu.raw_device().wait_semaphores(&wait_info, u64::MAX) };
            match wait_res {
                Ok(()) => {
                    let _ = self.poll_retirements();
                }
                Err(code) => {
                    let _ = self.gpu.check("vkWaitSemaphores", code);
                    self.retires.fail_all(POISONED_STATUS);
                }
            }
        }
        let completed = self.timeline.completed_cached();
        let _lane_guard = self.lane_gate.enter_exclusive();
        // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
        let state = unsafe { &mut *self.pool_state.get() };
        state.recycle(&self.gpu, completed);
    }
}

impl Drop for VulkanQueue {
    fn drop(&mut self) {
        self.quiesce_queue();
        let state = self.pool_state.get_mut();
        state.in_flight.clear();
        state.free_cmds.clear();
        state.pending_waits.clear();
        // SAFETY: all submitted work on this lane has completed (or the device is lost) and no
        // other handle to `VulkanQueue` exists.
        unsafe {
            self.gpu
                .raw_device()
                .destroy_command_pool(state.cmd_pool, None);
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
        self.submit_recorded(waits, |cmd| {
            let mut enqueue = VulkanLaneEnqueue {
                inner: VulkanEnqueue {
                    gpu: &self.gpu,
                    cmd,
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
        let (result, _) = self.submit_recorded(&[], |cmd| {
            let mut enqueue = VulkanEnqueue {
                gpu: &self.gpu,
                cmd,
                keep: KeepDest::Hold(hold),
            };
            f(&mut enqueue)
        })?;
        Ok(result)
    }

    fn mark(&self) -> Result<Marker, GpuError> {
        self.gpu.poison.check()?;
        let _lane_guard = self.lane_gate.enter_exclusive();
        // SAFETY: `lane_gate` grants exclusive access to `self.pool_state`.
        let state = unsafe { &mut *self.pool_state.get() };
        self.flush_pending_waits_locked(state)?;
        Ok(Marker::new(
            self.timeline.id,
            self.lane,
            self.timeline.issued(),
        ))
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
/// Lends the recording `vk::CommandBuffer` through [`LaneStream::raw_stream`] and records explicit
/// synchronization2 memory barriers via [`LaneEnqueue::barrier`] or
/// [`VulkanEnqueue::memory_barrier`].
#[derive(Debug)]
pub struct VulkanEnqueue<'a> {
    gpu: &'a VulkanGpu,
    cmd: vk::CommandBuffer,
    keep: KeepDest<'a>,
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

impl LaneEnqueue for VulkanEnqueue<'_> {
    type Kernel = VulkanKernel;

    unsafe fn launch(
        &mut self,
        _kernel: &VulkanKernel,
        _launch: Launch,
        _args: &Args,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan kernel launches are not implemented yet".into(),
        ))
    }

    unsafe fn copy_to_device(
        &mut self,
        _dst: u64,
        _src: *const u8,
        _bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan host-to-device copies are not implemented yet".into(),
        ))
    }

    unsafe fn copy_to_host(
        &mut self,
        _dst: *mut u8,
        _src: u64,
        _bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan device-to-host copies are not implemented yet".into(),
        ))
    }

    unsafe fn copy_on_device(
        &mut self,
        _dst: u64,
        _src: u64,
        _bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan device-to-device copies are not implemented yet".into(),
        ))
    }

    unsafe fn copy_pitched_on_device(
        &mut self,
        _dst: u64,
        _dst_pitch: usize,
        _src: u64,
        _src_pitch: usize,
        _row_bytes: usize,
        _rows: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan pitched copies are not implemented yet".into(),
        ))
    }

    unsafe fn memset(&mut self, _dst: u64, _value: u8, _bytes: usize) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        Err(GpuError::Invalid(
            "Vulkan memset is not implemented yet".into(),
        ))
    }

    fn barrier(&mut self) -> Result<(), GpuError> {
        self.memory_barrier(MemoryBarrier::full())
    }
}

impl LaneStream for VulkanEnqueue<'_> {
    type Raw = vk::CommandBuffer;

    fn raw_stream(&self) -> Option<RawStream<'_, vk::CommandBuffer>> {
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
/// timestamp `VkQueryPool` for timed spans when `StreamOptions::spans > 0`.
#[derive(Debug)]
pub struct VulkanStream {
    gpu: Arc<VulkanGpu>,
    id: QueueId,
    lane: LaneId,
    queue: Arc<VulkanQueue>,
    retire: Retirements,
    kept: Kept,
    spans: SpanBook,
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
        if options.iter().any(|o| o.markers == 0) {
            return Err(GpuError::Invalid("a lane needs at least one marker".into()));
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

        let mut streams = Vec::with_capacity(names.len());
        let mut registrations = Vec::with_capacity(names.len());

        for (i, name) in names.iter().enumerate() {
            let queue_index = (i as u32) % compute_count;
            let raw_queue = device
                .compute_queue(queue_index)
                .expect("compute_queue_count >= 1");
            let vk_queue_gate = gpu.queue_gate(raw_queue);
            let id = QueueId::next();
            let lane = LaneId(u16::try_from(first_idx + i).expect("at most 64 lanes"));

            let timeline = TimelineState::new(gpu, id, lane)?;
            let pool_state = CommandPoolState::new(gpu, compute_family, initial_cmds)?;

            let query_pool = if options[i].spans > 0 && timestamp_valid_bits > 0 {
                let query_count = options[i].spans.checked_mul(2).ok_or_else(|| {
                    GpuError::Invalid(format!(
                        "StreamOptions::spans {} overflows Vulkan timestamp query count",
                        options[i].spans
                    ))
                })?;
                let qp_info = vk::QueryPoolCreateInfo::default()
                    .query_type(vk::QueryType::TIMESTAMP)
                    .query_count(query_count);
                // SAFETY: `gpu.raw_device()` is live and `query_count > 0`.
                let pool = unsafe { gpu.raw_device().create_query_pool(&qp_info, None) }
                    .map_err(|code| gpu.check("vkCreateQueryPool", code).unwrap_err())?;
                Some(pool)
            } else {
                None
            };

            let queue = Arc::new(VulkanQueue {
                gpu: gpu.clone(),
                timeline: timeline.clone(),
                name: (*name).to_owned(),
                lane,
                queue_family: compute_family,
                queue_index,
                raw_queue,
                vk_queue_gate,
                lane_gate: SubmitGate::new(),
                pool_state: UnsafeCell::new(pool_state),
                allocated_cmds: AtomicUsize::new(initial_cmds),
                retires: RetireQueue::new(),
            });

            registrations.push(RegisteredLane {
                queue_id: id,
                lane,
                timeline: Arc::downgrade(&timeline),
                queue: Arc::downgrade(&queue),
            });

            streams.push(VulkanStream {
                gpu: gpu.clone(),
                id,
                lane,
                queue,
                retire: Retirements::default(),
                kept: Kept::default(),
                spans: SpanBook::new(id, options[i].spans),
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
}

impl Drop for VulkanStream {
    fn drop(&mut self) {
        self.quiesce();
        self.kept.clear();
        if let Some(pool) = self.query_pool.take() {
            // SAFETY: `self.quiesce()` waited for any submitted timestamp queries on this stream.
            unsafe { self.gpu.raw_device().destroy_query_pool(pool, None) };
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
        let (result, _) = self.queue.submit_recorded(&[], |cmd| {
            let mut enqueue = VulkanEnqueue {
                gpu,
                cmd,
                keep: KeepDest::Stream {
                    seq: retire_seq,
                    kept,
                },
            };
            f(&mut enqueue)
        })?;
        Ok(result)
    }

    fn quiesce(&mut self) {
        self.queue.quiesce_queue();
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
        let recorded = self.queue.submit_recorded(&[], |cmd| {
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
        if let Err(err) = recorded {
            let _ = self.spans.release(span);
            return Err(err);
        }
        Ok(span)
    }

    fn span_end(&mut self, span: Span) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let slot = self.spans.end(span)?;
        let Some(pool) = self.query_pool else {
            return Err(GpuError::Invalid(
                "compute queue family does not support GPU timestamps".into(),
            ));
        };
        let end_query = (slot as u32) * 2 + 1;
        let _ = self.queue.submit_recorded(&[], |cmd| {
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
    let raw_delta = end.wrapping_sub(start);
    let ticks = if valid_bits == 0 || valid_bits >= 64 {
        raw_delta
    } else {
        raw_delta & ((1u64 << valid_bits) - 1)
    };
    let ns = (ticks as f64) * f64::from(timestamp_period);
    if ns.is_finite() && ns >= 0.0 {
        Duration::from_secs_f64(ns / 1_000_000_000.0)
    } else {
        Duration::ZERO
    }
}
