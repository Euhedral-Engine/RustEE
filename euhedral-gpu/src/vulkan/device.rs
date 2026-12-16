//! Vulkan GPU device wrapper, options, sync2 dispatch, and live-lane registry.

use std::cell::UnsafeCell;
use std::fmt;
use std::sync::{Arc, Weak};

use euhedral_graph::{FailureDomain, LaneId, Marker, QueueId};
use euhedral_memory::vulkan::{StagingRingOptions, VulkanDevice, VulkanDeviceOptions, ash, vk};

use crate::{
    DeviceAttributes, Fingerprint, Gpu, GpuError, GraphHold, POISONED_STATUS, Poison, Rerecorded,
    StreamOptions, SubmitGate,
};

use super::error::{classify, from_vulkan, note_fault, note_unrecoverable};
use super::graph::{VulkanGraph, VulkanSequence};
use super::module::{VulkanKernel, VulkanModule};
use super::stream::{TimelineState, VulkanQueue, VulkanStream};

/// Default number of primary command buffers preallocated per opened lane.
pub const DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE: usize = 8;

/// Batch size for stack-buffered live-lane polling without heap allocation.
const POLL_BATCH: usize = 16;

/// Configuration for opening a [`VulkanGpu`].
///
/// All fields are configurable with documented defaults; invalid settings are refused at entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VulkanGpuOptions {
    /// Options forwarded to [`VulkanDevice::open`].
    pub device_options: VulkanDeviceOptions,
    /// Default host staging ring configuration used by stream transfers.
    pub default_staging_options: StagingRingOptions,
    /// Primary command buffers preallocated per opened lane (`>= 1`).
    pub initial_command_buffers_per_lane: usize,
}

impl Default for VulkanGpuOptions {
    fn default() -> Self {
        Self {
            device_options: VulkanDeviceOptions::default(),
            default_staging_options: StagingRingOptions::default(),
            initial_command_buffers_per_lane: DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE,
        }
    }
}

impl VulkanGpuOptions {
    /// Sets the [`VulkanDeviceOptions`] used when opening the underlying device.
    pub fn with_device_options(mut self, options: VulkanDeviceOptions) -> Self {
        self.device_options = options;
        self
    }

    /// Sets the default [`StagingRingOptions`] for stream transfers.
    pub fn with_default_staging_options(mut self, options: StagingRingOptions) -> Self {
        self.default_staging_options = options;
        self
    }

    /// Sets how many primary command buffers are preallocated per opened lane (`>= 1`).
    pub fn with_initial_command_buffers_per_lane(mut self, count: usize) -> Self {
        self.initial_command_buffers_per_lane = count;
        self
    }

    /// Validates options at entry, returning [`GpuError::Invalid`] on out-of-range settings.
    pub fn validate(&self) -> Result<(), GpuError> {
        self.device_options.validate().map_err(from_vulkan)?;
        self.default_staging_options
            .validate()
            .map_err(from_vulkan)?;
        if self.initial_command_buffers_per_lane == 0 {
            return Err(GpuError::Invalid(format!(
                "initial_command_buffers_per_lane must be >= 1, got {}",
                self.initial_command_buffers_per_lane
            )));
        }
        Ok(())
    }
}

pub(crate) struct RegisteredLane {
    pub(crate) queue_id: QueueId,
    pub(crate) lane: LaneId,
    pub(crate) timeline: Weak<TimelineState>,
    pub(crate) queue: Weak<VulkanQueue>,
}

/// Lock-free-read registry of live lanes opened on a [`VulkanGpu`].
///
/// Cold lane creation acquires exclusive access to prune dropped entries and append new lanes.
/// Hot cross-lane marker lookup and retirement polling acquire shared access with zero locks.
struct LaneRegistry {
    gate: SubmitGate,
    entries: UnsafeCell<Vec<RegisteredLane>>,
}

// SAFETY: `entries` is read only while holding `gate.enter_shared()` and mutated only while
// holding `gate.enter_exclusive()`; `RegisteredLane` contains only `Copy` IDs and `Send + Sync`
// `Weak` handles.
unsafe impl Send for LaneRegistry {}
// SAFETY: as above.
unsafe impl Sync for LaneRegistry {}

impl LaneRegistry {
    fn new() -> Self {
        Self {
            gate: SubmitGate::new(),
            entries: UnsafeCell::new(Vec::new()),
        }
    }

    fn register(&self, lanes: impl IntoIterator<Item = RegisteredLane>) {
        let _exclusive = self.gate.enter_exclusive();
        // SAFETY: exclusive gate guarantees unique mutable access to `self.entries`.
        let entries = unsafe { &mut *self.entries.get() };
        entries.retain(|entry| entry.queue.strong_count() > 0);
        entries.extend(lanes);
    }

    fn lookup_timeline(&self, marker: Marker) -> Option<Arc<TimelineState>> {
        let _shared = self.gate.enter_shared();
        // SAFETY: shared gate guarantees no concurrent writer exists.
        let entries = unsafe { &*self.entries.get() };
        entries
            .iter()
            .find(|entry| entry.queue_id == marker.queue && entry.lane == marker.lane)
            .and_then(|entry| entry.timeline.upgrade())
    }

    fn for_each_live(&self, mut visit: impl FnMut(&VulkanQueue)) {
        let mut offset = 0usize;
        loop {
            let mut batch: [Option<Arc<VulkanQueue>>; POLL_BATCH] = std::array::from_fn(|_| None);
            let (count, done) = {
                let _shared = self.gate.enter_shared();
                // SAFETY: shared gate guarantees no concurrent writer exists.
                let entries = unsafe { &*self.entries.get() };
                let total = entries.len();
                let mut n = 0usize;
                while offset < total && n < POLL_BATCH {
                    if let Some(queue) = entries[offset].queue.upgrade() {
                        batch[n] = Some(queue);
                        n += 1;
                    }
                    offset += 1;
                }
                (n, offset >= total)
            };
            for queue in batch.into_iter().take(count).flatten() {
                visit(&queue);
            }
            if done {
                break;
            }
        }
    }
}

/// Vulkan 1.2+ [`Gpu`] backend wrapping `euhedral-memory`'s [`VulkanDevice`].
///
/// Thread safety: `Send + Sync`. Multiple lanes may share the same underlying physical `vk::Queue`;
/// each physical queue is serialized by its own [`SubmitGate`] during `vkQueueSubmit2`.
pub struct VulkanGpu {
    device: Arc<VulkanDevice>,
    options: VulkanGpuOptions,
    /// Loaded only when the device uses `VK_KHR_synchronization2` (Vulkan 1.2) instead of core 1.3.
    sync2: Option<ash::khr::synchronization2::Device>,
    pub(crate) poison: Poison,
    failure_domain: Arc<FailureDomain>,
    attributes: DeviceAttributes,
    /// Per-physical-`vk::Queue` submission gate deduplicated by raw queue handle.
    queue_gates: Vec<(vk::Queue, Arc<SubmitGate>)>,
    registry: LaneRegistry,
}

// SAFETY: `VulkanDevice` is `Send + Sync`; `ash::khr::synchronization2::Device` holds only
// immutable function pointers and device handle; `vk::Queue` handles are synchronized by
// `queue_gates`; all other fields are `Send + Sync`.
unsafe impl Send for VulkanGpu {}
// SAFETY: as above.
unsafe impl Sync for VulkanGpu {}

impl fmt::Debug for VulkanGpu {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanGpu")
            .field("device", &self.device)
            .field("options", &self.options)
            .field("sync2_extension", &self.sync2.is_some())
            .field("poison", &self.poison)
            .field("attributes", &self.attributes)
            .field("physical_queues", &self.queue_gates.len())
            .finish()
    }
}

impl VulkanGpu {
    /// Opens Vulkan physical device `ordinal` with `options`.
    pub fn open(ordinal: usize, options: &VulkanGpuOptions) -> Result<Arc<Self>, GpuError> {
        options.validate()?;
        let device = VulkanDevice::open(ordinal, &options.device_options).map_err(from_vulkan)?;
        Self::from_device(device, options)
    }

    /// Wraps an already-opened [`VulkanDevice`] (sharing its logical device, queues, and buffer
    /// tables).
    pub fn from_device(
        device: Arc<VulkanDevice>,
        options: &VulkanGpuOptions,
    ) -> Result<Arc<Self>, GpuError> {
        options.validate()?;
        let props = device.properties();
        let sync2 = if props.features.synchronization2_core {
            None
        } else {
            Some(ash::khr::synchronization2::Device::new(
                device.raw_instance(),
                device.raw_device(),
            ))
        };

        let mut queue_gates: Vec<(vk::Queue, Arc<SubmitGate>)> = Vec::new();
        for idx in 0..device.compute_queue_count() {
            if let Some(q) = device.compute_queue(idx)
                && !queue_gates.iter().any(|(existing, _)| *existing == q)
            {
                queue_gates.push((q, Arc::new(SubmitGate::new())));
            }
        }
        for idx in 0..device.transfer_queue_count() {
            if let Some(q) = device.transfer_queue(idx)
                && !queue_gates.iter().any(|(existing, _)| *existing == q)
            {
                queue_gates.push((q, Arc::new(SubmitGate::new())));
            }
        }

        // Core Vulkan does not expose SM/CU counts without vendor extensions; report a conservative
        // positive default so planners computing `max_resident_threads()` never divide by zero.
        let attributes = DeviceAttributes {
            multiprocessors: 1,
            max_shared_memory_per_block_optin: props.max_compute_shared_memory_size.max(1),
            max_threads_per_multiprocessor: props.max_compute_work_group_invocations.max(1),
        };

        Ok(Arc::new(Self {
            device,
            options: options.clone(),
            sync2,
            poison: Poison::new(),
            failure_domain: FailureDomain::new(),
            attributes,
            queue_gates,
            registry: LaneRegistry::new(),
        }))
    }

    /// Returns the underlying [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.device
    }

    /// Returns the options this GPU was constructed with.
    pub fn options(&self) -> &VulkanGpuOptions {
        &self.options
    }

    /// Returns the loaded `ash::Entry` function table.
    pub fn raw_entry(&self) -> &ash::Entry {
        self.device.raw_entry()
    }

    /// Returns the underlying `ash::Instance`.
    pub fn raw_instance(&self) -> &ash::Instance {
        self.device.raw_instance()
    }

    /// Returns the underlying `vk::PhysicalDevice`.
    pub fn raw_physical_device(&self) -> vk::PhysicalDevice {
        self.device.raw_physical_device()
    }

    /// Returns the underlying `ash::Device`.
    pub fn raw_device(&self) -> &ash::Device {
        self.device.raw_device()
    }

    /// Returns the shared [`FailureDomain`] for all lanes opened on this device.
    pub fn failure_domain(&self) -> &Arc<FailureDomain> {
        &self.failure_domain
    }

    /// Polls every live lane's timeline semaphore non-blockingly and fires any retired slots or
    /// notifications.
    ///
    /// Lock-free and safe inside a `HotScope`; intended for [`RetirePoolSpec::with_readiness`](crate::RetirePoolSpec::with_readiness).
    pub fn poll_retirements(&self) {
        self.registry.for_each_live(|queue| {
            let _ = queue.poll_retirements();
        });
    }

    pub(crate) fn queue_gate(&self, queue: vk::Queue) -> Arc<SubmitGate> {
        self.queue_gates
            .iter()
            .find(|(q, _)| *q == queue)
            .map(|(_, gate)| gate.clone())
            .expect("every device queue has a SubmitGate")
    }

    pub(crate) fn register_lanes(&self, lanes: impl IntoIterator<Item = RegisteredLane>) {
        self.registry.register(lanes);
    }

    pub(crate) fn lookup_timeline(&self, marker: Marker) -> Option<Arc<TimelineState>> {
        self.registry.lookup_timeline(marker)
    }

    /// Converts a Vulkan call error into [`GpuError`], poisoning the device and failing all pending
    /// retirements on `VK_ERROR_DEVICE_LOST`.
    pub(crate) fn check(&self, call: &'static str, result: vk::Result) -> Result<(), GpuError> {
        if result == vk::Result::SUCCESS {
            return Ok(());
        }
        let err = classify(call, result);
        if matches!(err, GpuError::Fault { .. }) {
            note_fault(&self.poison, &err);
            self.fail_all_retirements(POISONED_STATUS);
        }
        Err(err)
    }

    /// Poisons the device with `result` from `call` and fails all pending retirements.
    pub(crate) fn fail(&self, call: &'static str, result: vk::Result) -> GpuError {
        let err = classify(call, result);
        note_unrecoverable(&self.poison, &err);
        self.fail_all_retirements(POISONED_STATUS);
        err
    }

    fn fail_all_retirements(&self, status: i32) {
        self.registry
            .for_each_live(|queue| queue.fail_retirements(status));
    }

    /// Dispatches `vkCmdPipelineBarrier2` to Vulkan 1.3 core or `VK_KHR_synchronization2`.
    ///
    /// # Safety
    /// `cmd` must be a recording command buffer belonging to `self.raw_device()`.
    pub(crate) unsafe fn cmd_pipeline_barrier2(
        &self,
        cmd: vk::CommandBuffer,
        dep: &vk::DependencyInfo<'_>,
    ) {
        if let Some(sync2) = &self.sync2 {
            // SAFETY: caller guarantees `cmd` is recording on this device; `sync2` is loaded for it.
            unsafe { sync2.cmd_pipeline_barrier2(cmd, dep) };
        } else {
            // SAFETY: caller guarantees `cmd` is recording on this Vulkan 1.3 device.
            unsafe { self.device.raw_device().cmd_pipeline_barrier2(cmd, dep) };
        }
    }

    /// Dispatches `vkCmdWriteTimestamp2` to Vulkan 1.3 core or `VK_KHR_synchronization2`.
    ///
    /// # Safety
    /// `cmd` must be a recording command buffer and `pool` a valid timestamp query pool on this
    /// device with `query` in range and reset.
    pub(crate) unsafe fn cmd_write_timestamp2(
        &self,
        cmd: vk::CommandBuffer,
        stage: vk::PipelineStageFlags2,
        pool: vk::QueryPool,
        query: u32,
    ) {
        if let Some(sync2) = &self.sync2 {
            // SAFETY: caller upholds recording and query pool validity invariants.
            unsafe { sync2.cmd_write_timestamp2(cmd, stage, pool, query) };
        } else {
            // SAFETY: caller upholds recording and query pool validity invariants.
            unsafe {
                self.device
                    .raw_device()
                    .cmd_write_timestamp2(cmd, stage, pool, query)
            };
        }
    }

    /// Dispatches `vkQueueSubmit2` to Vulkan 1.3 core or `VK_KHR_synchronization2`.
    ///
    /// # Safety
    /// Caller must hold external synchronization on `queue` (via `self.queue_gate(queue)`) and
    /// uphold all `VkSubmitInfo2` lifetime and resource validity invariants.
    pub(crate) unsafe fn queue_submit2(
        &self,
        queue: vk::Queue,
        submits: &[vk::SubmitInfo2<'_>],
        fence: vk::Fence,
    ) -> Result<(), GpuError> {
        let res = if let Some(sync2) = &self.sync2 {
            // SAFETY: caller holds external synchronization on `queue` and valid `submits`.
            unsafe { sync2.queue_submit2(queue, submits, fence) }
        } else {
            // SAFETY: caller holds external synchronization on `queue` and valid `submits`.
            unsafe {
                self.device
                    .raw_device()
                    .queue_submit2(queue, submits, fence)
            }
        };
        match res {
            Ok(()) => Ok(()),
            Err(code) => self.check("vkQueueSubmit2", code),
        }
    }
}

impl Gpu for VulkanGpu {
    type Stream = VulkanStream;
    type Module = VulkanModule;
    type Kernel = VulkanKernel;
    type Graph = VulkanGraph;
    type Sequence<'a> = VulkanSequence<'a>;

    fn open_lanes_at(
        self: &Arc<Self>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
    ) -> Result<Vec<VulkanStream>, GpuError> {
        VulkanStream::open(self, first, names, options)
    }

    fn attributes(&self) -> DeviceAttributes {
        self.attributes
    }

    fn poisoned(&self) -> Option<GpuError> {
        self.poison.get()
    }

    fn record<F>(&self, _streams: &mut [&mut VulkanStream], _f: F) -> Result<VulkanGraph, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn rerecord<F>(
        &self,
        _graph: &mut VulkanGraph,
        _streams: &mut [&mut VulkanStream],
        _f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn record_on<F>(
        &self,
        _lanes: &[&VulkanQueue],
        _hold: &mut GraphHold,
        _f: F,
    ) -> Result<VulkanGraph, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn rerecord_on<F>(
        &self,
        _graph: &mut VulkanGraph,
        _lanes: &[&VulkanQueue],
        _hold: &mut GraphHold,
        _f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn fingerprint<F>(&self, _streams: usize, _f: F) -> Result<Fingerprint, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn update<F>(&self, _graph: &mut VulkanGraph, _f: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }
}
