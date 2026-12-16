//! Vulkan GPU device wrapper, options, sync2 dispatch, live-lane registry, and deferred teardown.

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering};
use std::sync::{Arc, Weak};

use euhedral_core::utils::spin_wait::await_while;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{FailureDomain, LaneId};
use euhedral_memory::vulkan::{
    StagingRing, StagingRingOptions, VulkanDevice, VulkanDeviceOptions, ash, vk,
};

use crate::lanes::hold::Frozen;
use crate::{
    Args, DeviceAttributes, Fingerprint, Gpu, GpuError, GraphHold, Kernel, Launch, POISONED_STATUS,
    Poison, Rerecorded, Stream, StreamOptions, SubmitGate,
};

use super::error::{classify, from_vulkan, is_fault, note_fault, note_unrecoverable};
use super::graph::{VulkanGraph, VulkanSequence};
use super::module::{PipelineHandle, VulkanArgsMode, VulkanKernel, VulkanModule};
use super::retire::RetireQueue;
use super::stream::{TimelineState, VulkanQueue, VulkanStream};
use super::transfer::{CopyBackQueue, FillPatternLut, GraphStagingBacking, VulkanCopyBackSource};

/// Default number of primary command buffers preallocated per opened lane.
pub const DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE: usize = 8;

/// Stack-buffered fast-path snapshot capacity for polling live lanes without heap allocation.
const STACK_LANES: usize = 16;

/// Configuration for opening a [`VulkanGpu`].
///
/// All fields are configurable with documented defaults; invalid settings are refused at entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VulkanGpuOptions {
    /// Options forwarded to [`VulkanDevice::open`].
    pub device_options: VulkanDeviceOptions,
    /// Default host staging ring configuration used by stream transfers.
    pub default_staging_options: StagingRingOptions,
    /// Primary command buffers preallocated per opened lane (`1..=u32::MAX`).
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

    /// Sets how many primary command buffers are preallocated per opened lane (`1..=u32::MAX`).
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
        if self.initial_command_buffers_per_lane == 0
            || u32::try_from(self.initial_command_buffers_per_lane).is_err()
        {
            return Err(GpuError::Invalid(format!(
                "initial_command_buffers_per_lane must be in 1..={}, got {}",
                u32::MAX,
                self.initial_command_buffers_per_lane
            )));
        }
        Ok(())
    }
}

/// Snapshot of live [`VulkanQueue`] references collected in one pass without heap allocation for
/// up to [`STACK_LANES`] lanes.
struct LiveSnapshot {
    inline: [Option<Arc<VulkanQueue>>; STACK_LANES],
    inline_len: usize,
    overflow: Vec<Arc<VulkanQueue>>,
}

impl LiveSnapshot {
    fn new() -> Self {
        Self {
            inline: std::array::from_fn(|_| None),
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn push(&mut self, queue: Arc<VulkanQueue>) {
        if self.inline_len < STACK_LANES {
            self.inline[self.inline_len] = Some(queue);
            self.inline_len += 1;
        } else {
            self.overflow.push(queue);
        }
    }

    fn for_each(self, mut f: impl FnMut(&VulkanQueue)) {
        for queue in self.inline.into_iter().take(self.inline_len).flatten() {
            f(&queue);
        }
        for queue in self.overflow {
            f(&queue);
        }
    }
}

struct LaneRegistryState {
    incoming_rx: Consumer<Weak<VulkanQueue>, Single>,
    queues: Vec<Weak<VulkanQueue>>,
}

impl LaneRegistryState {
    fn snapshot_live(&mut self) -> LiveSnapshot {
        self.incoming_rx.drain(|w| self.queues.push(w), u64::MAX);
        let mut live = LiveSnapshot::new();
        self.queues.retain(|weak| match weak.upgrade() {
            Some(queue) => {
                live.push(queue);
                true
            }
            None => false,
        });
        live
    }
}

/// Non-blocking, lock-free registry of live lanes opened on a [`VulkanGpu`].
struct LaneRegistry {
    incoming_tx: Producer<Weak<VulkanQueue>, Multi>,
    reg_epoch: AtomicU64,
    poison_status: AtomicI32,
    state: ClaimCell<LaneRegistryState>,
}

impl LaneRegistry {
    fn new() -> Self {
        let queue = MpscQueue::new(32);
        let incoming_tx = queue.producer();
        let incoming_rx = queue.consumer();
        Self {
            incoming_tx,
            reg_epoch: AtomicU64::new(0),
            poison_status: AtomicI32::new(0),
            state: ClaimCell::new(LaneRegistryState {
                incoming_rx,
                queues: Vec::new(),
            }),
        }
    }

    fn register(&self, queues: impl IntoIterator<Item = Weak<VulkanQueue>>) {
        for weak in queues {
            let _ = self.incoming_tx.offer(weak);
        }
        self.reg_epoch.fetch_add(1, Ordering::SeqCst);
        let status = self.poison_status.load(Ordering::SeqCst);
        if status != 0 {
            self.fail_all(status);
        }
    }

    fn poll_all(&self) {
        let Some(mut guard) = self.state.try_claim() else {
            return;
        };
        let live = guard.snapshot_live();
        guard.release_seq_cst();
        live.for_each(|queue| {
            let _ = queue.poll_retirements();
        });
    }

    fn fail_all(&self, status: i32) {
        let code = if status == 0 { POISONED_STATUS } else { status };
        let _ = self
            .poison_status
            .compare_exchange(0, code, Ordering::SeqCst, Ordering::SeqCst);
        loop {
            let mut guard = loop {
                if let Some(guard) = self.state.try_claim() {
                    break guard;
                }
                await_while(|| self.state.is_claimed());
            };
            let seen_epoch = self.reg_epoch.load(Ordering::Acquire);
            let live = guard.snapshot_live();
            guard.release_seq_cst();
            live.for_each(|queue| queue.fail_retirements(code));
            if self.reg_epoch.load(Ordering::SeqCst) == seen_epoch {
                break;
            }
        }
    }
}

/// Vulkan pool handles, staging rings, pending host copy-backs, and peer timeline references
/// deferred for non-blocking destruction once `timeline` reaches `target_seq` (or on
/// `VK_ERROR_DEVICE_LOST`).
pub(crate) struct DeferredDestroy {
    pub(crate) timeline: Arc<TimelineState>,
    pub(crate) target_seq: u64,
    pub(crate) cmd_pool: Option<vk::CommandPool>,
    pub(crate) extra_cmd_pools: Vec<vk::CommandPool>,
    pub(crate) semaphores: Vec<vk::Semaphore>,
    pub(crate) query_pool: Option<vk::QueryPool>,
    #[allow(
        dead_code,
        reason = "held to keep peer VkSemaphores alive until target_seq retires"
    )]
    pub(crate) waits: Vec<Arc<TimelineState>>,
    #[allow(
        dead_code,
        reason = "held to keep in-flight VkPipelines alive until target_seq retires"
    )]
    pub(crate) pipelines: Vec<Arc<PipelineHandle>>,
    #[allow(
        dead_code,
        reason = "held to keep in-flight StagingRing VkBuffer/VkDeviceMemory alive until target_seq retires"
    )]
    pub(crate) staging: Option<StagingRing>,
    #[allow(
        dead_code,
        reason = "held to keep in-flight graph staging buffer alive until target_seq retires"
    )]
    pub(crate) graph_staging: Option<Arc<GraphStagingBacking>>,
    #[allow(
        dead_code,
        reason = "held to keep recorded host buffers alive until target_seq retires"
    )]
    pub(crate) kept: Frozen,
    pub(crate) copy_backs: Option<Arc<CopyBackQueue<VulkanCopyBackSource>>>,
    pub(crate) returned_rx: Option<Consumer<VulkanCopyBackSource, Single>>,
    pub(crate) retires: Option<Arc<RetireQueue>>,
}

// SAFETY: non-dispatchable `vk::CommandPool` / `vk::QueryPool` handles are destroyed only once
// exclusively under `DeferredDestroyQueue`'s `ClaimCell` or `&mut self` drop; all `Arc` fields are
// `Send + Sync`.
unsafe impl Send for DeferredDestroy {}

struct DeferredDestroyState {
    incoming_rx: Consumer<DeferredDestroy, Single>,
    pending: Vec<DeferredDestroy>,
}

/// Lock-free deferred-destruction queue drained non-blockingly by [`VulkanGpu::poll_retirements`].
struct DeferredDestroyQueue {
    incoming_tx: Producer<DeferredDestroy, Multi>,
    push_epoch: AtomicU64,
    poison_status: AtomicI32,
    state: ClaimCell<DeferredDestroyState>,
}

impl DeferredDestroyQueue {
    fn new() -> Self {
        let queue = MpscQueue::new(32);
        let incoming_tx = queue.producer();
        let incoming_rx = queue.consumer();
        Self {
            incoming_tx,
            push_epoch: AtomicU64::new(0),
            poison_status: AtomicI32::new(0),
            state: ClaimCell::new(DeferredDestroyState {
                incoming_rx,
                pending: Vec::new(),
            }),
        }
    }

    fn push(&self, entry: DeferredDestroy) {
        let _ = self.incoming_tx.offer(entry);
        self.push_epoch.fetch_add(1, Ordering::SeqCst);
        let status = self.poison_status.load(Ordering::SeqCst);
        if status != 0 {
            self.fail_pending_retires(status);
        }
    }

    fn sweep(&self, gpu: &VulkanGpu) {
        let Some(mut guard) = self.state.try_claim() else {
            return;
        };
        let sweep = sweep_deferred_entries(&mut guard, gpu.raw_device(), gpu.is_device_lost());
        guard.release_seq_cst();

        if sweep.observed_device_lost {
            gpu.device_lost.store(true, Ordering::Release);
        }
        if let Some(code) = sweep.first_err {
            let _ = gpu.fail("vkGetSemaphoreCounterValue", code);
        }
        let lost = sweep.observed_device_lost || gpu.is_device_lost() || gpu.poison.get().is_some();
        for item in sweep.finished_retires {
            if lost {
                item.retires.fail_all(POISONED_STATUS);
            } else {
                item.retires.drain_completed(item.completed);
            }
        }
    }

    fn fail_pending_retires(&self, status: i32) {
        let code = if status == 0 { POISONED_STATUS } else { status };
        let _ = self
            .poison_status
            .compare_exchange(0, code, Ordering::SeqCst, Ordering::SeqCst);
        loop {
            let mut guard = loop {
                if let Some(guard) = self.state.try_claim() {
                    break guard;
                }
                await_while(|| self.state.is_claimed());
            };
            let seen_epoch = self.push_epoch.load(Ordering::Acquire);
            let state = &mut *guard;
            state
                .incoming_rx
                .drain(|entry| state.pending.push(entry), u64::MAX);
            let copy_backs: Vec<Arc<CopyBackQueue<VulkanCopyBackSource>>> = state
                .pending
                .iter()
                .filter_map(|entry| entry.copy_backs.clone())
                .collect();
            let retires: Vec<Arc<RetireQueue>> = state
                .pending
                .iter()
                .filter_map(|entry| entry.retires.clone())
                .collect();
            guard.release_seq_cst();
            for cb in copy_backs {
                cb.discard_all();
            }
            for q in retires {
                q.fail_all(code);
            }
            if self.push_epoch.load(Ordering::SeqCst) == seen_epoch {
                break;
            }
        }
    }

    fn sweep_on_drop(&mut self, device: &ash::Device, device_lost: bool) {
        let state = self.state.get_mut();
        let sweep = sweep_deferred_entries(state, device, device_lost);
        for item in sweep.finished_retires {
            if sweep.observed_device_lost {
                item.retires.fail_all(POISONED_STATUS);
            } else {
                item.retires.drain_completed(item.completed);
            }
        }
        // Any remaining entries still had in-flight GPU work when `VulkanGpu` dropped; discard
        // pending host copy-backs without touching user memory and fail pending retirement
        // notifications without destroying in-flight pools.
        for entry in state.pending.drain(..) {
            if let Some(cb) = entry.copy_backs {
                cb.discard_all();
            }
            if let Some(retires) = entry.retires {
                retires.fail_all(POISONED_STATUS);
            }
        }
    }
}

struct DeferredRetire {
    retires: Arc<RetireQueue>,
    completed: u64,
}

struct DeferredSweepResult {
    finished_retires: Vec<DeferredRetire>,
    first_err: Option<vk::Result>,
    observed_device_lost: bool,
}

fn sweep_deferred_entries(
    state: &mut DeferredDestroyState,
    device: &ash::Device,
    mut device_lost: bool,
) -> DeferredSweepResult {
    state
        .incoming_rx
        .drain(|entry| state.pending.push(entry), u64::MAX);
    let mut finished_retires: Vec<DeferredRetire> = Vec::new();
    let mut first_err: Option<vk::Result> = None;

    let mut idx = 0usize;
    while idx < state.pending.len() {
        let ready_completed = if device_lost {
            Some(state.pending[idx].target_seq)
        } else {
            match state.pending[idx].timeline.poll_nonblocking_raw(device) {
                Ok(hw_raw) => {
                    let target_seq = state.pending[idx].target_seq;
                    let completed = hw_raw.min(target_seq);
                    let (visible, cb_failed) = match &state.pending[idx].copy_backs {
                        Some(cb) => (cb.drain_through(completed), cb.is_failed()),
                        None => (completed, false),
                    };
                    if let Some(rx) = &mut state.pending[idx].returned_rx {
                        rx.drain(|_chunk| {}, u64::MAX);
                    }
                    if completed >= target_seq && (visible >= target_seq || cb_failed) {
                        Some(visible)
                    } else {
                        if visible > 0
                            && let Some(retires) = &state.pending[idx].retires
                        {
                            finished_retires.push(DeferredRetire {
                                retires: retires.clone(),
                                completed: visible,
                            });
                        }
                        None
                    }
                }
                Err(code) => {
                    if first_err.is_none() || (is_fault(code) && !first_err.is_some_and(is_fault)) {
                        first_err = Some(code);
                    }
                    if is_fault(code) {
                        device_lost = true;
                        Some(state.pending[idx].target_seq)
                    } else {
                        None
                    }
                }
            }
        };

        if let Some(completed) = ready_completed {
            let mut entry = state.pending.swap_remove(idx);
            if device_lost && let Some(cb) = &entry.copy_backs {
                cb.discard_all();
            }
            if let Some(rx) = &mut entry.returned_rx {
                rx.drain(|_chunk| {}, u64::MAX);
            }
            if let Some(cmd_pool) = entry.cmd_pool {
                // SAFETY: `completed >= entry.target_seq` or `VK_ERROR_DEVICE_LOST`; all submitted
                // command buffers from `cmd_pool` have completed on the GPU.
                unsafe { device.destroy_command_pool(cmd_pool, None) };
            }
            for cmd_pool in entry.extra_cmd_pools {
                // SAFETY: `completed >= entry.target_seq` or `VK_ERROR_DEVICE_LOST`; all submitted
                // command buffers from `cmd_pool` have completed on the GPU.
                unsafe { device.destroy_command_pool(cmd_pool, None) };
            }
            for semaphore in entry.semaphores {
                // SAFETY: `completed >= entry.target_seq` or `VK_ERROR_DEVICE_LOST`; no in-flight
                // signal or wait references `semaphore`.
                unsafe { device.destroy_semaphore(semaphore, None) };
            }
            if let Some(query_pool) = entry.query_pool {
                // SAFETY: `completed >= entry.target_seq` or `VK_ERROR_DEVICE_LOST`; all submitted
                // timestamp writes to `query_pool` have completed on the GPU.
                unsafe { device.destroy_query_pool(query_pool, None) };
            }
            if let Some(retires) = entry.retires {
                finished_retires.push(DeferredRetire { retires, completed });
            }
            drop(entry.staging);
            drop(entry.graph_staging);
            drop(entry.kept);
            drop(entry.copy_backs);
            drop(entry.returned_rx);
            drop(entry.pipelines);
            drop(entry.waits);
            drop(entry.timeline);
        } else {
            idx += 1;
        }
    }

    DeferredSweepResult {
        finished_retires,
        first_err,
        observed_device_lost: device_lost,
    }
}

/// Vulkan 1.2+ [`Gpu`] backend wrapping `euhedral-memory`'s [`VulkanDevice`].
///
/// Thread safety: `Send + Sync`. Multiple lanes may share one physical `vk::Queue`; each physical
/// queue is serialized by its own [`SubmitGate`] during `vkQueueSubmit2`.
///
/// Lifecycle: callers let submitted device work retire (for example via
/// [`poll_retirements`](Self::poll_retirements) or [`RetirePool`](crate::RetirePool)) before
/// dropping the last `Arc<VulkanGpu>` and `Arc<VulkanDevice>`.
pub struct VulkanGpu {
    device: Arc<VulkanDevice>,
    options: VulkanGpuOptions,
    /// Loaded only when the device uses `VK_KHR_synchronization2` (Vulkan 1.2) instead of core 1.3.
    sync2: Option<ash::khr::synchronization2::Device>,
    pub(crate) poison: Poison,
    device_lost: AtomicBool,
    failure_domain: Arc<FailureDomain>,
    attributes: DeviceAttributes,
    /// Per-physical-`vk::Queue` submission gate deduplicated by raw queue handle.
    queue_gates: Vec<(vk::Queue, Arc<SubmitGate>)>,
    fill_lut: FillPatternLut,
    pipeline_cache: vk::PipelineCache,
    pipeline_layout: vk::PipelineLayout,
    max_push_constants_size: u32,
    registry: LaneRegistry,
    deferred: DeferredDestroyQueue,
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
            .field("device_lost", &self.is_device_lost())
            .field("attributes", &self.attributes)
            .field("max_push_constants_size", &self.max_push_constants_size)
            .field("physical_queues", &self.queue_gates.len())
            .finish()
    }
}

impl Drop for VulkanGpu {
    fn drop(&mut self) {
        self.deferred
            .sweep_on_drop(self.device.raw_device(), self.is_device_lost());
        let raw_dev = self.device.raw_device();
        // SAFETY: `VulkanGpu` contract requires callers to retire submitted GPU work before
        // dropping `VulkanGpu`; `pipeline_layout` and `pipeline_cache` belong to `raw_dev` and are
        // destroyed once here.
        unsafe {
            raw_dev.destroy_pipeline_layout(self.pipeline_layout, None);
            raw_dev.destroy_pipeline_cache(self.pipeline_cache, None);
        }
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

        let max_push_constants_size = props.max_push_constants_size & !3;
        if max_push_constants_size < 8 {
            return Err(GpuError::Load(format!(
                "physical device max_push_constants_size ({}) is below minimum 8 bytes",
                props.max_push_constants_size
            )));
        }

        let fill_lut = FillPatternLut::new(device.clone())?;
        let raw_dev = device.raw_device();
        let cache_info = vk::PipelineCacheCreateInfo::default();
        // SAFETY: `raw_dev` is live and `cache_info` is empty initial cache data.
        let pipeline_cache = unsafe { raw_dev.create_pipeline_cache(&cache_info, None) }
            .map_err(|code| classify("vkCreatePipelineCache", code))?;

        let push_ranges = [vk::PushConstantRange::default()
            .stage_flags(vk::ShaderStageFlags::COMPUTE)
            .offset(0)
            .size(max_push_constants_size)];
        let layout_info =
            vk::PipelineLayoutCreateInfo::default().push_constant_ranges(&push_ranges);
        // SAFETY: `raw_dev` is live and `push_ranges` is a valid non-zero 4-byte-aligned range.
        let pipeline_layout = match unsafe { raw_dev.create_pipeline_layout(&layout_info, None) } {
            Ok(layout) => layout,
            Err(code) => {
                // SAFETY: `pipeline_cache` was just created and is unused.
                unsafe { raw_dev.destroy_pipeline_cache(pipeline_cache, None) };
                return Err(classify("vkCreatePipelineLayout", code));
            }
        };

        Ok(Arc::new(Self {
            device,
            options: options.clone(),
            sync2,
            poison: Poison::new(),
            device_lost: AtomicBool::new(false),
            failure_domain: FailureDomain::new(),
            attributes,
            queue_gates,
            fill_lut,
            pipeline_cache,
            pipeline_layout,
            max_push_constants_size,
            registry: LaneRegistry::new(),
            deferred: DeferredDestroyQueue::new(),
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

    /// Returns the 1024-byte `TRANSFER_SRC` fill-pattern lookup buffer used for unaligned `memset`.
    pub fn fill_lut_buffer(&self) -> vk::Buffer {
        self.fill_lut.raw_buffer()
    }

    /// Returns the shared `vk::PipelineCache` used for compute pipeline creation on this device.
    pub fn raw_pipeline_cache(&self) -> vk::PipelineCache {
        self.pipeline_cache
    }

    /// Returns the shared push-constant compute `vk::PipelineLayout` for this device.
    pub fn raw_pipeline_layout(&self) -> vk::PipelineLayout {
        self.pipeline_layout
    }

    /// Returns the usable 4-byte-aligned push-constant budget in bytes (`<= maxPushConstantsSize`).
    pub fn max_push_constants_size(&self) -> u32 {
        self.max_push_constants_size
    }

    /// Returns the shared [`FailureDomain`] for all lanes opened on this device.
    pub fn failure_domain(&self) -> &Arc<FailureDomain> {
        &self.failure_domain
    }

    /// Returns `true` once `VK_ERROR_DEVICE_LOST` has been observed on this device.
    pub fn is_device_lost(&self) -> bool {
        self.device_lost.load(Ordering::Acquire)
    }

    /// Returns the [`SubmitGate`] serializing `vkQueueSubmit2` calls on physical `queue`, or
    /// `None` if `queue` does not belong to this device.
    pub fn submit_gate(&self, queue: vk::Queue) -> Option<&Arc<SubmitGate>> {
        self.queue_gates
            .iter()
            .find(|(q, _)| *q == queue)
            .map(|(_, gate)| gate)
    }

    /// Polls every live lane's timeline semaphore non-blockingly, delivers retired slots and
    /// notifications, and reclaims any deferred-destruction Vulkan pools whose work completed.
    ///
    /// Lock-free, non-blocking, and safe inside a `HotScope`; intended for
    /// [`RetirePoolSpec::with_readiness`](crate::RetirePoolSpec::with_readiness).
    pub fn poll_retirements(&self) {
        self.registry.poll_all();
        self.deferred.sweep(self);
    }

    pub(crate) fn queue_gate(&self, queue: vk::Queue) -> Arc<SubmitGate> {
        self.submit_gate(queue)
            .expect("every device queue has a SubmitGate")
            .clone()
    }

    pub(crate) fn register_lanes(&self, lanes: impl IntoIterator<Item = Weak<VulkanQueue>>) {
        self.registry.register(lanes);
    }

    pub(crate) fn defer_destroy(&self, entry: DeferredDestroy) {
        self.deferred.push(entry);
    }

    /// Validates kernel device ownership, launch geometry, and argument size constraints shared by
    /// direct stream submissions and graph sequences.
    pub(crate) fn validate_launch(
        &self,
        kernel: &VulkanKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        if !std::ptr::eq(Arc::as_ptr(kernel.gpu()), self) {
            return Err(GpuError::Invalid(format!(
                "{}: kernel belongs to a different VulkanGpu device",
                kernel.name()
            )));
        }
        if launch.grid.x == 0 || launch.grid.y == 0 || launch.grid.z == 0 {
            return Err(GpuError::Invalid(format!(
                "{}: launch grid dimensions must all be > 0, got ({}, {}, {})",
                kernel.name(),
                launch.grid.x,
                launch.grid.y,
                launch.grid.z
            )));
        }
        if launch.block.x == 0 || launch.block.y == 0 || launch.block.z == 0 {
            return Err(GpuError::Invalid(format!(
                "{}: launch block dimensions must all be > 0, got ({}, {}, {})",
                kernel.name(),
                launch.block.x,
                launch.block.y,
                launch.block.z
            )));
        }
        let max_grid = self.device.properties().max_compute_work_group_count;
        if launch.grid.x > max_grid[0] || launch.grid.y > max_grid[1] || launch.grid.z > max_grid[2]
        {
            return Err(GpuError::Invalid(format!(
                "{}: launch grid ({}, {}, {}) exceeds device maxComputeWorkGroupCount ({}, {}, {})",
                kernel.name(),
                launch.grid.x,
                launch.grid.y,
                launch.grid.z,
                max_grid[0],
                max_grid[1],
                max_grid[2]
            )));
        }
        if launch.shared_bytes > 0 {
            return Err(GpuError::Invalid(format!(
                "{}: Vulkan compute shaders declare shared memory statically; dynamic Launch::shared_bytes ({}) is not supported",
                kernel.name(),
                launch.shared_bytes
            )));
        }
        if launch.programmatic {
            return Err(GpuError::Invalid(format!(
                "{}: Launch::programmatic is not supported on Vulkan",
                kernel.name()
            )));
        }
        if let Some(expected) = kernel.local_size()
            && launch.block != expected
        {
            return Err(GpuError::Invalid(format!(
                "{}: launch block ({}, {}, {}) does not match kernel local_size ({}, {}, {})",
                kernel.name(),
                launch.block.x,
                launch.block.y,
                launch.block.z,
                expected.x,
                expected.y,
                expected.z
            )));
        }
        let raw = args.bytes();
        let max_push = self.max_push_constants_size as usize;
        match kernel.args_mode() {
            VulkanArgsMode::PushConstants => {
                let padded_len = raw.len().next_multiple_of(4);
                if padded_len > max_push {
                    return Err(GpuError::Args(format!(
                        "{}: packed arguments ({} bytes, padded {padded_len}) exceed device \
                         max_push_constants_size ({max_push} bytes); use VulkanArgsMode::IndirectBuffer \
                         with a shader accepting a PhysicalStorageBuffer arguments pointer",
                        kernel.name(),
                        raw.len()
                    )));
                }
            }
            VulkanArgsMode::IndirectBuffer => {
                if !raw.is_empty() {
                    let staging_options = self.options.default_staging_options;
                    if !staging_options.with_device_address {
                        return Err(GpuError::Invalid(format!(
                            "{}: VulkanArgsMode::IndirectBuffer requires StagingRingOptions::with_device_address = true",
                            kernel.name()
                        )));
                    }
                    if (staging_options.chunk_bytes & 7) != 0 {
                        return Err(GpuError::Invalid(format!(
                            "{}: VulkanArgsMode::IndirectBuffer requires 8-byte-aligned StagingRingOptions::chunk_bytes, got {}",
                            kernel.name(),
                            staging_options.chunk_bytes
                        )));
                    }
                    if (raw.len() as u64) > staging_options.chunk_bytes {
                        return Err(GpuError::Args(format!(
                            "{}: packed arguments ({} bytes) exceed StagingRing chunk_bytes ({} bytes)",
                            kernel.name(),
                            raw.len(),
                            staging_options.chunk_bytes
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    /// Converts a Vulkan call error into [`GpuError`], poisoning the device and failing all pending
    /// retirements on `VK_ERROR_DEVICE_LOST`. Must not be called while holding a lane or queue
    /// gate.
    pub(crate) fn check(&self, call: &'static str, result: vk::Result) -> Result<(), GpuError> {
        if result == vk::Result::SUCCESS {
            return Ok(());
        }
        let err = classify(call, result);
        if is_fault(result) {
            self.device_lost.store(true, Ordering::Release);
            note_fault(&self.poison, &err);
            self.fail_all_retirements(POISONED_STATUS);
        }
        Err(err)
    }

    /// Poisons the device with `result` from `call` and fails all pending retirements. Must not be
    /// called while holding a lane or queue gate.
    pub(crate) fn fail(&self, call: &'static str, result: vk::Result) -> GpuError {
        if is_fault(result) {
            self.device_lost.store(true, Ordering::Release);
        }
        let err = classify(call, result);
        note_unrecoverable(&self.poison, &err);
        self.fail_all_retirements(POISONED_STATUS);
        err
    }

    fn fail_all_retirements(&self, status: i32) {
        self.registry.fail_all(status);
        self.deferred.fail_pending_retires(status);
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

    /// Dispatches `vkQueueSubmit2` to Vulkan 1.3 core or `VK_KHR_synchronization2`, returning the
    /// raw `vk::Result` so callers can invoke [`check`](Self::check) after releasing submission
    /// gates.
    ///
    /// # Safety
    /// Caller must hold external synchronization on `queue` (via `self.queue_gate(queue)`) and
    /// uphold all `VkSubmitInfo2` lifetime and resource validity invariants.
    pub(crate) unsafe fn queue_submit2_raw(
        &self,
        queue: vk::Queue,
        submits: &[vk::SubmitInfo2<'_>],
        fence: vk::Fence,
    ) -> Result<(), vk::Result> {
        if let Some(sync2) = &self.sync2 {
            // SAFETY: caller holds external synchronization on `queue` and valid `submits`.
            unsafe { sync2.queue_submit2(queue, submits, fence) }
        } else {
            // SAFETY: caller holds external synchronization on `queue` and valid `submits`.
            unsafe {
                self.device
                    .raw_device()
                    .queue_submit2(queue, submits, fence)
            }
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

    fn record<F>(&self, streams: &mut [&mut VulkanStream], f: F) -> Result<VulkanGraph, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        let gpu = streams
            .first()
            .ok_or_else(|| GpuError::Invalid("a recording needs a stream".into()))?
            .gpu()
            .clone();
        for stream in streams.iter() {
            if !std::ptr::eq(Arc::as_ptr(stream.gpu()), self) {
                return Err(GpuError::Invalid(
                    "recording stream belongs to a different VulkanGpu device".into(),
                ));
            }
        }
        VulkanGraph::record_streams(&gpu, streams, f)
    }

    fn rerecord<F>(
        &self,
        graph: &mut VulkanGraph,
        streams: &mut [&mut VulkanStream],
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        if !std::ptr::eq(Arc::as_ptr(graph.gpu()), self) {
            return Err(GpuError::Invalid(
                "graph belongs to a different VulkanGpu device".into(),
            ));
        }
        if streams.is_empty() {
            return Err(GpuError::Invalid("a recording needs a stream".into()));
        }
        for stream in streams.iter() {
            if !std::ptr::eq(Arc::as_ptr(stream.gpu()), self) {
                return Err(GpuError::Invalid(
                    "recording stream belongs to a different VulkanGpu device".into(),
                ));
            }
        }
        graph.rerecord_streams(streams, f)
    }

    fn record_on<F>(
        &self,
        lanes: &[&VulkanQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<VulkanGraph, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        let gpu = lanes
            .first()
            .ok_or_else(|| GpuError::Invalid("a recording needs a lane".into()))?
            .gpu()
            .clone();
        for (i, lane) in lanes.iter().enumerate() {
            if !std::ptr::eq(Arc::as_ptr(lane.gpu()), self) {
                return Err(GpuError::Invalid(
                    "recording lane belongs to a different VulkanGpu device".into(),
                ));
            }
            if lanes[i + 1..]
                .iter()
                .any(|other| std::ptr::eq(*lane, *other))
            {
                return Err(GpuError::Invalid("recording lanes must be distinct".into()));
            }
        }
        VulkanGraph::record_lanes(&gpu, lanes, hold, f)
    }

    fn rerecord_on<F>(
        &self,
        graph: &mut VulkanGraph,
        lanes: &[&VulkanQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        if !std::ptr::eq(Arc::as_ptr(graph.gpu()), self) {
            return Err(GpuError::Invalid(
                "graph belongs to a different VulkanGpu device".into(),
            ));
        }
        if lanes.is_empty() {
            return Err(GpuError::Invalid("a recording needs a lane".into()));
        }
        for (i, lane) in lanes.iter().enumerate() {
            if !std::ptr::eq(Arc::as_ptr(lane.gpu()), self) {
                return Err(GpuError::Invalid(
                    "recording lane belongs to a different VulkanGpu device".into(),
                ));
            }
            if lanes[i + 1..]
                .iter()
                .any(|other| std::ptr::eq(*lane, *other))
            {
                return Err(GpuError::Invalid("recording lanes must be distinct".into()));
            }
        }
        graph.rerecord_lanes(lanes, hold, f)
    }

    fn fingerprint<F>(&self, streams: usize, f: F) -> Result<Fingerprint, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        VulkanGraph::fingerprint_pass(self, streams, f)
    }

    fn update<F>(&self, graph: &mut VulkanGraph, f: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        if !std::ptr::eq(Arc::as_ptr(graph.gpu()), self) {
            return Err(GpuError::Invalid(
                "graph belongs to a different VulkanGpu device".into(),
            ));
        }
        graph.update_pass(f)
    }

    fn unchanged<F>(&self, graph: &mut VulkanGraph, f: F) -> Result<Option<bool>, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        self.poison.check()?;
        if !std::ptr::eq(Arc::as_ptr(graph.gpu()), self) {
            return Err(GpuError::Invalid(
                "graph belongs to a different VulkanGpu device".into(),
            ));
        }
        graph.unchanged_pass(f)
    }
}
