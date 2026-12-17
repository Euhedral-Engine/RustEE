//! Lock-free CUDA [`SurfacePool`] supporting pitched 2D allocations and exportable VMM backing.
//!
//! Reuses `euhedral_memory::cuda::{Device, PitchedAllocation, Vmm, VmmBlock, ShareableHandle}` and
//! `euhedral_memory::backend::Reaper` so surfaces dropped while GPU work is still in flight hold
//! their backing slot until the attached lane [`Marker`] retires (or the lane pool is declared
//! dead / device poisoned), and CUDA frees route through [`Device::defer_or_run`] while skipping
//! driver calls on a poisoned device.
//!
//! Thread safety: [`CudaSurfacePool`] is `Send + Sync`. Steady-state acquire, release,
//! availability checks, doorbell setup, and wake arming use lock-free atomics with zero heap
//! allocations on the unarmed path.

use std::fmt;
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering, fence};
use std::sync::{Arc, Weak};

use euhedral_data_structures::pool::FreeIndexStack;
use euhedral_data_structures::sync::ClaimCell;
use euhedral_gpu::Gpu;
use euhedral_gpu::cuda::{CudaGpu, is_fault};
use euhedral_graph::{LanePool, Marker};
use euhedral_memory::backend::Reaper;
use euhedral_memory::cuda::{
    CuDevicePtr, CudaError, Device, PitchedAllocation, ShareableHandle, Vmm, VmmBlock,
};
use euhedral_memory::{LocationId, Place};

use crate::error::MediaError;
use crate::surface::{
    SurfaceGuard, SurfaceLayout, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface,
    WakeDoorbell,
};
use crate::types::PixelFormat;

/// Default row pitch alignment in bytes for [`CudaSurfaceMemoryMode::VmmExportable`] surfaces.
pub const DEFAULT_VMM_PITCH_ALIGNMENT: usize = 512;
/// Default element width in bytes passed to `cuMemAllocPitch_v2` in
/// [`CudaSurfaceMemoryMode::Pitched`] mode.
pub const DEFAULT_PITCHED_ELEMENT_BYTES: u32 = 16;

/// Backing memory mode for a [`CudaSurfacePool`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CudaSurfaceMemoryMode {
    /// Pitched 2D device allocations via `cuMemAllocPitch_v2` (`PitchedAllocation`).
    #[default]
    Pitched,
    /// Exportable CUDA VMM allocations (`Vmm` / `VmmBlock`) supporting
    /// [`CudaSurfacePool::export_shareable_handle`].
    VmmExportable,
}

/// Configuration for constructing a [`CudaSurfacePool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CudaSurfacePoolConfig {
    /// Backing allocation mode (`Pitched` or `VmmExportable`).
    pub memory_mode: CudaSurfaceMemoryMode,
    /// Row pitch alignment in bytes used in `VmmExportable` mode (non-zero power of two).
    pub vmm_pitch_alignment: usize,
    /// Element size in bytes (`4`, `8`, or `16`) passed to `cuMemAllocPitch_v2` in `Pitched` mode.
    pub pitched_element_bytes: u32,
}

impl Default for CudaSurfacePoolConfig {
    fn default() -> Self {
        Self {
            memory_mode: CudaSurfaceMemoryMode::Pitched,
            vmm_pitch_alignment: DEFAULT_VMM_PITCH_ALIGNMENT,
            pitched_element_bytes: DEFAULT_PITCHED_ELEMENT_BYTES,
        }
    }
}

impl CudaSurfacePoolConfig {
    /// Validates pool configuration parameters.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `vmm_pitch_alignment` is not a non-zero power of
    /// two or `pitched_element_bytes` is not `4`, `8`, or `16`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.vmm_pitch_alignment == 0 || !self.vmm_pitch_alignment.is_power_of_two() {
            return Err(MediaError::InvalidConfig(format!(
                "vmm_pitch_alignment must be a non-zero power of two, got {}",
                self.vmm_pitch_alignment
            )));
        }
        if !matches!(self.pitched_element_bytes, 4 | 8 | 16) {
            return Err(MediaError::InvalidConfig(format!(
                "pitched_element_bytes must be 4, 8, or 16, got {}",
                self.pitched_element_bytes
            )));
        }
        Ok(())
    }
}

enum SlotBacking {
    Pitched(ManuallyDrop<PitchedAllocation>),
    Vmm(VmmBlock),
}

struct SlotAllocation {
    ptr: CuDevicePtr,
    layout: SurfaceLayout,
    allocation_bytes: u64,
    backing: SlotBacking,
}

struct BackingStore {
    device: Arc<Device>,
    gpu: Option<Arc<CudaGpu>>,
    mode: CudaSurfaceMemoryMode,
    vmm: Option<Arc<Vmm>>,
    slots: Vec<SlotAllocation>,
}

impl BackingStore {
    #[inline]
    fn is_poisoned(&self) -> bool {
        is_device_poisoned(&self.device, self.gpu.as_ref())
    }
}

impl Drop for BackingStore {
    fn drop(&mut self) {
        if self.is_poisoned() {
            // Skip all CUDA driver free calls on a poisoned or declared-dead device.
            return;
        }
        for slot in self.slots.drain(..) {
            match slot.backing {
                SlotBacking::Pitched(mut alloc) => {
                    #[allow(unsafe_code)]
                    // SAFETY: `alloc` is owned exclusively by this slot and dropped once on a
                    // healthy device; `PitchedAllocation::drop` routes through `Device::defer_or_run`.
                    unsafe {
                        ManuallyDrop::drop(&mut alloc);
                    }
                }
                SlotBacking::Vmm(block) => {
                    if let Some(vmm) = self.vmm.clone() {
                        let gpu = self.gpu.clone();
                        self.device
                            .defer_or_run(Place::Device, block.size, move |device| {
                                if is_device_poisoned(device, gpu.as_ref()) {
                                    return;
                                }
                                #[allow(unsafe_code)]
                                // SAFETY: `block` came from `vmm.alloc_vmm`, is freed once here,
                                // and the device is healthy.
                                unsafe {
                                    vmm.free_vmm(block);
                                }
                            });
                    }
                }
            }
        }
    }
}

#[inline]
fn is_device_poisoned(device: &Device, gpu: Option<&Arc<CudaGpu>>) -> bool {
    device.failure_domain().is_dead() || gpu.is_some_and(|g| g.poisoned().is_some())
}

#[derive(Default)]
struct SlotRetirement {
    primary: Option<(Arc<LanePool>, Marker)>,
    extra: Vec<(Arc<LanePool>, Marker)>,
}

impl SlotRetirement {
    fn is_empty(&self) -> bool {
        self.primary.is_none() && self.extra.is_empty()
    }

    fn is_ready(&self) -> bool {
        let primary_ready = self
            .primary
            .as_ref()
            .is_none_or(|(lanes, marker)| lanes.reached(*marker) || lanes.is_dead());
        if !primary_ready {
            return false;
        }
        self.extra
            .iter()
            .all(|(lanes, marker)| lanes.reached(*marker) || lanes.is_dead())
    }

    fn record(&mut self, lanes: Arc<LanePool>, marker: Marker) {
        if let Some((existing_lanes, existing_marker)) = &self.primary
            && (existing_lanes.reached(*existing_marker) || existing_lanes.is_dead())
        {
            self.primary = None;
        }
        self.extra.retain(|(l, m)| !(l.reached(*m) || l.is_dead()));

        match &mut self.primary {
            None => {
                self.primary = Some((lanes, marker));
            }
            Some((_, existing))
                if existing.queue == marker.queue && existing.lane == marker.lane =>
            {
                existing.value = existing.value.max(marker.value);
            }
            Some(_) => {
                if let Some((_, existing)) = self
                    .extra
                    .iter_mut()
                    .find(|(_, m)| m.queue == marker.queue && m.lane == marker.lane)
                {
                    existing.value = existing.value.max(marker.value);
                } else {
                    self.extra.push((lanes, marker));
                }
            }
        }
    }

    fn take(&mut self) -> Self {
        Self {
            primary: self.primary.take(),
            extra: std::mem::take(&mut self.extra),
        }
    }
}

struct DeferredSlotReturn {
    pool: Weak<CudaSurfacePool>,
    slot: u32,
    _backing: Arc<BackingStore>,
}

impl Drop for DeferredSlotReturn {
    fn drop(&mut self) {
        if let Some(pool) = self.pool.upgrade() {
            pool.return_slot_now(self.slot);
        }
    }
}

/// Fixed-capacity CUDA video [`SurfacePool`] backed by pitched 2D allocations or exportable VMM
/// blocks.
///
/// Thread safety: `Send + Sync`.
pub struct CudaSurfacePool {
    spec: SurfacePoolSpec,
    backing: Arc<BackingStore>,
    free: FreeIndexStack,
    free_count: AtomicI64,
    retirements: Vec<ClaimCell<SlotRetirement>>,
    reaper: Reaper<DeferredSlotReturn>,
    wake_armed: AtomicBool,
    doorbell: ClaimCell<Option<WakeDoorbell>>,
    me: Weak<Self>,
}

impl fmt::Debug for CudaSurfacePool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CudaSurfacePool")
            .field("spec", &self.spec)
            .field("memory_mode", &self.backing.mode)
            .field("available", &self.available())
            .field("pending_reap", &self.reaper.pending())
            .field("wake_armed", &self.wake_armed.load(Ordering::Relaxed))
            .finish()
    }
}

impl Drop for CudaSurfacePool {
    fn drop(&mut self) {
        let _ = self.reaper.reap();
        if self.reaper.pending() > 0 && !self.backing.is_poisoned() {
            // Cold teardown backstop: wait for any real GPU stream work still reading or writing
            // pool surfaces before freeing CUDA memory. Returns immediately when no real GPU work
            // is in flight on this context.
            if let Ok(_ctx) = self.backing.device.enter() {
                #[allow(unsafe_code)]
                // SAFETY: primary context is current on cold teardown and device is not poisoned.
                let code = unsafe { (self.backing.device.driver.fns.ctx_synchronize)() };
                if is_fault(code) {
                    self.backing.device.failure_domain().declare_dead();
                }
            }
        }
        let _ = self.reaper.reap_all();
    }
}

impl CudaSurfacePool {
    /// Allocates a [`CudaSurfacePool`] on `gpu` using `mode` and default alignment settings.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] on invalid `spec`, [`MediaError::DeviceLost`] if
    /// `gpu` is already poisoned, or [`MediaError::Memory`] if CUDA allocation fails.
    pub fn new(
        gpu: Arc<CudaGpu>,
        spec: SurfacePoolSpec,
        mode: CudaSurfaceMemoryMode,
    ) -> Result<Arc<Self>, MediaError> {
        Self::with_config(
            gpu,
            spec,
            CudaSurfacePoolConfig {
                memory_mode: mode,
                ..CudaSurfacePoolConfig::default()
            },
        )
    }

    /// Allocates a [`CudaSurfacePool`] on `gpu` with explicit `config`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] on invalid `spec` or `config`,
    /// [`MediaError::DeviceLost`] if `gpu` is poisoned, or [`MediaError::Memory`] on CUDA failure.
    pub fn with_config(
        gpu: Arc<CudaGpu>,
        spec: SurfacePoolSpec,
        config: CudaSurfacePoolConfig,
    ) -> Result<Arc<Self>, MediaError> {
        let device = Arc::clone(gpu.device());
        Self::build(device, Some(gpu), spec, config)
    }

    /// Allocates a [`CudaSurfacePool`] directly on a `euhedral-memory` CUDA [`Device`].
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] on invalid `spec` or `config`,
    /// [`MediaError::DeviceLost`] if `device`'s failure domain is dead, or [`MediaError::Memory`]
    /// on CUDA allocation failure.
    pub fn from_device(
        device: Arc<Device>,
        spec: SurfacePoolSpec,
        config: CudaSurfacePoolConfig,
    ) -> Result<Arc<Self>, MediaError> {
        Self::build(device, None, spec, config)
    }

    fn build(
        device: Arc<Device>,
        gpu: Option<Arc<CudaGpu>>,
        spec: SurfacePoolSpec,
        config: CudaSurfacePoolConfig,
    ) -> Result<Arc<Self>, MediaError> {
        spec.validate()?;
        config.validate()?;
        if is_device_poisoned(&device, gpu.as_ref()) {
            return Err(MediaError::DeviceLost(
                "cannot allocate CUDA surface pool on a poisoned device".into(),
            ));
        }

        let free = FreeIndexStack::new_full(spec.slots)
            .map_err(|err| MediaError::InvalidConfig(err.to_string()))?;
        let (alloc_width_bytes, total_rows) = allocation_dimensions(spec)?;

        let vmm = match config.memory_mode {
            CudaSurfaceMemoryMode::Pitched => None,
            CudaSurfaceMemoryMode::VmmExportable => Some(Arc::new(
                Vmm::new(Arc::clone(&device), LocationId(0), true)
                    .map_err(|err| cuda_alloc_error(&device, err))?,
            )),
        };

        // Populate directly into `BackingStore` so a failure partway frees earlier slots.
        let mut backing = BackingStore {
            device: Arc::clone(&device),
            gpu,
            mode: config.memory_mode,
            vmm: vmm.clone(),
            slots: Vec::with_capacity(spec.slots as usize),
        };

        match config.memory_mode {
            CudaSurfaceMemoryMode::Pitched => {
                for _ in 0..spec.slots {
                    let alloc = PitchedAllocation::alloc(
                        Arc::clone(&device),
                        alloc_width_bytes,
                        total_rows,
                        config.pitched_element_bytes,
                    )
                    .map_err(|err| cuda_alloc_error(&device, err))?;
                    let pitch = alloc.pitch() as u64;
                    let layout = SurfaceLayout::with_pitch(
                        spec.width,
                        spec.height,
                        spec.pixel_format,
                        pitch,
                    )?;
                    let ptr = alloc.ptr();
                    let allocation_bytes = alloc.bytes() as u64;
                    backing.slots.push(SlotAllocation {
                        ptr,
                        layout,
                        allocation_bytes,
                        backing: SlotBacking::Pitched(ManuallyDrop::new(alloc)),
                    });
                }
            }
            CudaSurfaceMemoryMode::VmmExportable => {
                let vmm = vmm.as_ref().expect("VMM created for VmmExportable mode");
                let aligned_pitch = alloc_width_bytes
                    .checked_next_multiple_of(config.vmm_pitch_alignment)
                    .ok_or_else(|| {
                        MediaError::InvalidConfig(format!(
                            "surface pitch alignment overflow for row_bytes {alloc_width_bytes} and alignment {}",
                            config.vmm_pitch_alignment
                        ))
                    })?;
                let layout = SurfaceLayout::with_pitch(
                    spec.width,
                    spec.height,
                    spec.pixel_format,
                    aligned_pitch as u64,
                )?;
                let min_bytes = layout.pitched.total_bytes();
                for _ in 0..spec.slots {
                    let block = vmm
                        .alloc_vmm(min_bytes)
                        .map_err(|err| cuda_alloc_error(&device, err))?;
                    backing.slots.push(SlotAllocation {
                        ptr: block.ptr,
                        layout,
                        allocation_bytes: block.size,
                        backing: SlotBacking::Vmm(block),
                    });
                }
            }
        }

        let backing = Arc::new(backing);
        let retirements = (0..spec.slots)
            .map(|_| ClaimCell::new(SlotRetirement::default()))
            .collect();
        Ok(Arc::new_cyclic(|me| Self {
            spec,
            backing,
            free,
            free_count: AtomicI64::new(i64::from(spec.slots)),
            retirements,
            reaper: Reaper::new(),
            wake_armed: AtomicBool::new(false),
            doorbell: ClaimCell::new(None),
            me: me.clone(),
        }))
    }

    /// Returns the pool's backing memory mode.
    #[inline]
    pub fn memory_mode(&self) -> CudaSurfaceMemoryMode {
        self.backing.mode
    }

    /// Returns the owning CUDA [`Device`].
    #[inline]
    pub fn device(&self) -> &Arc<Device> {
        &self.backing.device
    }

    /// Returns the validated [`SurfaceLayout`] of `slot`, or `None` if `slot >= capacity()`.
    #[inline]
    pub fn slot_layout(&self, slot: u32) -> Option<SurfaceLayout> {
        self.backing.slots.get(slot as usize).map(|s| s.layout)
    }

    /// Returns the CUDA device pointer of `slot`, or `None` if `slot >= capacity()`.
    #[inline]
    pub fn slot_device_ptr(&self, slot: u32) -> Option<CuDevicePtr> {
        self.backing.slots.get(slot as usize).map(|s| s.ptr)
    }

    /// Returns the allocated device byte size of `slot` (including VMM granularity rounding in
    /// `VmmExportable` mode), or `None` if `slot >= capacity()`.
    #[inline]
    pub fn slot_allocation_bytes(&self, slot: u32) -> Option<u64> {
        self.backing
            .slots
            .get(slot as usize)
            .map(|s| s.allocation_bytes)
    }

    /// Exports an OS shareable handle (POSIX fd on Unix, Win32 NT handle on Windows) for `slot`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `slot >= capacity()`, [`MediaError::DeviceLost`]
    /// if the device is poisoned, [`MediaError::Unsupported`] if the pool was not created with
    /// [`CudaSurfaceMemoryMode::VmmExportable`], or [`MediaError::Memory`] if CUDA export fails.
    pub fn export_shareable_handle(&self, slot: u32) -> Result<ShareableHandle, MediaError> {
        let Some(entry) = self.backing.slots.get(slot as usize) else {
            return Err(MediaError::InvalidConfig(format!(
                "surface slot {slot} out of range for pool of {} slots",
                self.spec.slots
            )));
        };
        if self.backing.is_poisoned() {
            return Err(MediaError::DeviceLost(
                "cannot export shareable handle from a poisoned device".into(),
            ));
        }
        let (Some(vmm), SlotBacking::Vmm(block)) = (&self.backing.vmm, &entry.backing) else {
            return Err(MediaError::Unsupported(
                "export_shareable_handle requires CudaSurfaceMemoryMode::VmmExportable".into(),
            ));
        };
        vmm.export_fd(block)
            .map_err(|err| cuda_alloc_error(&self.backing.device, err))
    }

    /// Attaches an in-flight CUDA lane `marker` to an acquired `slot` so dropping its
    /// [`VideoSurface`] before `marker` retires defers returning `slot` to the free list until
    /// `lanes.reached(marker) || lanes.is_dead()` (or the device is poisoned).
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `slot >= capacity()`, or [`MediaError::Busy`] if
    /// the slot's retirement cell is concurrently claimed.
    pub fn attach_retirement(
        &self,
        slot: u32,
        lanes: Arc<LanePool>,
        marker: Marker,
    ) -> Result<(), MediaError> {
        let Some(cell) = self.retirements.get(slot as usize) else {
            return Err(MediaError::InvalidConfig(format!(
                "surface slot {slot} out of range for pool of {} slots",
                self.spec.slots
            )));
        };
        if lanes.reached(marker) || lanes.is_dead() || self.backing.is_poisoned() {
            return Ok(());
        }
        let Some(mut guard) = cell.try_claim() else {
            return Err(MediaError::Busy);
        };
        guard.record(lanes, marker);
        Ok(())
    }

    /// Reaps any dropped slots whose attached CUDA markers have now retired, returning how many
    /// slots were reclaimed. Never blocks.
    pub fn reap(&self) -> usize {
        if self.reaper.pending() == 0 {
            return 0;
        }
        self.reaper.reap()
    }

    /// Number of dropped slots currently waiting in the deferred retirement queue.
    #[inline]
    pub fn pending_reap(&self) -> usize {
        self.reaper.pending()
    }

    fn fire_doorbell_if_armed(&self) {
        if self.wake_armed.load(Ordering::SeqCst)
            && let Some(guard) = self.doorbell.try_claim()
        {
            let doorbell = guard.clone();
            drop(guard);
            if self.wake_armed.swap(false, Ordering::SeqCst)
                && let Some(doorbell) = doorbell
            {
                doorbell();
            }
        }
    }

    fn return_slot_now(&self, slot: u32) {
        if !self.free.push(slot) {
            return;
        }
        // SeqCst pairs with `arm_wake` (Dekker pattern) so a concurrent arm cannot miss a slot
        // return while exhausted.
        self.free_count.fetch_add(1, Ordering::SeqCst);
        self.fire_doorbell_if_armed();
    }
}

impl SurfacePool for CudaSurfacePool {
    #[inline]
    fn spec(&self) -> SurfacePoolSpec {
        self.spec
    }

    #[inline]
    fn capacity(&self) -> usize {
        self.spec.slots as usize
    }

    #[inline]
    fn available(&self) -> usize {
        if self.reaper.pending() > 0 {
            let _ = self.reaper.reap();
        }
        self.free_count.load(Ordering::Acquire).max(0) as usize
    }

    fn try_acquire(&self) -> Option<VideoSurface> {
        if self.reaper.pending() > 0 {
            let _ = self.reaper.reap();
        }
        let slot = self.free.pop()?;
        self.free_count.fetch_sub(1, Ordering::SeqCst);
        let entry = &self.backing.slots[slot as usize];
        let guard = match self.me.upgrade() {
            Some(pool) => SurfaceGuard::Slot { pool, slot },
            None => SurfaceGuard::None,
        };
        Some(VideoSurface {
            slot,
            layout: entry.layout,
            memory: SurfaceMemory::DevicePtr(entry.ptr),
            guard,
        })
    }

    fn release(&self, slot: u32) {
        let Some(cell) = self.retirements.get(slot as usize) else {
            return;
        };
        let pending = cell.try_claim().map(|mut guard| guard.take());
        match pending {
            Some(retirement)
                if !retirement.is_empty()
                    && !self.backing.is_poisoned()
                    && !retirement.is_ready() =>
            {
                let backing = Arc::clone(&self.backing);
                let item = DeferredSlotReturn {
                    pool: self.me.clone(),
                    slot,
                    _backing: Arc::clone(&self.backing),
                };
                // No KillSwitch: an in-flight GPU surface stays held until its marker retires,
                // the lane pool is declared dead, or the device is poisoned.
                self.reaper
                    .push(move || backing.is_poisoned() || retirement.is_ready(), item);
                // SeqCst fence orders the `reaper.push` ahead of loading `wake_armed` so a
                // concurrent `arm_wake` on a weak memory model cannot miss the deferred slot.
                fence(Ordering::SeqCst);
                // If a caller parked before this mid-flight drop, wake it so it observes
                // `pending_reap() > 0` and polls `reap()` instead of parking indefinitely.
                self.fire_doorbell_if_armed();
            }
            _ => {
                self.return_slot_now(slot);
            }
        }
    }

    fn set_wake_doorbell(
        &self,
        doorbell: Option<WakeDoorbell>,
    ) -> Result<(), Option<WakeDoorbell>> {
        let Some(mut slot) = self.doorbell.try_claim() else {
            return Err(doorbell);
        };
        let installed = doorbell.clone();
        *slot = doorbell;
        slot.release_seq_cst();
        fence(Ordering::SeqCst);
        if (self.free_count.load(Ordering::SeqCst) > 0 || self.reaper.pending() > 0)
            && self.wake_armed.swap(false, Ordering::SeqCst)
            && let Some(cb) = installed
        {
            cb();
        }
        Ok(())
    }

    /// Arms a one-shot wake notification when every slot is actively held by live consumers.
    ///
    /// Returns `false` if a slot is already available OR if any dropped slot is pending marker
    /// retirement in the internal reaper (since no background thread drives `reap()`, callers must
    /// continue polling `reap()` / `advance()` instead of parking indefinitely).
    fn arm_wake(&self) -> bool {
        if self.reaper.pending() > 0 {
            let _ = self.reaper.reap();
        }
        if self.free_count.load(Ordering::SeqCst) > 0 || self.reaper.pending() > 0 {
            return false;
        }
        self.wake_armed.store(true, Ordering::SeqCst);
        // Pairs with the SeqCst fence after `reaper.push` in `release()`.
        fence(Ordering::SeqCst);
        if self.free_count.load(Ordering::SeqCst) > 0 || self.reaper.pending() > 0 {
            self.wake_armed.store(false, Ordering::SeqCst);
            return false;
        }
        true
    }
}

fn allocation_dimensions(spec: SurfacePoolSpec) -> Result<(usize, usize), MediaError> {
    let w = usize::try_from(spec.width).map_err(|_| {
        MediaError::InvalidConfig(format!("surface width {} overflows usize", spec.width))
    })?;
    let h = usize::try_from(spec.height).map_err(|_| {
        MediaError::InvalidConfig(format!("surface height {} overflows usize", spec.height))
    })?;
    let (width_bytes, total_rows) = match spec.pixel_format {
        PixelFormat::Nv12 => {
            let uv_row = w.div_ceil(2).checked_mul(2);
            let rows = h.checked_add(h.div_ceil(2));
            (uv_row.map(|uv| w.max(uv)), rows)
        }
        PixelFormat::Nv16 => {
            let uv_row = w.div_ceil(2).checked_mul(2);
            (uv_row.map(|uv| w.max(uv)), h.checked_mul(2))
        }
        PixelFormat::P010 | PixelFormat::P012 => {
            let y_row = w.checked_mul(2);
            let uv_row = w.div_ceil(2).checked_mul(4);
            let rows = h.checked_add(h.div_ceil(2));
            (y_row.zip(uv_row).map(|(y, uv)| y.max(uv)), rows)
        }
        PixelFormat::P210 => {
            let y_row = w.checked_mul(2);
            let uv_row = w.div_ceil(2).checked_mul(4);
            (y_row.zip(uv_row).map(|(y, uv)| y.max(uv)), h.checked_mul(2))
        }
        PixelFormat::Rgba8 | PixelFormat::Bgra8 | PixelFormat::Rgba10 | PixelFormat::Bgra10 => {
            (w.checked_mul(4), Some(h))
        }
        PixelFormat::Yuv444P8 => (Some(w), h.checked_mul(3)),
        PixelFormat::Yuv444P10 | PixelFormat::Yuv444P12 => (w.checked_mul(2), h.checked_mul(3)),
        PixelFormat::Iyuv => {
            let aligned_w = w.div_ceil(2).checked_mul(2);
            let rows = h.checked_add(h.div_ceil(2));
            (aligned_w, rows)
        }
    };
    let Some(width_bytes) = width_bytes else {
        return Err(MediaError::InvalidConfig(format!(
            "surface row bytes overflow for {}x{} {:?}",
            spec.width, spec.height, spec.pixel_format
        )));
    };
    let Some(total_rows) = total_rows else {
        return Err(MediaError::InvalidConfig(format!(
            "surface total rows overflow for {}x{} {:?}",
            spec.width, spec.height, spec.pixel_format
        )));
    };
    Ok((width_bytes, total_rows))
}

fn cuda_alloc_error(device: &Device, err: CudaError) -> MediaError {
    if is_fault(err.code) {
        device.failure_domain().declare_dead();
        MediaError::DeviceLost(err.to_string())
    } else {
        MediaError::Memory(err.to_string())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/nvdec/surface_pool.rs"]
mod tests;
