//! Lane-native, single-owner NVIDIA hardware [`VideoEncoder`] backed by `libnvidia-encode` /
//! `nvEncodeAPI64.dll` and `euhedral-gpu` CUDA lanes.
//!
//! Spawns no OS threads, takes no hot-path locks, and reuses `euhedral-gpu` lent CUDA streams and
//! markers for input ordering, asynchronous host-to-device staging copies, and non-blocking
//! input-consumption retirement.
//!
//! Thread safety: [`NvencEncoder`] is `Send` and driven by one owner at a time via `&mut self`.
//! Bitstream locking runs concurrently through [`NvencEncoder::locker`] (`Arc<dyn BitstreamLocker>`).

use std::collections::VecDeque;
use std::ffi::c_void;
use std::fmt;
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::Instant;

use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_gpu::cuda::{CudaGpu, CudaQueue, from_cuda, is_fault};
use euhedral_gpu::{Gpu, GpuError, Lane, LaneStream};
use euhedral_graph::{LaneId, LanePool, Marker};
use euhedral_memory::PitchedCopy;
use euhedral_memory::cuda::{CuStream, ExternalSemaphore, Memcpy2D};

use crate::encode::{
    EncodeConfig, EncodeInput, EncodeMeta, EncodeStatus, RateControl, VideoEncoder,
};
use crate::error::MediaError;
use crate::lock_runner::BitstreamLocker;
#[cfg(feature = "nvdec")]
use crate::nvdec::CudaSurfacePool;
use crate::stats::{NvencDriverStats, duration_to_ns};
use crate::surface::SurfaceLayout;
#[cfg(feature = "nvdec")]
use crate::surface::SurfacePool;
use crate::types::Timestamp;

use super::config::{NvencConfig, NvencSurfaceRegistration};
use super::ffi::{
    NV_ENC_ERR_NEED_MORE_INPUT, NV_ENC_INPUT_IMAGE, NV_ENC_INPUT_RESOURCE_TYPE_CUDADEVICEPTR,
    NV_ENC_MAP_INPUT_RESOURCE_VER, NV_ENC_PIC_FLAG_EOS, NV_ENC_PIC_FLAG_FORCEIDR,
    NV_ENC_PIC_PARAMS_VER, NV_ENC_PIC_STRUCT_FRAME, NV_ENC_RECONFIGURE_PARAMS_VER,
    NV_ENC_REGISTER_RESOURCE_VER, NV_ENC_SUCCESS, NvencConfigRaw, NvencInitializeParams, NvencLib,
    NvencMapInputResource, NvencPicParams, NvencReconfigureParams, NvencRegisterResource,
};
use super::session::{
    BitstreamCallSample, NvencBitstreamLocker, NvencSessionInner, apply_rate_control, check_nvenc,
    cuda_error_to_media, gpu_error_to_media,
};

#[cfg(feature = "fake")]
std::thread_local! {
    static FAIL_NEXT_ENCODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LOSE_DEVICE_ON_STAGING_QUERY_AFTER: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    static SIMULATED_DEVICE_LOSS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LOSE_DEVICE_ON_UNMAP_AFTER: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    static FAIL_UNMAP_AFTER: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

struct RegisteredSlot {
    slot: u32,
    device_ptr: u64,
    layout: SurfaceLayout,
    pitch: u32,
    registered: *mut c_void,
    session: Arc<NvencSessionInner>,
}

#[allow(unsafe_code)]
// SAFETY: NVENC registered resource handles belong to `session`'s primary CUDA context and are
// accessed only by the single-owner `NvencEncoder` (or retired to `NvencSessionInner::drop`).
unsafe impl Send for RegisteredSlot {}

impl RegisteredSlot {
    /// Immediately unregisters this resource on the current CUDA context (used during explicit cold
    /// re-registration on the same session so the same device pointers can be registered again).
    fn unregister_now(&mut self) {
        if self.registered.is_null() {
            return;
        }
        let handle = self.registered;
        self.registered = ptr::null_mut();
        if self.session.is_poisoned() {
            return;
        }
        if let Ok(_ctx) = self.session.gpu.device().enter() {
            #[allow(unsafe_code)]
            // SAFETY: `handle` was registered on `self.session.encoder`, prior lane work has been
            // synchronized, and the primary context is current.
            unsafe {
                (self.session.nvenc.fns.unregister_resource)(self.session.encoder, handle);
            }
        }
    }
}

impl Drop for RegisteredSlot {
    fn drop(&mut self) {
        if self.registered.is_null() {
            return;
        }
        let handle = self.registered;
        self.registered = ptr::null_mut();
        // Defer driver unregister until final `NvencSessionInner::drop` so cold encoder drop or
        // reconfigure never races a worker thread inside `nvEncLockBitstream`.
        self.session.retire_registration(handle);
    }
}

#[derive(Clone, Copy, Default)]
struct EncodeCallTimings {
    map_ns: Option<u64>,
    encode_ns: Option<u64>,
    unmap_ns: Option<u64>,
}

/// RAII guard guaranteeing `nvEncUnmapInputResource` runs after `nvEncMapInputResource`.
struct InputUnmapGuard<'a> {
    session: &'a NvencSessionInner,
    mapped: *mut c_void,
    unmap_ns: &'a mut Option<u64>,
    unmapped: bool,
}

impl<'a> InputUnmapGuard<'a> {
    /// Leaves the input mapped; the caller unmaps it later with [`MappedInput::unmap`].
    fn keep(mut self) -> *mut c_void {
        self.unmapped = true;
        self.mapped
    }
}

impl Drop for InputUnmapGuard<'_> {
    fn drop(&mut self) {
        if self.unmapped || self.mapped.is_null() || self.session.is_poisoned() {
            return;
        }
        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `self.mapped` came from `nvEncMapInputResource` on `self.session.encoder` and
        // the primary CUDA context is current.
        unsafe {
            (self.session.nvenc.fns.unmap_input_resource)(self.session.encoder, self.mapped);
        }
        *self.unmap_ns = Some(duration_to_ns(started.elapsed()));
    }
}

/// A mapped input resource the encoder may still read; unmapped once its frame is output.
struct MappedInput(*mut c_void);

#[allow(unsafe_code)]
// SAFETY: the pointer is an opaque NVENC handle, used only under the encoder's `&mut self`
// and on the lane that mapped it.
unsafe impl Send for MappedInput {}

impl MappedInput {
    fn unmap(
        &self,
        session: &NvencSessionInner,
        elapsed_ns: &mut Option<u64>,
    ) -> Result<(), MediaError> {
        if session.is_poisoned() || simulated_device_lost() {
            return Err(device_lost());
        }
        #[cfg(feature = "fake")]
        {
            if let Some(remaining) = LOSE_DEVICE_ON_UNMAP_AFTER.get() {
                LOSE_DEVICE_ON_UNMAP_AFTER.set(remaining.checked_sub(1));
                if remaining == 0 {
                    SIMULATED_DEVICE_LOSS.set(true);
                    return Err(device_lost());
                }
            }
            if let Some(remaining) = FAIL_UNMAP_AFTER.get() {
                FAIL_UNMAP_AFTER.set(remaining.checked_sub(1));
                if remaining == 0 {
                    return Err(MediaError::Driver {
                        call: "nvEncUnmapInputResource",
                        code: super::ffi::NV_ENC_ERR_INVALID_PTR,
                        message: "injected input unmap failure".into(),
                    });
                }
            }
        }
        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: A live mapping of this session, with no outstanding encoder reads and the CUDA context current.
        let status = unsafe { (session.nvenc.fns.unmap_input_resource)(session.encoder, self.0) };
        *elapsed_ns = Some(duration_to_ns(started.elapsed()));
        check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncUnmapInputResource",
            status,
        )
    }
}

fn simulated_device_lost() -> bool {
    #[cfg(feature = "fake")]
    return SIMULATED_DEVICE_LOSS.get();
    #[cfg(not(feature = "fake"))]
    false
}

fn device_lost() -> MediaError {
    MediaError::DeviceLost("NVENC GPU context is poisoned or declared dead".into())
}

/// A submitted input stays mapped until its bitstream is locked.
struct PendingInput {
    tag: Option<u64>,
    pts: Timestamp,
    /// Registered surface slot the input reads, if any.
    surface_slot: Option<u32>,
    marker: Option<Marker>,
    mapped: Option<MappedInput>,
    buffer_index: usize,
    generation: u64,
    staging: Option<usize>,
    output_seen: bool,
}

impl PendingInput {
    fn retire(&mut self, staging_held: &mut [bool]) {
        self.mapped = None;
        if let Some(slot) = self.staging {
            staging_held[slot] = false;
        }
    }
}

/// Lane-native NVIDIA hardware [`VideoEncoder`] backed by `libnvidia-encode` / `nvEncodeAPI64.dll`
/// and `euhedral-gpu` CUDA lanes.
///
/// Spawns no OS threads, takes no hot-path locks, and pairs directly with
/// [`EncodeSession`](crate::EncodeSession) and [`KeyFrameLockRunner`](crate::KeyFrameLockRunner)
/// via [`NvencEncoder::locker`].
///
/// Thread safety: `Send`; driven by one owner at a time via `&mut self`.
pub struct NvencEncoder {
    nvenc: Arc<NvencLib>,
    gpu: Arc<CudaGpu>,
    lanes: Arc<LanePool<CudaQueue>>,
    lanes_query: Arc<LanePool>,
    lane: Arc<CudaQueue>,
    config: NvencConfig,
    encode_config: Option<EncodeConfig>,
    session: Option<Arc<NvencSessionInner>>,
    init_params: Option<Box<NvencInitializeParams>>,
    codec_config: Option<Box<NvencConfigRaw>>,
    locker: Arc<NvencBitstreamLocker>,
    surface_descs: Vec<NvencSurfaceRegistration>,
    registered_slots: Vec<RegisteredSlot>,
    host_staging_markers: Vec<Option<Marker>>,
    host_staging_held: Vec<bool>,
    host_staging_error: Option<MediaError>,
    pending_inputs: VecDeque<PendingInput>,
    eos_pending_cleanup: bool,
    last_lane_marker: Option<Marker>,
    frame_seq: u64,
    driver_stats: NvencDriverStats,
    lock_timings_tx: Producer<BitstreamCallSample, Multi>,
    lock_timings_rx: Consumer<BitstreamCallSample, Single>,
}

#[allow(unsafe_code)]
// SAFETY: `NvencEncoder` has a single owner (`&mut self`); all underlying CUDA/NVENC handles belong
// to `gpu`'s primary context and are entered around every driver call.
unsafe impl Send for NvencEncoder {}

impl fmt::Debug for NvencEncoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NvencEncoder")
            .field("config", &self.config)
            .field("configured", &self.session.is_some())
            .field("registered_surfaces", &self.registered_slots.len())
            .field("pending_inputs", &self.pending_inputs.len())
            .finish_non_exhaustive()
    }
}

impl NvencEncoder {
    /// Injects an unmap failure on this thread after the specified number of driver calls.
    #[cfg(feature = "fake")]
    #[doc(hidden)]
    pub fn fail_unmap_after_for_tests(calls: usize) {
        FAIL_UNMAP_AFTER.set(Some(calls));
    }

    /// Simulates a lost device during retirement after the given number of unmap calls.
    #[cfg(feature = "fake")]
    #[doc(hidden)]
    pub fn lose_device_on_unmap_after_for_tests(calls: usize) {
        LOSE_DEVICE_ON_UNMAP_AFTER.set(Some(calls));
    }

    /// Simulates device loss after querying a staging marker, following the given prior queries.
    #[cfg(feature = "fake")]
    #[doc(hidden)]
    pub fn lose_device_on_staging_query_after_for_tests(queries: usize) {
        LOSE_DEVICE_ON_STAGING_QUERY_AFTER.set(Some(queries));
    }

    /// Clears simulated loss so a test can release the real driver resources safely.
    #[cfg(feature = "fake")]
    #[doc(hidden)]
    pub fn clear_simulated_device_loss_for_tests() {
        SIMULATED_DEVICE_LOSS.set(false);
        LOSE_DEVICE_ON_UNMAP_AFTER.set(None);
        LOSE_DEVICE_ON_STAGING_QUERY_AFTER.set(None);
    }

    /// Injects a picture refusal after mapping on the calling thread.
    #[cfg(feature = "fake")]
    #[doc(hidden)]
    pub fn fail_next_encode_for_tests() {
        FAIL_NEXT_ENCODE.set(true);
    }

    /// Constructs an unconfigured lane-native [`NvencEncoder`] bound to `lane` of `lanes`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `config` is invalid or `lane` is outside `lanes`,
    /// [`MediaError::DeviceLost`] if `gpu` or `lanes` is poisoned/dead, or
    /// [`MediaError::BackendUnavailable`] if `libnvidia-encode` / `nvEncodeAPI64.dll` cannot be
    /// loaded, or [`MediaError::Unsupported`] if the driver API version is older than 13.0.
    pub fn new(
        gpu: Arc<CudaGpu>,
        lanes: Arc<LanePool<CudaQueue>>,
        lane_id: LaneId,
        config: NvencConfig,
    ) -> Result<Self, MediaError> {
        config.validate()?;
        let lane = lanes
            .lane(lane_id)
            .map_err(|err| MediaError::InvalidConfig(err.to_string()))?
            .clone();
        if gpu.poisoned().is_some() || gpu.device().failure_domain().is_dead() || lanes.is_dead() {
            return Err(MediaError::DeviceLost(
                "cannot create NVENC encoder on a poisoned or dead GPU".into(),
            ));
        }
        let nvenc = NvencLib::shared()?;
        let lanes_query = lanes.as_queues();
        let (_, lock_timings_tx, lock_timings_rx) = MpscQueue::with_pool_and_handles(64, 2);

        Ok(Self {
            nvenc,
            gpu,
            lanes,
            lanes_query,
            lane,
            config,
            encode_config: None,
            session: None,
            init_params: None,
            codec_config: None,
            locker: Arc::new(NvencBitstreamLocker::unconfigured()),
            surface_descs: Vec::new(),
            registered_slots: Vec::new(),
            host_staging_markers: Vec::new(),
            host_staging_held: Vec::new(),
            host_staging_error: None,
            pending_inputs: VecDeque::with_capacity(16),
            eos_pending_cleanup: false,
            last_lane_marker: None,
            frame_seq: 0,
            driver_stats: NvencDriverStats::default(),
            lock_timings_tx,
            lock_timings_rx,
        })
    }

    /// Drains any completed `nvEncLockBitstream` and `nvEncUnlockBitstream` timing samples handed
    /// off from [`NvencBitstreamLocker`] and borrows the accumulated NVENC driver call timing
    /// statistics.
    #[inline]
    pub fn driver_stats(&mut self) -> &NvencDriverStats {
        self.drain_lock_timings();
        &self.driver_stats
    }

    /// Drains pending bitstream-lock timing samples, returns a copy of the accumulated NVENC
    /// driver call timing statistics, and resets all counters to zero.
    #[inline]
    pub fn take_driver_stats(&mut self) -> NvencDriverStats {
        self.drain_lock_timings();
        std::mem::take(&mut self.driver_stats)
    }

    /// Discards pending bitstream-lock timing samples and resets all NVENC driver call timing
    /// statistics to zero.
    #[inline]
    pub fn reset_driver_stats(&mut self) {
        self.lock_timings_rx.clear();
        self.driver_stats.reset();
    }

    fn drain_lock_timings(&mut self) {
        let threshold = self.config.slow_driver_call_threshold_ns;
        let stats = &mut self.driver_stats;
        self.lock_timings_rx.drain_all(|sample| {
            stats.lock_bitstream.record(sample.lock_ns, threshold);
            if let Some(unlock_ns) = sample.unlock_ns {
                stats.unlock_bitstream.record(unlock_ns, threshold);
            }
        });
    }

    #[inline]
    fn record_encode_timings(&mut self, timings: EncodeCallTimings) {
        let threshold = self.config.slow_driver_call_threshold_ns;
        if let Some(ns) = timings.map_ns {
            self.driver_stats.map_input.record(ns, threshold);
        }
        if let Some(ns) = timings.encode_ns {
            self.driver_stats.encode.record(ns, threshold);
        }
        if let Some(ns) = timings.unmap_ns {
            self.driver_stats.unmap_input.record(ns, threshold);
        }
    }

    /// Returns the last committed [`EncodeConfig`], if configured.
    #[inline]
    pub fn configured(&self) -> Option<&EncodeConfig> {
        self.encode_config.as_ref()
    }

    /// Returns the number of external GPU surfaces currently registered with the active session.
    #[inline]
    pub fn registered_surface_count(&self) -> usize {
        self.registered_slots.len()
    }

    /// Returns the number of accepted inputs whose consumption has not yet been reported.
    #[inline]
    pub fn pending_input_count(&self) -> usize {
        self.pending_inputs
            .iter()
            .filter(|entry| entry.tag.is_some())
            .count()
    }

    /// Registers external CUDA pitched surfaces for zero-copy
    /// [`EncodeInput::RegisteredSurface`] submissions.
    ///
    /// May be called either before [`configure`](VideoEncoder::configure) (saved and registered
    /// when `configure` opens the session) or after `configure` (registered immediately against the
    /// active session).
    ///
    /// Refusal contract: validates every descriptor and duplicate slot up front before modifying
    /// existing registrations.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] on invalid descriptors, duplicate slot IDs, or
    /// dimension/format mismatch with the active configuration; [`MediaError::Busy`] when removing or
    /// renumbering a registration while the encoder still reads a mapped input from a surface
    /// (retry after the held frames are locked); [`MediaError::DeviceLost`] if the
    /// device is poisoned; or [`MediaError::Driver`] if `nvEncRegisterResource` fails.
    pub fn register_surfaces(
        &mut self,
        surfaces: &[NvencSurfaceRegistration],
    ) -> Result<(), MediaError> {
        let mut validated = Vec::with_capacity(surfaces.len());
        for (i, desc) in surfaces.iter().enumerate() {
            let pitch = desc.validate()?;
            if surfaces[..i].iter().any(|prev| prev.slot == desc.slot) {
                return Err(MediaError::InvalidConfig(format!(
                    "duplicate surface registration slot {}",
                    desc.slot
                )));
            }
            if surfaces[..i]
                .iter()
                .any(|prev| prev.device_ptr == desc.device_ptr)
            {
                return Err(MediaError::InvalidConfig(format!(
                    "duplicate surface registration device_ptr {:#x} for slot {}",
                    desc.device_ptr, desc.slot
                )));
            }
            validated.push((*desc, pitch));
        }

        let Some(session) = self.session.clone() else {
            self.surface_descs = surfaces.to_vec();
            return Ok(());
        };

        self.check_alive()?;
        for (desc, pitch) in &validated {
            if desc.layout.width != session.width
                || desc.layout.height != session.height
                || desc.layout.pixel_format != session.pixel_format
            {
                return Err(MediaError::InvalidConfig(format!(
                    "surface slot {} layout {}x{} {:?} does not match configured NVENC session {}x{} {:?}",
                    desc.slot,
                    desc.layout.width,
                    desc.layout.height,
                    desc.layout.pixel_format,
                    session.width,
                    session.height,
                    session.pixel_format
                )));
            }
            if let Some(existing) = self
                .registered_slots
                .iter()
                .find(|existing| existing.device_ptr == desc.device_ptr)
                && existing.pitch != *pitch
            {
                return Err(MediaError::InvalidConfig(format!(
                    "surface slot {} reuses already-registered device_ptr {:#x} with pitch {pitch} (existing {}); clear registrations with register_surfaces(&[]) first",
                    desc.slot, desc.device_ptr, existing.pitch
                )));
            }
        }

        // Stage all genuinely new device pointers before mutating `self.registered_slots` so any
        // NVENC registration failure leaves existing registrations untouched.
        let changes_existing = self.registered_slots.iter().any(|existing| {
            !validated.iter().any(|(desc, _)| {
                desc.device_ptr == existing.device_ptr && desc.slot == existing.slot
            })
        });
        if changes_existing
            && self
                .pending_inputs
                .iter()
                .any(|entry| entry.mapped.is_some() && entry.surface_slot.is_some())
        {
            // Clears once the held frames are locked and their inputs retire.
            return Err(MediaError::Busy);
        }
        let to_register: Vec<(NvencSurfaceRegistration, u32)> = validated
            .iter()
            .copied()
            .filter(|(desc, _)| {
                !self
                    .registered_slots
                    .iter()
                    .any(|existing| existing.device_ptr == desc.device_ptr)
            })
            .collect();
        let mut staged_new = register_descriptors_on_session(&session, &to_register)?;

        // Commit point: synchronize lane only if any existing registration is being removed.
        let removes_any = self.registered_slots.iter().any(|existing| {
            !validated
                .iter()
                .any(|(desc, _)| desc.device_ptr == existing.device_ptr)
        });
        if removes_any {
            self.sync_lane_if_in_flight()?;
        }

        let mut old_slots = std::mem::take(&mut self.registered_slots);
        let mut final_slots = Vec::with_capacity(validated.len());
        for (desc, _) in &validated {
            if let Some(pos) = old_slots
                .iter()
                .position(|existing| existing.device_ptr == desc.device_ptr)
            {
                let mut reused = old_slots.swap_remove(pos);
                reused.slot = desc.slot;
                reused.layout = desc.layout;
                final_slots.push(reused);
            } else {
                let pos = staged_new
                    .iter()
                    .position(|entry| entry.device_ptr == desc.device_ptr)
                    .expect("newly registered descriptor must exist in staged_new");
                final_slots.push(staged_new.swap_remove(pos));
            }
        }
        for mut removed in old_slots {
            removed.unregister_now();
        }
        self.registered_slots = final_slots;
        self.surface_descs = surfaces.to_vec();
        Ok(())
    }

    /// Convenience helper registering every slot of a [`CudaSurfacePool`] with this encoder.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `pool` belongs to a different CUDA [`Device`](euhedral_memory::cuda::Device)
    /// or its layout does not match the encoder configuration, or any error from
    /// [`register_surfaces`](Self::register_surfaces).
    #[cfg(feature = "nvdec")]
    pub fn register_cuda_surface_pool(&mut self, pool: &CudaSurfacePool) -> Result<(), MediaError> {
        if !Arc::ptr_eq(pool.device(), self.gpu.device()) {
            return Err(MediaError::InvalidConfig(
                "CudaSurfacePool belongs to a different CUDA device than NvencEncoder".into(),
            ));
        }
        let count = pool.capacity();
        let mut descs = Vec::with_capacity(count);
        for slot in 0..count as u32 {
            let device_ptr = pool.slot_device_ptr(slot).ok_or_else(|| {
                MediaError::InvalidConfig(format!(
                    "CudaSurfacePool missing device_ptr for slot {slot}"
                ))
            })?;
            let layout = pool.slot_layout(slot).ok_or_else(|| {
                MediaError::InvalidConfig(format!("CudaSurfacePool missing layout for slot {slot}"))
            })?;
            descs.push(NvencSurfaceRegistration {
                slot,
                device_ptr,
                layout,
            });
        }
        self.register_surfaces(&descs)
    }

    /// Enqueues an asynchronous wait on the encoder's CUDA lane behind `semaphore` reaching `value`.
    ///
    /// Orders subsequent [`submit`](VideoEncoder::submit) calls on this encoder behind an external
    /// timeline semaphore (for example, a Vulkan producer) without blocking the calling thread.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::DeviceLost`] if the GPU is poisoned/dead, [`MediaError::InvalidConfig`]
    /// if `semaphore` belongs to a different CUDA device, or [`MediaError::Driver`]/[`MediaError::Gpu`]
    /// on driver failure.
    pub fn wait_external_semaphore(
        &mut self,
        semaphore: &ExternalSemaphore,
        value: u64,
    ) -> Result<(), MediaError> {
        self.check_alive()?;
        if !Arc::ptr_eq(semaphore.device(), self.gpu.device()) {
            return Err(MediaError::InvalidConfig(
                "ExternalSemaphore belongs to a different CUDA device than NvencEncoder".into(),
            ));
        }
        let mut wait_err: Option<MediaError> = None;
        let gpu = Arc::clone(&self.gpu);
        let res = self.lane.submit(|q| {
            let raw = q.raw_stream().ok_or_else(|| {
                GpuError::Invalid("CUDA lane did not provide a raw stream".into())
            })?;
            #[allow(unsafe_code)]
            // SAFETY: `raw.as_raw()` is a live CUDA stream belonging to `self.gpu.device()`'s
            // primary context, verified above to match `semaphore.device()`.
            if let Err(err) = unsafe { semaphore.wait_async(raw.as_raw(), value) } {
                wait_err = Some(cuda_error_to_media(&gpu, err));
                return Err(GpuError::Invalid("external semaphore wait failed".into()));
            }
            Ok(())
        });
        match res {
            Ok(()) => Ok(()),
            Err(gpu_err) => Err(wait_err.unwrap_or_else(|| gpu_error_to_media(&self.gpu, gpu_err))),
        }
    }

    /// Polls reusable inputs without waiting for GPU work and appends
    /// `(tag, Instant::now())` pairs to `out` for
    /// [`EncodeSession::mark_input_consumed`](crate::EncodeSession::mark_input_consumed).
    ///
    /// While the device is healthy, an input becomes reusable after its bitstream is locked
    /// and its mapping is released. Any recorded CUDA marker must also complete. If NVENC
    /// accepted an input whose marker could not be recorded, successful lock and cleanup
    /// still make it reusable.
    ///
    /// Use [`try_poll_input_consumed`](Self::try_poll_input_consumed) to receive cleanup errors.
    pub fn poll_input_consumed(&mut self, out: &mut Vec<(u64, Instant)>) -> usize {
        self.poll_input_consumed_at(Instant::now(), out)
    }

    /// Same as [`poll_input_consumed`](Self::poll_input_consumed) with a caller-supplied `now`
    /// instant for deterministic pacing.
    pub fn poll_input_consumed_at(&mut self, now: Instant, out: &mut Vec<(u64, Instant)>) -> usize {
        let before = out.len();
        let _ = self.try_poll_input_consumed_at(now, out);
        out.len() - before
    }

    /// Polls input consumption and returns any driver failure encountered during cleanup.
    ///
    /// Successfully released inputs are appended to `out` even when a later release fails.
    /// Returns [`MediaError::DeviceLost`] after device loss, leaving unfinished inputs pending.
    pub fn try_poll_input_consumed(
        &mut self,
        out: &mut Vec<(u64, Instant)>,
    ) -> Result<usize, MediaError> {
        self.try_poll_input_consumed_at(Instant::now(), out)
    }

    /// Checks input cleanup using the caller's clock. A failed unmap remains pending for retry.
    pub fn try_poll_input_consumed_at(
        &mut self,
        now: Instant,
        out: &mut Vec<(u64, Instant)>,
    ) -> Result<usize, MediaError> {
        self.drain_lock_timings();
        let result = self.retire_inputs(false);
        let before = out.len();
        self.pending_inputs.retain(|entry| {
            if entry.mapped.is_some() {
                return true;
            }
            if let Some(tag) = entry.tag {
                out.push((tag, now));
            }
            false
        });
        result.map(|()| out.len() - before)
    }

    fn retire_inputs(&mut self, end_of_stream: bool) -> Result<(), MediaError> {
        self.check_alive()?;
        let Some(session) = &self.session else {
            return Ok(());
        };
        let lanes = &self.lanes;
        let mut ready = self
            .pending_inputs
            .iter_mut()
            .filter(|entry| {
                if session.is_poisoned() || simulated_device_lost() || entry.mapped.is_none() {
                    return false;
                }
                if end_of_stream {
                    return true;
                }
                let locked = entry.output_seen
                    || session
                        .immediate_inputs
                        .get(entry.buffer_index)
                        .is_some_and(|input| {
                            input.locked.load(Ordering::Acquire) >= entry.generation
                        });
                locked && entry.marker.is_none_or(|marker| lanes.reached(marker))
            })
            .peekable();
        let has_ready_input = ready.peek().is_some();
        if session.is_poisoned() || simulated_device_lost() {
            return Err(device_lost());
        }
        if !has_ready_input {
            return self.reap_host_staging();
        }
        let staging_held = &mut self.host_staging_held;
        let threshold = self.config.slow_driver_call_threshold_ns;
        let stats = &mut self.driver_stats.unmap_input;
        let mut unmap_result = Ok(());
        self.lane
            .submit(|_| {
                for entry in ready {
                    let mapped = entry.mapped.as_ref().expect("ready input is still mapped");
                    let mut elapsed_ns = None;
                    unmap_result = mapped.unmap(session, &mut elapsed_ns);
                    if let Some(ns) = elapsed_ns {
                        stats.record(ns, threshold);
                    }
                    if unmap_result.is_err() {
                        break;
                    }
                    entry.retire(staging_held);
                }
                Ok(())
            })
            .map_err(|err| gpu_error_to_media(&self.gpu, err))?;
        unmap_result?;
        self.reap_host_staging()
    }

    #[inline]
    fn is_poisoned(&self) -> bool {
        simulated_device_lost()
            || self.gpu.poisoned().is_some()
            || self.gpu.device().failure_domain().is_dead()
            || self.lanes.is_dead()
    }

    #[inline]
    fn check_alive(&self) -> Result<(), MediaError> {
        if self.is_poisoned() {
            return Err(device_lost());
        }
        Ok(())
    }

    fn reap_host_staging(&mut self) -> Result<(), MediaError> {
        self.check_alive()?;
        for slot in 0..self.host_staging_markers.len() {
            let Some(marker) = self.host_staging_markers[slot] else {
                continue;
            };
            if self.host_staging_held[slot] {
                continue;
            }
            self.check_alive()?;
            let complete = self.lanes.reached(marker);
            #[cfg(feature = "fake")]
            if let Some(remaining) = LOSE_DEVICE_ON_STAGING_QUERY_AFTER.get() {
                LOSE_DEVICE_ON_STAGING_QUERY_AFTER.set(remaining.checked_sub(1));
                if remaining == 0 {
                    SIMULATED_DEVICE_LOSS.set(true);
                }
            }
            self.check_alive()?;
            if complete {
                self.host_staging_markers[slot] = None;
            }
        }
        Ok(())
    }

    fn has_unretired_lane_work(&mut self) -> Result<bool, MediaError> {
        self.reap_host_staging()?;
        if let Some(marker) = self.last_lane_marker {
            self.check_alive()?;
            let complete = self.lanes.reached(marker);
            self.check_alive()?;
            if complete {
                self.last_lane_marker = None;
            }
        }
        Ok(!self.pending_inputs.is_empty()
            || self.host_staging_markers.iter().any(Option::is_some)
            || self.host_staging_held.iter().any(|held| *held)
            || self.last_lane_marker.is_some())
    }

    /// Cold teardown/re-registration backstop: synchronizes `self.lane`'s CUDA stream when input
    /// copies or reads are still in flight on a healthy device.
    fn sync_lane_if_in_flight(&mut self) -> Result<(), MediaError> {
        if !self.has_unretired_lane_work()? {
            return Ok(());
        }
        let gpu = Arc::clone(&self.gpu);
        self.lane
            .submit(|q| {
                let raw = q.raw_stream().ok_or_else(|| {
                    GpuError::Invalid("CUDA lane did not provide a raw stream".into())
                })?;
                #[allow(unsafe_code)]
                // SAFETY: `raw.as_raw()` is a live CUDA stream on the current primary context, called
                // on cold teardown/re-registration while the device is healthy.
                let code = unsafe { (gpu.device().driver.fns.stream_synchronize)(raw.as_raw()) };
                if is_fault(code) {
                    gpu.device().failure_domain().declare_dead();
                }
                gpu.device()
                    .check("cuStreamSynchronize", code)
                    .map_err(from_cuda)
            })
            .map_err(|err| gpu_error_to_media(&self.gpu, err))?;
        for (marker, held) in self
            .host_staging_markers
            .iter_mut()
            .zip(&self.host_staging_held)
        {
            if !*held {
                *marker = None;
            }
        }
        self.last_lane_marker = None;
        Ok(())
    }

    fn retire_pending_inputs(&mut self) {
        if let Some(session) = &self.session {
            session.retire_mappings(
                self.pending_inputs
                    .drain(..)
                    .filter_map(|entry| entry.mapped.map(|mapped| mapped.0)),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn track_input(
        &mut self,
        session: &NvencSessionInner,
        meta: EncodeMeta,
        buffer_index: usize,
        marker: Option<Marker>,
        mapped: MappedInput,
        surface_slot: Option<u32>,
        staging: Option<usize>,
    ) {
        self.frame_seq += 1;
        session.bitstreams[buffer_index]
            .output_pending
            .store(true, Ordering::Release);
        if let Some(input) = session.immediate_inputs.get(buffer_index) {
            input.submitted.store(self.frame_seq, Ordering::Release);
        }
        if let Some(marker) = marker {
            self.last_lane_marker = Some(marker);
        }
        self.pending_inputs.push_back(PendingInput {
            tag: Some(meta.tag),
            pts: meta.pts,
            surface_slot,
            marker,
            mapped: Some(mapped),
            buffer_index,
            generation: self.frame_seq,
            staging,
            output_seen: false,
        });
    }

    fn track_refused_mapping(
        &mut self,
        mapped: MappedInput,
        surface_slot: Option<u32>,
        staging: Option<usize>,
        marker: Option<Marker>,
    ) {
        if let Some(slot) = staging {
            self.host_staging_held[slot] = true;
        }
        self.pending_inputs.push_back(PendingInput {
            tag: None,
            pts: Timestamp(0),
            surface_slot,
            marker,
            mapped: Some(mapped),
            buffer_index: 0,
            generation: 0,
            staging,
            output_seen: true,
        });
    }

    fn encode_mapped_picture(
        session: &NvencSessionInner,
        (registered, pitch): (*mut c_void, u32),
        buffer_index: usize,
        frame_idx: u32,
        meta: EncodeMeta,
        timings: &mut EncodeCallTimings,
        refused_mapping: &mut Option<MappedInput>,
    ) -> Result<(EncodeStatus, MappedInput), MediaError> {
        let mut map = Box::new(NvencMapInputResource {
            version: NV_ENC_MAP_INPUT_RESOURCE_VER,
            registered_resource: registered,
            ..NvencMapInputResource::default()
        });
        let map_started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `registered` came from `nvEncRegisterResource` on `session.encoder`, `map` is
        // versioned, and the primary CUDA context is current.
        let status = unsafe { (session.nvenc.fns.map_input_resource)(session.encoder, &mut *map) };
        timings.map_ns = Some(duration_to_ns(map_started.elapsed()));
        check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncMapInputResource",
            status,
        )?;

        let unmap_guard = InputUnmapGuard {
            session,
            mapped: map.mapped_resource,
            unmap_ns: &mut timings.unmap_ns,
            unmapped: false,
        };

        #[cfg(feature = "fake")]
        let injected_refusal = FAIL_NEXT_ENCODE.replace(false);
        #[cfg(not(feature = "fake"))]
        let injected_refusal = false;

        let mut pic = Box::new(NvencPicParams {
            version: NV_ENC_PIC_PARAMS_VER,
            input_width: session.width,
            input_height: session.height,
            input_pitch: pitch,
            encode_pic_flags: if meta.force_idr {
                NV_ENC_PIC_FLAG_FORCEIDR
            } else {
                0
            },
            frame_idx,
            input_time_stamp: meta.pts.0 as u64,
            input_buffer: map.mapped_resource,
            output_bitstream: session.bitstreams[buffer_index].handle,
            buffer_fmt: session.nvenc_buffer_fmt,
            picture_struct: NV_ENC_PIC_STRUCT_FRAME,
            ..NvencPicParams::default()
        });

        let encode_started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `map.mapped_resource` is mapped and alive until `unmap_guard` runs,
        // `output_bitstream` is a live bitstream buffer of `session`, and context is current.
        let status = unsafe {
            if injected_refusal {
                super::ffi::NV_ENC_ERR_INVALID_PTR
            } else {
                (session.nvenc.fns.encode_picture)(session.encoder, &mut *pic)
            }
        };
        timings.encode_ns = Some(duration_to_ns(encode_started.elapsed()));
        let encode_outcome = if status == NV_ENC_SUCCESS {
            Ok(EncodeStatus::Queued)
        } else if status == NV_ENC_ERR_NEED_MORE_INPUT {
            Ok(EncodeStatus::Busy)
        } else {
            Err(check_nvenc(
                &session.nvenc,
                &session.gpu,
                session.encoder,
                "nvEncEncodePicture",
                status,
            )
            .expect_err("non-success status must return Err"))
        };

        let mapped = MappedInput(unmap_guard.keep());
        let refusal = match encode_outcome {
            Ok(status) => return Ok((status, mapped)),
            Err(err) => err,
        };
        match mapped.unmap(session, &mut timings.unmap_ns) {
            Ok(()) => Err(refusal),
            Err(cleanup) => {
                *refused_mapping = Some(mapped);
                let message =
                    format!("picture refused: {refusal}. Input cleanup failed: {cleanup}");
                if matches!(refusal, MediaError::DeviceLost(_))
                    || matches!(cleanup, MediaError::DeviceLost(_))
                {
                    Err(MediaError::DeviceLost(message))
                } else {
                    let code = match cleanup {
                        MediaError::Driver { code, .. } => code,
                        _ => super::ffi::NV_ENC_ERR_GENERIC,
                    };
                    Err(MediaError::Driver {
                        call: "nvEncUnmapInputResource",
                        code,
                        message,
                    })
                }
            }
        }
    }
}

impl VideoEncoder for NvencEncoder {
    fn configure(&mut self, config: &EncodeConfig) -> Result<Vec<u8>, MediaError> {
        self.drain_lock_timings();
        // Stage the entire new session before touching existing state so any failure preserves a
        // prior working encoder session untouched.
        let opened = NvencSessionInner::open(
            Arc::clone(&self.nvenc),
            Arc::clone(&self.gpu),
            Arc::clone(&self.lanes_query),
            Arc::clone(&self.lane),
            self.config,
            config,
            self.lock_timings_tx.clone(),
        )?;

        let descs_match = !self.surface_descs.is_empty()
            && self.surface_descs.iter().all(|d| {
                d.layout.width == config.width
                    && d.layout.height == config.height
                    && d.layout.pixel_format == config.pixel_format
            });
        let staged_slots = if descs_match {
            let mut pairs = Vec::with_capacity(self.surface_descs.len());
            for desc in &self.surface_descs {
                pairs.push((*desc, desc.validate()?));
            }
            register_descriptors_on_session(&opened.inner, &pairs)?
        } else {
            Vec::new()
        };

        // Commit point: finalize input reads by the old session before swapping its registrations.
        if !self.eos_pending_cleanup
            && self
                .pending_inputs
                .iter()
                .any(|entry| entry.mapped.is_some())
        {
            self.send_eos()?;
            self.eos_pending_cleanup = true;
        }
        self.sync_lane_if_in_flight()?;
        self.retire_pending_inputs();
        if !descs_match {
            self.surface_descs.clear();
        }
        self.registered_slots = staged_slots;
        let staging_count = opened.inner.host_staging.len();
        self.locker = Arc::new(NvencBitstreamLocker::with_session(Arc::clone(
            &opened.inner,
        )));
        self.session = Some(opened.inner);
        self.init_params = Some(opened.init_params);
        self.codec_config = Some(opened.codec_config);
        self.encode_config = Some(config.clone());
        self.host_staging_markers = vec![None; staging_count];
        self.host_staging_held = vec![false; staging_count];
        self.host_staging_error = None;
        self.pending_inputs.clear();
        self.eos_pending_cleanup = false;
        self.frame_seq = 0;

        Ok(opened.headers)
    }

    #[inline]
    fn bitstream_buffer_count(&self) -> usize {
        self.session.as_ref().map_or(0, |s| s.bitstreams.len())
    }

    #[inline]
    fn locker(&self) -> Arc<dyn BitstreamLocker> {
        Arc::clone(&self.locker) as Arc<dyn BitstreamLocker>
    }

    fn submit(
        &mut self,
        input: EncodeInput,
        meta: EncodeMeta,
        buffer_index: usize,
    ) -> Result<EncodeStatus, (EncodeInput, MediaError)> {
        self.drain_lock_timings();
        let Some(session) = self.session.clone() else {
            return Err((
                input,
                MediaError::InvalidConfig("NVENC encoder is not configured".into()),
            ));
        };
        if let Err(err) = self.check_alive() {
            return Err((input, err));
        }
        if self.eos_pending_cleanup {
            return Err((input, MediaError::EndOfStream));
        }
        let Some(buffer) = session.bitstreams.get(buffer_index) else {
            return Err((
                input,
                MediaError::InvalidConfig(format!(
                    "NVENC bitstream buffer index {buffer_index} out of range for {} buffers",
                    session.bitstreams.len()
                )),
            ));
        };
        let _use_claim = match buffer.try_use(buffer_index) {
            Ok(claim) => claim,
            Err(error) => return Err((input, error)),
        };

        if let Some(input_state) = session.immediate_inputs.get(buffer_index)
            && input_state.locked.load(Ordering::Acquire)
                != input_state.submitted.load(Ordering::Relaxed)
        {
            return Err((input, MediaError::Busy));
        }

        if !session.immediate_inputs.is_empty()
            && let Err(err) = self.retire_inputs(false)
        {
            return Err((input, err));
        }

        match &input {
            EncodeInput::RegisteredSurface { slot, wait_marker } => {
                let slot = *slot;
                let wait_marker = *wait_marker;
                let Some(reg) = self.registered_slots.iter().find(|r| r.slot == slot) else {
                    return Err((
                        input,
                        MediaError::InvalidConfig(format!(
                            "surface slot {slot} is not registered with NVENC encoder"
                        )),
                    ));
                };
                debug_assert_eq!(reg.layout.width, session.width);
                debug_assert_eq!(reg.layout.height, session.height);
                debug_assert_eq!(reg.layout.pixel_format, session.pixel_format);
                if self
                    .pending_inputs
                    .iter()
                    .any(|e| e.mapped.is_some() && e.surface_slot == Some(slot))
                {
                    // The encoder still reads this surface until its frame is output.
                    return Err((input, MediaError::Busy));
                }

                let registered_handle = reg.registered;
                let pitch = reg.pitch;
                let frame_idx = self.frame_seq as u32;
                let waits = wait_marker.as_slice();
                let mut nvenc_err: Option<MediaError> = None;
                let mut call_timings = EncodeCallTimings::default();

                let mut accepted = None;
                let mut refused_mapping = None;
                let submitted = self.lane.submit_marked_after(waits, |q| {
                    let raw = q.raw_stream().ok_or_else(|| {
                        GpuError::Invalid("CUDA lane did not provide a raw stream".into())
                    })?;
                    debug_assert_eq!(raw.as_raw(), *session.lane_stream);
                    match Self::encode_mapped_picture(
                        &session,
                        (registered_handle, pitch),
                        buffer_index,
                        frame_idx,
                        meta,
                        &mut call_timings,
                        &mut refused_mapping,
                    ) {
                        Ok(done) => {
                            accepted = Some(done);
                            Ok(())
                        }
                        Err(err) => {
                            nvenc_err = Some(err);
                            Err(GpuError::Invalid("NVENC encode failed".into()))
                        }
                    }
                });
                self.record_encode_timings(call_timings);
                if let Some(mapped) = refused_mapping {
                    self.track_refused_mapping(mapped, Some(slot), None, None);
                }

                let marker = match submitted {
                    Ok(((), marker)) => Some(marker),
                    Err(gpu_err) if accepted.is_none() => {
                        let err =
                            nvenc_err.unwrap_or_else(|| gpu_error_to_media(&self.gpu, gpu_err));
                        return Err((input, err));
                    }
                    Err(_) => None,
                };
                let (status, mapped) = accepted.expect("NVENC accepted the picture");
                self.track_input(
                    &session,
                    meta,
                    buffer_index,
                    marker,
                    mapped,
                    Some(slot),
                    None,
                );
                Ok(status)
            }
            EncodeInput::Host {
                width,
                height,
                stride,
                pixel_format,
                data,
            } => {
                if let Some(err) = &self.host_staging_error {
                    return Err((input, err.clone()));
                }

                let (w, h, s, pf, data_len) = (*width, *height, *stride, *pixel_format, data.len());
                if session.host_staging.is_empty() {
                    return Err((
                        input,
                        MediaError::Unsupported(
                            "NVENC host staging is disabled (host_staging_slots == 0)".into(),
                        ),
                    ));
                }
                if w != session.width || h != session.height || pf != session.pixel_format {
                    return Err((
                        input,
                        MediaError::InvalidConfig(format!(
                            "host input {w}x{h} {pf:?} does not match configured NVENC session {}x{} {:?}",
                            session.width, session.height, session.pixel_format
                        )),
                    ));
                }
                let host_layout = match SurfaceLayout::with_pitch(w, h, pf, u64::from(s)) {
                    Ok(layout) => layout,
                    Err(err) => return Err((input, err)),
                };
                let required_bytes = match usize::try_from(host_layout.pitched.total_bytes()) {
                    Ok(bytes) => bytes,
                    Err(_) => {
                        return Err((
                            input,
                            MediaError::InvalidConfig(format!(
                                "host input byte size {} overflows usize",
                                host_layout.pitched.total_bytes()
                            )),
                        ));
                    }
                };
                if data_len < required_bytes {
                    return Err((
                        input,
                        MediaError::InvalidConfig(format!(
                            "host input buffer length {data_len} is smaller than required {required_bytes} bytes for {w}x{h} {pf:?} stride {s}"
                        )),
                    ));
                }

                if let Err(err) = self.reap_host_staging() {
                    return Err((input, err));
                }
                let Some(staging_idx) = self
                    .host_staging_markers
                    .iter()
                    .zip(&self.host_staging_held)
                    .position(|(marker, held)| marker.is_none() && !held)
                else {
                    return Err((input, MediaError::Busy));
                };

                let staging_slot = &session.host_staging[staging_idx];
                copy_host_planes_to_pinned(data.as_slice(), &host_layout, staging_slot);

                let frame_idx = self.frame_seq as u32;
                let mut nvenc_err: Option<MediaError> = None;
                let mut call_timings = EncodeCallTimings::default();

                let mut accepted = None;
                let mut refused_mapping = None;
                let mut any_copy_enqueued = false;
                let submitted = self.lane.submit_marked_after(&[], |q| {
                    let raw = q.raw_stream().ok_or_else(|| {
                        GpuError::Invalid("CUDA lane did not provide a raw stream".into())
                    })?;
                    let stream: CuStream = raw.as_raw();
                    debug_assert_eq!(stream, *session.lane_stream);

                    if let Err(err) = copy_pinned_to_staging_device(
                        &session,
                        staging_slot,
                        stream,
                        &mut any_copy_enqueued,
                    ) {
                        if any_copy_enqueued {
                            // Keep the marker so this staging slot cannot be overwritten while the
                            // earlier plane's async copy is still in flight.
                            return Ok(Err(err));
                        }
                        nvenc_err = Some(err);
                        return Err(GpuError::Invalid("host staging memcpy2d failed".into()));
                    }

                    match Self::encode_mapped_picture(
                        &session,
                        (staging_slot.registered, staging_slot.pitch),
                        buffer_index,
                        frame_idx,
                        meta,
                        &mut call_timings,
                        &mut refused_mapping,
                    ) {
                        Ok(done) => {
                            accepted = Some(done);
                            Ok(Ok(()))
                        }
                        Err(err) => {
                            if any_copy_enqueued && !matches!(err, MediaError::DeviceLost(_)) {
                                if refused_mapping.is_some() {
                                    nvenc_err = Some(err.clone());
                                }
                                return Ok(Err(err));
                            }
                            nvenc_err = Some(err);
                            Err(GpuError::Invalid("NVENC encode failed".into()))
                        }
                    }
                });
                self.record_encode_timings(call_timings);

                if let Some((status, mapped)) = accepted {
                    let marker = submitted.ok().map(|(_, marker)| marker);
                    self.host_staging_markers[staging_idx] = marker;
                    self.host_staging_held[staging_idx] = true;
                    self.track_input(
                        &session,
                        meta,
                        buffer_index,
                        marker,
                        mapped,
                        None,
                        Some(staging_idx),
                    );
                    return Ok(status);
                }
                match submitted {
                    Ok((result, marker)) => {
                        self.host_staging_markers[staging_idx] = Some(marker);
                        self.last_lane_marker = Some(marker);
                        if let Some(mapped) = refused_mapping {
                            self.track_refused_mapping(
                                mapped,
                                None,
                                Some(staging_idx),
                                Some(marker),
                            );
                        }
                        Err((input, result.expect_err("NVENC refused the picture")))
                    }
                    Err(gpu_err) => {
                        if let Some(mapped) = refused_mapping {
                            // The unmarked staging copy remains held separately until reset.
                            self.track_refused_mapping(mapped, None, None, None);
                        }
                        let err =
                            nvenc_err.unwrap_or_else(|| gpu_error_to_media(&self.gpu, gpu_err));
                        if any_copy_enqueued {
                            self.host_staging_held[staging_idx] = true;
                            self.host_staging_error = Some(err.clone());
                        }
                        Err((input, err))
                    }
                }
            }
        }
    }

    fn reconfigure_bitrate(&mut self, rate_control: RateControl) -> Result<(), MediaError> {
        self.drain_lock_timings();
        rate_control.validate()?;
        self.check_alive()?;
        let (Some(session), Some(init), Some(codec_cfg), Some(enc_cfg)) = (
            self.session.as_ref(),
            self.init_params.as_ref(),
            self.codec_config.as_ref(),
            self.encode_config.as_ref(),
        ) else {
            return Err(MediaError::InvalidConfig(
                "NVENC encoder is not configured".into(),
            ));
        };

        let _ctx = self
            .gpu
            .device()
            .enter()
            .map_err(|err| cuda_error_to_media(&self.gpu, err))?;

        let mut next_codec_cfg = Box::new(**codec_cfg);
        apply_rate_control(
            &mut next_codec_cfg.rc_params,
            enc_cfg.codec,
            rate_control,
            enc_cfg.vbv_seconds,
            enc_cfg.multipass,
        );
        let mut next_init = Box::new(**init);
        next_init.encode_config = &mut *next_codec_cfg;

        let mut reconf = Box::new(NvencReconfigureParams {
            version: NV_ENC_RECONFIGURE_PARAMS_VER,
            reserved: 0,
            re_init_encode_params: *next_init,
            flags: 0,
            reserved2: 0,
        });
        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `session.encoder` is live, `reconf` is versioned, `encode_config` points to
        // `next_codec_cfg`, and the primary CUDA context is current.
        let status =
            unsafe { (session.nvenc.fns.reconfigure_encoder)(session.encoder, &mut *reconf) };
        let elapsed = started.elapsed();
        let check_res = check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncReconfigureEncoder",
            status,
        );
        self.driver_stats
            .reconfigure
            .record_duration(elapsed, self.config.slow_driver_call_threshold_ns);
        check_res?;

        next_init.encode_config = ptr::null_mut();
        self.init_params = Some(next_init);
        self.codec_config = Some(next_codec_cfg);
        if let Some(cfg) = self.encode_config.as_mut() {
            cfg.rate_control = rate_control;
        }
        Ok(())
    }

    fn drain(&mut self) -> Result<(), MediaError> {
        self.send_eos()
    }

    fn flush(&mut self) -> Result<(), MediaError> {
        if !self.eos_pending_cleanup {
            self.send_eos()?;
            self.eos_pending_cleanup = true;
        }
        self.sync_lane_if_in_flight()?;
        self.retire_inputs(true)?;
        self.pending_inputs.clear();
        self.host_staging_held.fill(false);
        self.host_staging_error = None;
        self.host_staging_markers.fill(None);
        if let Some(session) = &self.session {
            for input in &session.immediate_inputs {
                let submitted = input.submitted.load(Ordering::Relaxed);
                input.locked.store(submitted, Ordering::Release);
            }
        }
        self.eos_pending_cleanup = false;
        Ok(())
    }

    fn frame_locked(&mut self, pts: Timestamp) {
        if let Some(entry) = self
            .pending_inputs
            .iter_mut()
            .find(|e| e.pts == pts && !e.output_seen)
        {
            entry.output_seen = true;
        }
    }
}

impl NvencEncoder {
    /// Sends end of stream, which makes the encoder output every frame it holds.
    fn send_eos(&mut self) -> Result<(), MediaError> {
        self.drain_lock_timings();
        self.reap_host_staging()?;
        let Some(session) = self.session.clone() else {
            return Ok(());
        };
        if self.is_poisoned() {
            return Err(device_lost());
        }
        let mut eos_encode_ns: Option<u64> = None;
        let mut eos_result = Ok(());
        self.lane
            .submit(|q| {
                let raw = q.raw_stream().ok_or_else(|| {
                    GpuError::Invalid("CUDA lane did not provide a raw stream".into())
                })?;
                debug_assert_eq!(raw.as_raw(), *session.lane_stream);
                let mut eos = Box::new(NvencPicParams {
                    version: NV_ENC_PIC_PARAMS_VER,
                    encode_pic_flags: NV_ENC_PIC_FLAG_EOS,
                    ..NvencPicParams::default()
                });
                let started = Instant::now();
                #[allow(unsafe_code)]
                // SAFETY: `session.encoder` is live and healthy under `SubmitGate`; EOS picture carries
                // no input/output.
                let status =
                    unsafe { (session.nvenc.fns.encode_picture)(session.encoder, &mut *eos) };
                eos_encode_ns = Some(duration_to_ns(started.elapsed()));
                eos_result = check_nvenc(
                    &session.nvenc,
                    &session.gpu,
                    session.encoder,
                    "nvEncEncodePicture (EOS)",
                    status,
                );
                Ok(())
            })
            .map_err(|err| gpu_error_to_media(&self.gpu, err))?;
        if let Some(ns) = eos_encode_ns {
            self.driver_stats
                .encode
                .record(ns, self.config.slow_driver_call_threshold_ns);
        }
        eos_result
    }
}

impl Drop for NvencEncoder {
    fn drop(&mut self) {
        if !self.eos_pending_cleanup
            && self
                .pending_inputs
                .iter()
                .any(|entry| entry.mapped.is_some())
        {
            let _ = self.send_eos();
        }
        let _ = self.sync_lane_if_in_flight();
        self.retire_pending_inputs();
        self.registered_slots.clear();
        self.session = None;
    }
}

fn register_descriptors_on_session(
    session: &Arc<NvencSessionInner>,
    descs: &[(NvencSurfaceRegistration, u32)],
) -> Result<Vec<RegisteredSlot>, MediaError> {
    let _ctx = session
        .gpu
        .device()
        .enter()
        .map_err(|err| cuda_error_to_media(&session.gpu, err))?;

    let mut slots: Vec<RegisteredSlot> = Vec::with_capacity(descs.len());
    for &(desc, pitch) in descs {
        let mut reg = Box::new(NvencRegisterResource {
            version: NV_ENC_REGISTER_RESOURCE_VER,
            resource_type: NV_ENC_INPUT_RESOURCE_TYPE_CUDADEVICEPTR,
            width: desc.layout.width,
            height: desc.layout.height,
            pitch,
            resource_to_register: desc.device_ptr as *mut c_void,
            buffer_format: session.nvenc_buffer_fmt,
            buffer_usage: NV_ENC_INPUT_IMAGE,
            ..NvencRegisterResource::default()
        });
        #[allow(unsafe_code)]
        // SAFETY: `desc.device_ptr` is a caller-owned CUDA device pointer covering the validated
        // `desc.layout`, `reg` is versioned, and the primary context is current.
        let status = unsafe { (session.nvenc.fns.register_resource)(session.encoder, &mut *reg) };
        if let Err(err) = check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncRegisterResource",
            status,
        ) {
            for mut partial in slots {
                partial.unregister_now();
            }
            return Err(err);
        }
        slots.push(RegisteredSlot {
            slot: desc.slot,
            device_ptr: desc.device_ptr,
            layout: desc.layout,
            pitch,
            registered: reg.registered_resource,
            session: Arc::clone(session),
        });
    }
    Ok(slots)
}

fn copy_host_planes_to_pinned(
    src: &[u8],
    src_layout: &SurfaceLayout,
    dst_slot: &super::session::HostStagingSlot,
) {
    let base_ptr = dst_slot.pinned.addr as *mut u8;
    for (plane_idx, plane) in src_layout.pitched.planes().iter().enumerate() {
        let src_offset = plane.offset() as usize;
        let src_pitch = plane.pitch() as usize;
        let row_bytes = plane.row_bytes() as usize;
        let rows = plane.rows() as usize;
        let dst_offset = dst_slot.plane_pinned_offsets[plane_idx];
        let plane_tight_bytes = row_bytes * rows;

        #[allow(unsafe_code)]
        // SAFETY: `dst_slot` was selected only after its retirement marker completed, `&mut self`
        // serializes host writes, and `dst_slot.pinned.bytes >= dst_offset + plane_tight_bytes`.
        let dst_slice =
            unsafe { std::slice::from_raw_parts_mut(base_ptr.add(dst_offset), plane_tight_bytes) };

        if src_pitch == row_bytes {
            dst_slice.copy_from_slice(&src[src_offset..src_offset + plane_tight_bytes]);
        } else {
            for row in 0..rows {
                let s = src_offset + row * src_pitch;
                let d = row * row_bytes;
                dst_slice[d..d + row_bytes].copy_from_slice(&src[s..s + row_bytes]);
            }
        }
    }
}

fn copy_pinned_to_staging_device(
    session: &NvencSessionInner,
    slot: &super::session::HostStagingSlot,
    stream: CuStream,
    any_enqueued: &mut bool,
) -> Result<(), MediaError> {
    let device = session.gpu.device();
    let dst_base = slot.device.ptr();
    for (idx, dst_plane) in slot.layout.pitched.planes()[..slot.plane_count]
        .iter()
        .enumerate()
    {
        let src_addr = slot.pinned.addr + slot.plane_pinned_offsets[idx] as u64;
        let copy = PitchedCopy {
            src: src_addr,
            src_pitch: dst_plane.row_bytes(),
            dst: dst_base + dst_plane.offset(),
            dst_pitch: dst_plane.pitch(),
            row_bytes: dst_plane.row_bytes(),
            rows: dst_plane.rows(),
        };
        let desc = Memcpy2D::pitched(false, true, &copy);
        #[allow(unsafe_code)]
        // SAFETY: `src_addr` points into the live pinned staging buffer, `dst` points into the
        // live `PitchedAllocation`, and `stream` belongs to `device`'s current primary context.
        let code = unsafe { (device.driver.fns.memcpy_2d_async)(&desc, stream) };
        if let Err(err) = device.driver.check("cuMemcpy2DAsync_v2", code) {
            return Err(cuda_error_to_media(&session.gpu, err));
        }
        *any_enqueued = true;
    }
    Ok(())
}
