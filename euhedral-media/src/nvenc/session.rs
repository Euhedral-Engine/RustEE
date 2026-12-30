//! Shared NVENC session handle and thread-safe [`NvencBitstreamLocker`].
//!
//! Keeps the underlying NVENC session, bitstream buffers, and bound `euhedral-gpu` CUDA stream
//! alive until both [`NvencEncoder`](super::NvencEncoder) and every in-flight
//! [`NvencBitstreamLocker`] finish.
//!
//! Thread safety: [`NvencBitstreamLocker`] is `Send + Sync + 'static`.

use std::ffi::{c_int, c_void};
use std::fmt;
use std::mem::ManuallyDrop;
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering};
use std::time::Instant;

use euhedral_data_structures::queues::{Multi, Producer};
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard, HotScope, LifecycleMutex};
use euhedral_gpu::cuda::{CudaGpu, CudaQueue, is_fault};
use euhedral_gpu::{Gpu, Lane, LaneStream};
use euhedral_graph::LanePool;
use euhedral_memory::LocationId;
use euhedral_memory::backend::{Backend, Block};
use euhedral_memory::cuda::{CuStream, CudaError, PinnedHost, PitchedAllocation};

use crate::encode::{EncodeConfig, EncodePreset, EncodeTuning, MultiPassMode, RateControl};
use crate::error::MediaError;
use crate::lock_runner::{BitstreamLocker, FailedLockDisposition, LockedFrame};
use crate::stats::duration_to_ns;
use crate::surface::SurfaceLayout;
use crate::types::{PixelFormat, Timestamp, VideoCodec};

use super::config::NvencConfig;
use super::ffi::{
    NV_ENC_AV1_PROFILE_MAIN_GUID, NV_ENC_BIT_DEPTH_8, NV_ENC_BIT_DEPTH_10,
    NV_ENC_BUFFER_FORMAT_NV12, NV_ENC_CAPS_NUM_MAX_BFRAMES, NV_ENC_CAPS_SUPPORT_LOOKAHEAD,
    NV_ENC_CAPS_SUPPORT_YUV422_ENCODE, NV_ENC_CONFIG_VER, NV_ENC_CREATE_BITSTREAM_BUFFER_VER,
    NV_ENC_DEVICE_TYPE_CUDA, NV_ENC_ERR_DEVICE_NOT_EXIST, NV_ENC_ERR_ENCODER_BUSY,
    NV_ENC_ERR_INVALID_PTR, NV_ENC_ERR_LOCK_BUSY, NV_ENC_ERR_OUT_OF_MEMORY,
    NV_ENC_ERR_UNIMPLEMENTED, NV_ENC_ERR_UNSUPPORTED_DEVICE, NV_ENC_ERR_UNSUPPORTED_PARAM,
    NV_ENC_H264_PROFILE_HIGH_422_GUID, NV_ENC_H264_PROFILE_HIGH_444_GUID,
    NV_ENC_H264_PROFILE_HIGH_GUID, NV_ENC_HEVC_PROFILE_FREXT_GUID, NV_ENC_HEVC_PROFILE_MAIN_GUID,
    NV_ENC_HEVC_PROFILE_MAIN10_GUID, NV_ENC_INITIALIZE_PARAMS_VER, NV_ENC_INPUT_IMAGE,
    NV_ENC_INPUT_RESOURCE_TYPE_CUDADEVICEPTR, NV_ENC_LOCK_BITSTREAM_VER,
    NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS_VER, NV_ENC_PARAMS_FRAME_FIELD_MODE_FRAME,
    NV_ENC_PARAMS_RC_CBR, NV_ENC_PARAMS_RC_CONSTQP, NV_ENC_PARAMS_RC_VBR, NV_ENC_PIC_FLAG_EOS,
    NV_ENC_PIC_PARAMS_VER, NV_ENC_PIC_TYPE_IDR, NV_ENC_PRESET_CONFIG_VER, NV_ENC_RC_PARAMS_VER,
    NV_ENC_REGISTER_RESOURCE_VER, NV_ENC_SEQUENCE_PARAM_PAYLOAD_VER, NV_ENC_SUCCESS,
    NV_ENC_VUI_VIDEO_FORMAT_UNSPECIFIED, NVENC_INFINITE_GOPLENGTH, NVENCAPI_VERSION,
    NvencCapsParam, NvencConfigRaw, NvencCreateBitstreamBuffer, NvencGuid, NvencInitializeParams,
    NvencLib, NvencLockBitstream, NvencOpenEncodeSessionExParams, NvencPicParams,
    NvencPresetConfig, NvencQp, NvencRcParams, NvencRegisterResource, NvencSequenceParamPayload,
    NvencStatus, NvencVuiParameters, is_nvenc_device_fault, multipass_to_nvenc, preset_to_guid,
    split_frame_to_nvenc, status_name, tuning_to_nvenc, validate_codec_pixel_format,
};

const SEQUENCE_PARAM_BUFFER_BYTES: usize = 4096;

/// Opens a session on the GPU whose CUDA context is current.
fn open_encoder(nvenc: &NvencLib, gpu: &CudaGpu) -> Result<*mut c_void, MediaError> {
    let mut open_params = Box::new(NvencOpenEncodeSessionExParams {
        version: NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS_VER,
        device_type: NV_ENC_DEVICE_TYPE_CUDA,
        device: gpu.device().ctx,
        api_version: NVENCAPI_VERSION,
        ..NvencOpenEncodeSessionExParams::default()
    });
    let mut encoder: *mut c_void = ptr::null_mut();
    #[allow(unsafe_code)]
    // SAFETY: `open_params` is versioned, `gpu.device().ctx` is the retained primary context,
    // and the context is current.
    let status = unsafe { (nvenc.fns.open_encode_session_ex)(&mut *open_params, &mut encoder) };
    check_nvenc(
        nvenc,
        gpu,
        ptr::null_mut(),
        "nvEncOpenEncodeSessionEx",
        status,
    )?;
    if encoder.is_null() {
        return Err(MediaError::Driver {
            call: "nvEncOpenEncodeSessionEx",
            code: NV_ENC_ERR_INVALID_PTR,
            message: "driver returned null encoder handle".into(),
        });
    }

    Ok(encoder)
}

fn encoder_preset(
    nvenc: &NvencLib,
    gpu: &CudaGpu,
    encoder: *mut c_void,
    codec_guid: NvencGuid,
    preset_guid: NvencGuid,
    tuning: u32,
) -> Result<Box<NvencConfigRaw>, MediaError> {
    let mut preset_config = Box::new(NvencPresetConfig {
        version: NV_ENC_PRESET_CONFIG_VER,
        preset_cfg: NvencConfigRaw {
            version: NV_ENC_CONFIG_VER,
            ..NvencConfigRaw::default()
        },
        ..NvencPresetConfig::default()
    });
    #[allow(unsafe_code)]
    // SAFETY: `encoder` is live, `preset_config` is versioned, and context is current.
    let status = unsafe {
        (nvenc.fns.get_encode_preset_config_ex)(
            encoder,
            codec_guid,
            preset_guid,
            tuning,
            &mut *preset_config,
        )
    };
    check_nvenc(nvenc, gpu, encoder, "nvEncGetEncodePresetConfigEx", status)?;

    let mut config = Box::new(preset_config.preset_cfg);
    config.version = NV_ENC_CONFIG_VER;
    Ok(config)
}

struct KeepaliveSession {
    encoder: *mut c_void,
    nvenc: Arc<NvencLib>,
    gpu: Arc<CudaGpu>,
}

#[allow(unsafe_code)]
// SAFETY: The keepalive handle is idle, its lifecycle is serialized, and its original CUDA
// context is entered on the thread opening or destroying it.
unsafe impl Send for KeepaliveSession {}

impl KeepaliveSession {
    fn open(
        nvenc: &Arc<NvencLib>,
        gpu: &Arc<CudaGpu>,
        codec: VideoCodec,
    ) -> Result<Self, MediaError> {
        let (encode_guid, _) = validate_codec_pixel_format(codec, PixelFormat::Nv12)?;
        let session = Self {
            encoder: open_encoder(nvenc, gpu)?,
            nvenc: Arc::clone(nvenc),
            gpu: Arc::clone(gpu),
        };
        let preset_guid = preset_to_guid(EncodePreset::P1);
        let tuning = tuning_to_nvenc(EncodeTuning::LowLatency);
        // The AV1 driver reads the codec configuration during initialization.
        let mut codec_config = encoder_preset(
            nvenc,
            gpu,
            session.encoder,
            encode_guid,
            preset_guid,
            tuning,
        )?;
        let mut params = Box::new(NvencInitializeParams {
            version: NV_ENC_INITIALIZE_PARAMS_VER,
            encode_guid,
            preset_guid,
            encode_width: 256,
            encode_height: 256,
            dar_width: 256,
            dar_height: 256,
            frame_rate_num: 30,
            frame_rate_den: 1,
            enable_ptd: 1,
            max_encode_width: 256,
            max_encode_height: 256,
            tuning_info: tuning,
            encode_config: &mut *codec_config,
            buffer_format: NV_ENC_BUFFER_FORMAT_NV12,
            ..NvencInitializeParams::default()
        });
        #[allow(unsafe_code)]
        // SAFETY: The session is live, params is versioned, and its CUDA context is current.
        let status = unsafe { (nvenc.fns.initialize_encoder)(session.encoder, &mut *params) };
        check_nvenc(
            nvenc,
            gpu,
            session.encoder,
            "nvEncInitializeEncoder",
            status,
        )?;
        Ok(session)
    }
}

impl Drop for KeepaliveSession {
    fn drop(&mut self) {
        if self.gpu.poisoned().is_some() || self.gpu.device().failure_domain().is_dead() {
            return;
        }
        if let Ok(_ctx) = self.gpu.device().enter() {
            #[allow(unsafe_code)]
            // SAFETY: This idle session owns no submitted work or registered resources. Its
            // original CUDA context is current, and no real session still depends on it.
            unsafe {
                (self.nvenc.fns.destroy_encoder)(self.encoder);
            }
        }
    }
}

struct KeepaliveState<S> {
    session: Option<S>,
    leases: usize,
}

impl<S> KeepaliveState<S> {
    const fn new() -> Self {
        Self {
            session: None,
            leases: 0,
        }
    }

    fn acquire<E>(&mut self, open: impl FnOnce() -> Result<S, E>) -> Result<(), E> {
        if self.session.is_none() {
            self.session = Some(open()?);
        }
        self.leases += 1;
        Ok(())
    }

    fn release(&mut self) {
        self.leases -= 1;
        if self.leases == 0 {
            drop(self.session.take());
        }
    }
}

static KEEPALIVE: LifecycleMutex<KeepaliveState<KeepaliveSession>> =
    LifecycleMutex::new(KeepaliveState::new());

/// Pins the first initialized session until the last real encoder or locker is gone.
struct KeepaliveLease;

impl KeepaliveLease {
    fn acquire(
        nvenc: &Arc<NvencLib>,
        gpu: &Arc<CudaGpu>,
        codec: VideoCodec,
    ) -> Result<Self, MediaError> {
        let _cold = HotScope::leave();
        KEEPALIVE
            .lock()
            .acquire(|| KeepaliveSession::open(nvenc, gpu, codec))?;
        Ok(Self)
    }
}

impl Drop for KeepaliveLease {
    fn drop(&mut self) {
        let _cold = HotScope::leave();
        // Destroy under the same lock that admits a new first session.
        KEEPALIVE.lock().release();
    }
}

/// One lock/unlock driver timing sample handed off from [`NvencBitstreamLocker`] to
/// [`NvencEncoder`](super::NvencEncoder).
#[derive(Clone, Copy, Debug)]
pub(crate) struct BitstreamCallSample {
    pub(crate) lock_ns: u64,
    pub(crate) unlock_ns: Option<u64>,
}

/// One pre-allocated pinned-host + registered pitched-GPU staging buffer for `EncodeInput::Host`.
pub(crate) struct HostStagingSlot {
    pub(crate) device: ManuallyDrop<PitchedAllocation>,
    pub(crate) pinned: Block,
    pub(crate) layout: SurfaceLayout,
    pub(crate) pitch: u32,
    pub(crate) registered: *mut c_void,
    pub(crate) plane_pinned_offsets: [usize; 3],
    pub(crate) plane_count: usize,
}

#[allow(unsafe_code)]
// SAFETY: `device` and `pinned` belong to the primary CUDA context; `registered` is an NVENC
// handle bound to the owning session and accessed only by the single-owner `NvencEncoder` or final
// drop.
unsafe impl Send for HostStagingSlot {}
#[allow(unsafe_code)]
// SAFETY: immutable metadata and handles; writes to `pinned` are serialized by `&mut NvencEncoder`
// and ordered behind the slot's retirement marker.
unsafe impl Sync for HostStagingSlot {}

/// Buffer generations let an immediate-mode lock identify its input even when PTS values repeat.
#[derive(Default)]
pub(crate) struct BitstreamInput {
    pub(crate) submitted: AtomicU64,
    pub(crate) locked: AtomicU64,
}

#[derive(Default)]
struct RetiredResources {
    registrations: Vec<*mut c_void>,
    mappings: Vec<*mut c_void>,
}

pub(crate) struct BitstreamBuffer {
    pub(crate) handle: *mut c_void,
    use_claim: ClaimCell<()>,
    unlock_failure: AtomicI32,
    pub(crate) output_pending: AtomicBool,
}

impl BitstreamBuffer {
    fn new(handle: *mut c_void) -> Self {
        Self {
            handle,
            use_claim: ClaimCell::new(()),
            unlock_failure: AtomicI32::new(NV_ENC_SUCCESS),
            output_pending: AtomicBool::new(false),
        }
    }

    fn record_unlock_failure(&self, status: NvencStatus) {
        self.unlock_failure.store(status, Ordering::Release);
    }

    pub(crate) fn discard_pending_output(&self) {
        self.output_pending.store(false, Ordering::Release);
    }

    fn failed_lock_disposition(&self) -> FailedLockDisposition {
        if self.unlock_failure.load(Ordering::Acquire) != NV_ENC_SUCCESS {
            return FailedLockDisposition::Unavailable;
        }
        if self.output_pending.load(Ordering::Acquire) {
            return FailedLockDisposition::Retry;
        }
        FailedLockDisposition::Released
    }

    pub(crate) fn try_use(&self, buffer_index: usize) -> Result<ClaimGuard<'_, ()>, MediaError> {
        let claim = self.use_claim.try_claim();
        if let Some(error) = self.unlock_error(buffer_index) {
            return Err(error);
        }
        claim.ok_or(MediaError::Busy)
    }

    pub(crate) fn try_submit(&self, buffer_index: usize) -> Result<ClaimGuard<'_, ()>, MediaError> {
        let claim = self.try_use(buffer_index)?;
        if self.output_pending.load(Ordering::Acquire) {
            return Err(MediaError::Busy);
        }
        Ok(claim)
    }

    fn unlock_error(&self, buffer_index: usize) -> Option<MediaError> {
        let code = self.unlock_failure.load(Ordering::Acquire);
        if code == NV_ENC_SUCCESS {
            return None;
        }
        Some(MediaError::Driver {
            call: "nvEncUnlockBitstream",
            code,
            message: format!(
                "NVENC bitstream buffer {buffer_index} is unavailable until reconfiguration"
            ),
        })
    }
}

/// Opened NVENC session state shared via `Arc` between [`NvencEncoder`](super::NvencEncoder) and
/// [`NvencBitstreamLocker`].
pub(crate) struct NvencSessionInner {
    pub(crate) nvenc: Arc<NvencLib>,
    pub(crate) gpu: Arc<CudaGpu>,
    pub(crate) lanes: Arc<LanePool>,
    // Kept alive until after `nvEncDestroyEncoder` so the bound CUDA stream stays valid.
    pub(crate) _lane: Arc<CudaQueue>,
    // Stable heap address passed to `nvEncSetIOCudaStreams`.
    pub(crate) lane_stream: Box<CuStream>,
    pub(crate) encoder: *mut c_void,
    pub(crate) bitstreams: Vec<BitstreamBuffer>,
    pub(crate) immediate_inputs: Vec<BitstreamInput>,
    pub(crate) host_staging: Vec<HostStagingSlot>,
    pinned_host: Option<ManuallyDrop<PinnedHost>>,
    // Cold-only list of detached external NVENC registrations unregistered on final session drop.
    retired: LifecycleMutex<RetiredResources>,
    lock_timings: Producer<BitstreamCallSample, Multi>,
    pub(crate) codec: VideoCodec,
    pub(crate) width: u32,
    pub(crate) height: u32,
    pub(crate) pixel_format: PixelFormat,
    pub(crate) nvenc_buffer_fmt: u32,
    initialized: bool,
    _keepalive: KeepaliveLease,
}

#[allow(unsafe_code)]
// SAFETY: NVENC synchronous mode allows concurrent bitstream locking on a worker thread while the
// single-owner encoder submits frames on distinct bitstream buffer indices; CUDA context is entered
// around every driver call, and teardown runs exclusively in the final `Drop`.
unsafe impl Send for NvencSessionInner {}
#[allow(unsafe_code)]
// SAFETY: as above; `bitstreams` and `host_staging` are immutable after construction, and
// `retired` is guarded by `LifecycleMutex` on cold paths only.
unsafe impl Sync for NvencSessionInner {}

impl fmt::Debug for NvencSessionInner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NvencSessionInner")
            .field("codec", &self.codec)
            .field("width", &self.width)
            .field("height", &self.height)
            .field("pixel_format", &self.pixel_format)
            .field("bitstreams", &self.bitstreams.len())
            .field("host_staging", &self.host_staging.len())
            .finish_non_exhaustive()
    }
}

/// Output of opening and initializing a staged NVENC session before committing it.
pub(crate) struct OpenedSession {
    pub(crate) inner: Arc<NvencSessionInner>,
    pub(crate) init_params: Box<NvencInitializeParams>,
    pub(crate) codec_config: Box<NvencConfigRaw>,
    pub(crate) headers: Vec<u8>,
}

impl NvencSessionInner {
    /// Returns `true` when the underlying GPU, CUDA failure domain, or lane pool is poisoned/dead.
    #[inline]
    pub(crate) fn is_poisoned(&self) -> bool {
        self.gpu.poisoned().is_some()
            || self.gpu.device().failure_domain().is_dead()
            || self.lanes.is_dead()
    }

    /// Defers unregistering an external `NV_ENC_REGISTERED_PTR` until final session drop so cold
    /// teardown never races an in-flight worker inside `nvEncLockBitstream`.
    pub(crate) fn retire_registration(&self, registered: *mut c_void) {
        if registered.is_null() {
            return;
        }
        let _cold = HotScope::leave();
        self.retired.lock().registrations.push(registered);
    }

    pub(crate) fn retire_mappings(&self, mappings: impl Iterator<Item = *mut c_void>) {
        let _cold = HotScope::leave();
        self.retired.lock().mappings.extend(mappings);
    }

    /// Opens and fully initializes a new NVENC session, allocates bitstream buffers and optional
    /// host staging slots, binds `lane`'s CUDA stream via `nvEncSetIOCudaStreams`, and reads
    /// out-of-band sequence parameter headers.
    pub(crate) fn open(
        nvenc: Arc<NvencLib>,
        gpu: Arc<CudaGpu>,
        lanes: Arc<LanePool>,
        lane: Arc<CudaQueue>,
        backend_cfg: NvencConfig,
        config: &EncodeConfig,
        lock_timings: Producer<BitstreamCallSample, Multi>,
    ) -> Result<OpenedSession, MediaError> {
        config.validate()?;
        if config.codec == VideoCodec::Av1
            && config.intra_refresh.is_some_and(|ir| ir.recovery_point_sei)
        {
            return Err(MediaError::Unsupported(
                "nvenc AV1 does not support recovery-point SEI; set recovery_point_sei to false"
                    .into(),
            ));
        }
        let (codec_guid, nvenc_buffer_fmt) =
            validate_codec_pixel_format(config.codec, config.pixel_format)?;
        validate_422_config(config)?;
        validate_reorder_depth(config)?;
        if matches!(
            config.pixel_format,
            PixelFormat::Nv12 | PixelFormat::P010 | PixelFormat::Iyuv
        ) && (!config.width.is_multiple_of(2) || !config.height.is_multiple_of(2))
        {
            return Err(MediaError::InvalidConfig(format!(
                "nvenc 4:2:0 format {:?} requires even dimensions, got {}x{}",
                config.pixel_format, config.width, config.height
            )));
        }
        if gpu.poisoned().is_some() || gpu.device().failure_domain().is_dead() || lanes.is_dead() {
            return Err(MediaError::DeviceLost(
                "cannot open NVENC session on a poisoned or dead GPU".into(),
            ));
        }

        // Capture the lane's immutable `CUstream` handle once at session creation.
        let raw_stream = lane
            .submit(|q| {
                q.raw_stream().map(|s| s.as_raw()).ok_or_else(|| {
                    euhedral_gpu::GpuError::Invalid(
                        "CUDA lane did not provide a raw stream for NVENC".into(),
                    )
                })
            })
            .map_err(|err| gpu_error_to_media(&gpu, err))?;
        let lane_stream = Box::new(raw_stream);

        let device = Arc::clone(gpu.device());
        let _ctx = device
            .enter()
            .map_err(|err| cuda_error_to_media(&gpu, err))?;

        let keepalive = KeepaliveLease::acquire(&nvenc, &gpu, config.codec)?;
        let encoder = open_encoder(&nvenc, &gpu)?;

        // Wrap immediately in `NvencSessionInner` so any subsequent failure tears down cleanly.
        let mut session = Self {
            nvenc,
            gpu,
            lanes,
            _lane: lane,
            lane_stream,
            encoder,
            bitstreams: Vec::with_capacity(config.bitstream_buffers),
            immediate_inputs: if config.b_frames == 0 && config.lookahead_depth == 0 {
                (0..config.bitstream_buffers)
                    .map(|_| BitstreamInput::default())
                    .collect()
            } else {
                Vec::new()
            },
            host_staging: Vec::with_capacity(backend_cfg.host_staging_slots),
            pinned_host: None,
            retired: LifecycleMutex::new(RetiredResources::default()),
            lock_timings,
            codec: config.codec,
            width: config.width,
            height: config.height,
            pixel_format: config.pixel_format,
            nvenc_buffer_fmt,
            initialized: false,
            _keepalive: keepalive,
        };

        if matches!(config.pixel_format, PixelFormat::Nv16 | PixelFormat::P210) {
            let mut caps = NvencCapsParam::new(NV_ENC_CAPS_SUPPORT_YUV422_ENCODE);
            let mut value: c_int = 0;
            #[allow(unsafe_code)]
            // SAFETY: `session.encoder` is live, `caps` is versioned and `value` outlives the call.
            let status = unsafe {
                (session.nvenc.fns.get_encode_caps)(
                    session.encoder,
                    codec_guid,
                    &mut caps,
                    &mut value,
                )
            };
            check_nvenc(
                &session.nvenc,
                &session.gpu,
                session.encoder,
                "nvEncGetEncodeCaps",
                status,
            )?;
            if value == 0 {
                return Err(MediaError::Unsupported(format!(
                    "nvenc {:?} does not support 4:2:2 encode on this device",
                    config.codec
                )));
            }
        }

        if config.b_frames > 0 || config.lookahead_depth > 0 {
            let max_bframes = if config.b_frames > 0 {
                session.query_cap(codec_guid, NV_ENC_CAPS_NUM_MAX_BFRAMES)?
            } else {
                0
            };
            let lookahead = if config.lookahead_depth > 0 {
                session.query_cap(codec_guid, NV_ENC_CAPS_SUPPORT_LOOKAHEAD)?
            } else {
                0
            };
            check_reorder_caps(config, max_bframes, lookahead != 0)?;
        }
        validate_host_staging_depth(config, backend_cfg.host_staging_slots)?;

        let preset_guid = preset_to_guid(config.preset);
        let tuning = tuning_to_nvenc(config.tuning);
        let mut codec_config = encoder_preset(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            codec_guid,
            preset_guid,
            tuning,
        )?;
        let gop = if config.gop_length == 0 {
            NVENC_INFINITE_GOPLENGTH
        } else {
            config.gop_length
        };
        codec_config.gop_length = gop;
        codec_config.frame_interval_p = i32::from(config.b_frames) + 1;
        codec_config.frame_field_mode = NV_ENC_PARAMS_FRAME_FIELD_MODE_FRAME;
        apply_rate_control(
            &mut codec_config.rc_params,
            config.codec,
            config.rate_control,
            config.vbv_seconds,
            config.multipass,
        );
        // The preset's own lookahead is replaced by the configured depth; without B-frames or
        // lookahead the encoder emits one frame per submit.
        codec_config
            .rc_params
            .set_enable_lookahead(config.lookahead_depth > 0);
        codec_config.rc_params.lookahead_depth = u16::from(config.lookahead_depth);
        codec_config
            .rc_params
            .set_zero_reorder_delay(config.b_frames == 0);

        configure_codec_specific(&mut codec_config, config, gop)?;

        let mut init_params = Box::new(NvencInitializeParams {
            version: NV_ENC_INITIALIZE_PARAMS_VER,
            encode_guid: codec_guid,
            preset_guid,
            encode_width: config.width,
            encode_height: config.height,
            dar_width: config.width,
            dar_height: config.height,
            frame_rate_num: config.rate.num,
            frame_rate_den: config.rate.den,
            enable_encode_async: 0,
            enable_ptd: 1,
            encode_config: &mut *codec_config,
            max_encode_width: config.width,
            max_encode_height: config.height,
            tuning_info: tuning,
            buffer_format: nvenc_buffer_fmt,
            ..NvencInitializeParams::default()
        });
        init_params.set_split_encode_mode(split_frame_to_nvenc(config.codec, config.split_frame));

        #[allow(unsafe_code)]
        // SAFETY: `init_params` is versioned and `encode_config` points to live `codec_config`.
        let status =
            unsafe { (session.nvenc.fns.initialize_encoder)(session.encoder, &mut *init_params) };
        check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncInitializeEncoder",
            status,
        )?;
        session.initialized = true;
        // Clear dangling pointer before moving `codec_config`; `reconfigure_bitrate` rebinds it.
        init_params.encode_config = ptr::null_mut();

        let stream_ptr = (&*session.lane_stream as *const CuStream)
            .cast_mut()
            .cast::<c_void>();
        #[allow(unsafe_code)]
        // SAFETY: `stream_ptr` points to `session.lane_stream` (stable heap box) holding a live
        // `CUstream` owned by `session._lane` for the lifetime of `session`.
        let status = unsafe {
            (session.nvenc.fns.set_io_cuda_streams)(session.encoder, stream_ptr, stream_ptr)
        };
        check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncSetIOCudaStreams",
            status,
        )?;

        for _ in 0..config.bitstream_buffers {
            let mut create = Box::new(NvencCreateBitstreamBuffer {
                version: NV_ENC_CREATE_BITSTREAM_BUFFER_VER,
                ..NvencCreateBitstreamBuffer::default()
            });
            #[allow(unsafe_code)]
            // SAFETY: `session.encoder` is initialized and `create` is versioned.
            let status = unsafe {
                (session.nvenc.fns.create_bitstream_buffer)(session.encoder, &mut *create)
            };
            check_nvenc(
                &session.nvenc,
                &session.gpu,
                session.encoder,
                "nvEncCreateBitstreamBuffer",
                status,
            )?;
            session
                .bitstreams
                .push(BitstreamBuffer::new(create.bitstream_buffer));
        }

        if backend_cfg.host_staging_slots > 0 {
            session.allocate_host_staging(backend_cfg)?;
        }

        let headers = session.read_sequence_params()?;

        Ok(OpenedSession {
            inner: Arc::new(session),
            init_params,
            codec_config,
            headers,
        })
    }

    /// Reads one `NV_ENC_CAPS` value for `codec_guid`.
    fn query_cap(&self, codec_guid: NvencGuid, cap: u32) -> Result<i32, MediaError> {
        let mut caps = NvencCapsParam::new(cap);
        let mut value: c_int = 0;
        #[allow(unsafe_code)]
        // SAFETY: `self.encoder` is live, `caps` is versioned and `value` outlives the call.
        let status = unsafe {
            (self.nvenc.fns.get_encode_caps)(self.encoder, codec_guid, &mut caps, &mut value)
        };
        check_nvenc(
            &self.nvenc,
            &self.gpu,
            self.encoder,
            "nvEncGetEncodeCaps",
            status,
        )?;
        Ok(value)
    }

    fn allocate_host_staging(&mut self, backend_cfg: NvencConfig) -> Result<(), MediaError> {
        let (alloc_width_bytes, total_rows) =
            staging_dimensions(self.width, self.height, self.pixel_format)?;
        let tight_layout = SurfaceLayout::tight(self.width, self.height, self.pixel_format)?;
        let pinned_bytes = tight_layout.pitched.total_bytes().max(1);
        let plane_count = tight_layout.pitched.planes().len();
        let mut plane_pinned_offsets = [0usize; 3];
        for (idx, plane) in tight_layout.pitched.planes().iter().enumerate() {
            plane_pinned_offsets[idx] = usize::try_from(plane.offset()).map_err(|_| {
                MediaError::InvalidConfig(format!(
                    "host staging plane {idx} offset {} overflows usize",
                    plane.offset()
                ))
            })?;
        }

        let pinned_host = PinnedHost::new(
            Arc::clone(self.gpu.device()),
            LocationId(0),
            pinned_bytes.saturating_mul(backend_cfg.host_staging_slots as u64),
        );
        self.pinned_host = Some(ManuallyDrop::new(pinned_host));

        for _ in 0..backend_cfg.host_staging_slots {
            let alloc = PitchedAllocation::alloc(
                Arc::clone(self.gpu.device()),
                alloc_width_bytes,
                total_rows,
                backend_cfg.pitched_element_bytes,
            )
            .map_err(|err| cuda_error_to_media(&self.gpu, err))?;
            let pitch_u64 = alloc.pitch() as u64;
            let pitch = u32::try_from(pitch_u64).map_err(|_| {
                MediaError::InvalidConfig(format!("host staging pitch {pitch_u64} overflows u32"))
            })?;
            let layout =
                SurfaceLayout::with_pitch(self.width, self.height, self.pixel_format, pitch_u64)?;
            let pinned_block = self
                .pinned_host
                .as_ref()
                .expect("pinned_host initialized above")
                .alloc(pinned_bytes)
                .map_err(|err| MediaError::Memory(err.to_string()))?;

            let mut reg = Box::new(NvencRegisterResource {
                version: NV_ENC_REGISTER_RESOURCE_VER,
                resource_type: NV_ENC_INPUT_RESOURCE_TYPE_CUDADEVICEPTR,
                width: self.width,
                height: self.height,
                pitch,
                resource_to_register: alloc.ptr() as *mut c_void,
                buffer_format: self.nvenc_buffer_fmt,
                buffer_usage: NV_ENC_INPUT_IMAGE,
                ..NvencRegisterResource::default()
            });
            #[allow(unsafe_code)]
            // SAFETY: `alloc.ptr()` is a live CUDA pitched allocation covering `pitch * total_rows`
            // bytes on the current context.
            let status = unsafe { (self.nvenc.fns.register_resource)(self.encoder, &mut *reg) };
            if status != NV_ENC_SUCCESS {
                // Return `pinned_block` to `pinned_host` before propagating error.
                if let Some(ph) = self.pinned_host.as_ref() {
                    #[allow(unsafe_code)]
                    // SAFETY: `pinned_block` came from `ph.alloc` and was never used.
                    unsafe {
                        ph.free(pinned_block);
                    }
                }
                check_nvenc(
                    &self.nvenc,
                    &self.gpu,
                    self.encoder,
                    "nvEncRegisterResource (host staging)",
                    status,
                )?;
            }

            self.host_staging.push(HostStagingSlot {
                device: ManuallyDrop::new(alloc),
                pinned: pinned_block,
                layout,
                pitch,
                registered: reg.registered_resource,
                plane_pinned_offsets,
                plane_count,
            });
        }
        Ok(())
    }

    fn read_sequence_params(&self) -> Result<Vec<u8>, MediaError> {
        let mut buf = vec![0u8; SEQUENCE_PARAM_BUFFER_BYTES];
        let mut out_size: u32 = 0;
        let mut payload = Box::new(NvencSequenceParamPayload {
            version: NV_ENC_SEQUENCE_PARAM_PAYLOAD_VER,
            in_buffer_size: buf.len() as u32,
            spspps_buffer: buf.as_mut_ptr().cast(),
            out_spspps_payload_size: &mut out_size,
            ..NvencSequenceParamPayload::default()
        });
        #[allow(unsafe_code)]
        // SAFETY: `self.encoder` is initialized, `buf` holds `in_buffer_size` writable bytes, and
        // `out_size` is a valid out pointer.
        let status = unsafe { (self.nvenc.fns.get_sequence_params)(self.encoder, &mut *payload) };
        check_nvenc(
            &self.nvenc,
            &self.gpu,
            self.encoder,
            "nvEncGetSequenceParams",
            status,
        )?;
        let len = (out_size as usize).min(buf.len());
        buf.truncate(len);
        Ok(buf)
    }
}

impl Drop for NvencSessionInner {
    fn drop(&mut self) {
        if self.encoder.is_null() {
            return;
        }
        if self.is_poisoned() {
            // Skip all NVENC and CUDA driver teardown calls on a poisoned or declared-dead device.
            self.encoder = ptr::null_mut();
            return;
        }
        if let Ok(_ctx) = self.gpu.device().enter() {
            let mut eos_confirmed = false;
            if self.initialized {
                let mut eos = Box::new(NvencPicParams {
                    version: NV_ENC_PIC_PARAMS_VER,
                    encode_pic_flags: NV_ENC_PIC_FLAG_EOS,
                    ..NvencPicParams::default()
                });
                #[allow(unsafe_code)]
                // SAFETY: exclusive teardown in final `Drop` on an initialized session; context is
                // current.
                let status = unsafe { (self.nvenc.fns.encode_picture)(self.encoder, &mut *eos) };
                eos_confirmed = status == NV_ENC_SUCCESS;
            }

            #[allow(unsafe_code)]
            // SAFETY: `*self.lane_stream` is a live CUDA stream owned by `self._lane` on the
            // current primary context; synchronize on cold teardown before unregistering resources
            // or freeing staging memory.
            let sync_code =
                unsafe { (self.gpu.device().driver.fns.stream_synchronize)(*self.lane_stream) };
            if sync_code != 0 {
                if is_fault(sync_code) {
                    self.gpu.device().failure_domain().declare_dead();
                }
                self.encoder = ptr::null_mut();
                return;
            }

            let retired = self.retired.get_mut();
            if eos_confirmed {
                retired.mappings.retain(|mapped| {
                    #[allow(unsafe_code)]
                    // SAFETY: synchronous EOS confirmed that the driver finished reading this
                    // session's inputs. The CUDA context is current.
                    let status =
                        unsafe { (self.nvenc.fns.unmap_input_resource)(self.encoder, *mapped) };
                    status != NV_ENC_SUCCESS
                });
            }

            if retired.mappings.is_empty() {
                for reg in retired.registrations.drain(..) {
                    if !reg.is_null() {
                        #[allow(unsafe_code)]
                        // SAFETY: `reg` was registered on `self.encoder` and detached for teardown.
                        unsafe {
                            (self.nvenc.fns.unregister_resource)(self.encoder, reg);
                        }
                    }
                }

                for slot in &mut self.host_staging {
                    if !slot.registered.is_null() {
                        #[allow(unsafe_code)]
                        // SAFETY: `slot.registered` was registered on `self.encoder` and is unregistered
                        // before its CUDA allocation is freed below.
                        unsafe {
                            (self.nvenc.fns.unregister_resource)(self.encoder, slot.registered);
                        }
                        slot.registered = ptr::null_mut();
                    }
                }

                for bitstream in self.bitstreams.iter().map(|buffer| buffer.handle) {
                    if !bitstream.is_null() {
                        #[allow(unsafe_code)]
                        // SAFETY: `bitstream` came from `nvEncCreateBitstreamBuffer` on `self.encoder`.
                        unsafe {
                            (self.nvenc.fns.destroy_bitstream_buffer)(self.encoder, bitstream);
                        }
                    }
                }
            }

            #[allow(unsafe_code)]
            // SAFETY: the session has no remaining caller, its context is current and its CUDA
            // stream stays live through destruction.
            let destroyed = unsafe { (self.nvenc.fns.destroy_encoder)(self.encoder) };
            if destroyed != NV_ENC_SUCCESS && !retired.mappings.is_empty() {
                return;
            }

            let pinned_host = self.pinned_host.take();
            for mut slot in self.host_staging.drain(..) {
                #[allow(unsafe_code)]
                // SAFETY: `slot.device` is owned exclusively by this slot and device is healthy.
                unsafe {
                    ManuallyDrop::drop(&mut slot.device);
                }
                if let Some(ph) = pinned_host.as_ref() {
                    #[allow(unsafe_code)]
                    // SAFETY: `slot.pinned` was allocated from `ph` and all GPU work finished.
                    unsafe {
                        ph.free(slot.pinned);
                    }
                }
            }
            if let Some(mut ph) = pinned_host {
                #[allow(unsafe_code)]
                // SAFETY: all pinned blocks have been returned and device is healthy.
                unsafe {
                    ManuallyDrop::drop(&mut ph);
                }
            }
        }
        self.encoder = ptr::null_mut();
    }
}

/// RAII guard guaranteeing `nvEncUnlockBitstream` runs even if the receiver panics.
struct BitstreamUnlockGuard<'a> {
    session: &'a NvencSessionInner,
    buffer: &'a BitstreamBuffer,
    buffer_index: usize,
    lock_ns: u64,
    use_claim: Option<ClaimGuard<'a, ()>>,
}

impl<'a> BitstreamUnlockGuard<'a> {
    fn unlock(&mut self) -> Result<(), MediaError> {
        let Some(_claim) = self.use_claim.take() else {
            return Ok(());
        };
        if self.session.is_poisoned() {
            self.buffer
                .record_unlock_failure(NV_ENC_ERR_DEVICE_NOT_EXIST);
            let _ = self.session.lock_timings.offer(BitstreamCallSample {
                lock_ns: self.lock_ns,
                unlock_ns: None,
            });
            return Err(MediaError::DeviceLost(
                "NVENC GPU context poisoned during bitstream unlock".into(),
            ));
        }
        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `self.buffer.handle` was just locked on `self.session.encoder` and context is current.
        let status = unsafe {
            (self.session.nvenc.fns.unlock_bitstream)(self.session.encoder, self.buffer.handle)
        };
        let unlock_ns = duration_to_ns(started.elapsed());
        let _ = self.session.lock_timings.offer(BitstreamCallSample {
            lock_ns: self.lock_ns,
            unlock_ns: Some(unlock_ns),
        });
        if status != NV_ENC_SUCCESS {
            // An error does not establish that the driver released the buffer.
            self.buffer.record_unlock_failure(status);
        }
        let result = check_nvenc(
            &self.session.nvenc,
            &self.session.gpu,
            self.session.encoder,
            "nvEncUnlockBitstream",
            status,
        );
        match result {
            Err(MediaError::Busy) => Err(self
                .buffer
                .unlock_error(self.buffer_index)
                .expect("failed unlock made the bitstream buffer unavailable")),
            other => other,
        }
    }
}

impl Drop for BitstreamUnlockGuard<'_> {
    fn drop(&mut self) {
        let _ = self.unlock();
    }
}

/// Thread-safe NVENC [`BitstreamLocker`] handle shared with [`EncodeSession`](crate::EncodeSession)
/// and [`KeyFrameLockRunner`](crate::KeyFrameLockRunner).
///
/// Holds an `Arc` to the opened NVENC session so reconfiguring or dropping
/// [`NvencEncoder`](super::NvencEncoder) while a bitstream lock is in flight on a worker thread
/// never destroys the underlying session or bitstream buffers underneath the worker.
///
/// Locking or submitting to an active buffer returns [`MediaError::Busy`].
/// A driver unlock failure keeps that buffer unavailable until the session is replaced.
///
/// Thread safety: `Send + Sync + 'static`.
#[derive(Clone, Debug)]
pub struct NvencBitstreamLocker {
    session: Option<Arc<NvencSessionInner>>,
}

impl NvencBitstreamLocker {
    pub(crate) fn unconfigured() -> Self {
        Self { session: None }
    }

    pub(crate) fn with_session(session: Arc<NvencSessionInner>) -> Self {
        Self {
            session: Some(session),
        }
    }
}

impl BitstreamLocker for NvencBitstreamLocker {
    fn lock_bitstream(
        &self,
        buffer_index: usize,
        out: &mut Vec<u8>,
    ) -> Result<LockedFrame, MediaError> {
        self.with_locked_bitstream(buffer_index, &mut |bytes| {
            out.clear();
            out.extend_from_slice(bytes);
        })
    }

    fn unavailable_error(&self, buffer_index: usize) -> Option<MediaError> {
        self.session
            .as_ref()?
            .bitstreams
            .get(buffer_index)?
            .unlock_error(buffer_index)
    }

    fn failed_lock_disposition(
        &self,
        buffer_index: usize,
        _error: &MediaError,
    ) -> FailedLockDisposition {
        self.session
            .as_ref()
            .and_then(|session| session.bitstreams.get(buffer_index))
            .map_or(
                FailedLockDisposition::Released,
                BitstreamBuffer::failed_lock_disposition,
            )
    }

    fn with_locked_bitstream(
        &self,
        buffer_index: usize,
        receive: &mut dyn FnMut(&[u8]),
    ) -> Result<LockedFrame, MediaError> {
        let Some(session) = &self.session else {
            return Err(MediaError::InvalidConfig(
                "NVENC encoder is not configured".into(),
            ));
        };
        if session.is_poisoned() {
            return Err(MediaError::DeviceLost(
                "NVENC GPU context is poisoned or declared dead".into(),
            ));
        }
        let Some(buffer) = session.bitstreams.get(buffer_index) else {
            return Err(MediaError::InvalidConfig(format!(
                "NVENC bitstream buffer index {buffer_index} out of range for {} buffers",
                session.bitstreams.len()
            )));
        };

        let use_claim = buffer.try_use(buffer_index)?;
        let bitstream = buffer.handle;

        let _ctx = session
            .gpu
            .device()
            .enter()
            .map_err(|err| cuda_error_to_media(&session.gpu, err))?;

        let mut lock = NvencLockBitstream {
            version: NV_ENC_LOCK_BITSTREAM_VER,
            output_bitstream: bitstream,
            ..NvencLockBitstream::default()
        };

        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `session.encoder` is live, `bitstream` belongs to this session, `lock` is
        // versioned, and the primary CUDA context is current.
        let status = unsafe { (session.nvenc.fns.lock_bitstream)(session.encoder, &mut lock) };
        let waited = started.elapsed();
        let lock_ns = duration_to_ns(waited);
        if let Err(err) = check_nvenc(
            &session.nvenc,
            &session.gpu,
            session.encoder,
            "nvEncLockBitstream",
            status,
        ) {
            let _ = session.lock_timings.offer(BitstreamCallSample {
                lock_ns,
                unlock_ns: None,
            });
            return Err(err);
        }

        buffer.discard_pending_output();
        if let Some(input) = session.immediate_inputs.get(buffer_index) {
            let generation = input.submitted.load(Ordering::Acquire);
            input.locked.store(generation, Ordering::Release);
        }

        let mut guard = BitstreamUnlockGuard {
            session,
            buffer,
            buffer_index,
            lock_ns,
            use_claim: Some(use_claim),
        };

        let size = lock.bitstream_size_in_bytes as usize;
        let bytes = if size == 0 {
            &[]
        } else {
            if lock.bitstream_buffer_ptr.is_null() || size > isize::MAX as usize {
                guard.unlock()?;
                return Err(MediaError::Driver {
                    call: "nvEncLockBitstream",
                    code: NV_ENC_ERR_INVALID_PTR,
                    message: format!("invalid driver bitstream pointer or size ({size} bytes)"),
                });
            }
            #[allow(unsafe_code)]
            // SAFETY: NVENC supplies `size` readable bytes until the guard unlocks the buffer.
            unsafe {
                std::slice::from_raw_parts(lock.bitstream_buffer_ptr.cast::<u8>(), size)
            }
        };
        receive(bytes);

        let (output_time_stamp, picture_type) = (lock.output_time_stamp, lock.picture_type);
        guard.unlock()?;
        Ok(LockedFrame {
            wait: waited,
            pts: Timestamp::new(output_time_stamp as i64),
            idr: picture_type == NV_ENC_PIC_TYPE_IDR,
        })
    }
}

/// Applies `rate_control`, `vbv_seconds`, and `multipass` to an `NV_ENC_RC_PARAMS` struct.
pub(crate) fn apply_rate_control(
    rc: &mut NvencRcParams,
    codec: VideoCodec,
    rate_control: RateControl,
    vbv_seconds: f32,
    multipass: MultiPassMode,
) {
    rc.version = NV_ENC_RC_PARAMS_VER;
    rc.multi_pass = multipass_to_nvenc(multipass);
    let max_qp_limit: u8 = if matches!(codec, VideoCodec::Av1) {
        255
    } else {
        51
    };

    match rate_control {
        RateControl::Cbr { bitrate_kbps } => {
            let bps = bitrate_kbps.saturating_mul(1000);
            rc.rate_control_mode = NV_ENC_PARAMS_RC_CBR;
            rc.average_bit_rate = bps;
            rc.max_bit_rate = bps;
            rc.target_quality = 0;
            rc.target_quality_lsb = 0;
            rc.set_enable_max_qp(false);
            let vbv = compute_vbv_bits(bps, vbv_seconds);
            rc.vbv_buffer_size = vbv;
            rc.vbv_initial_delay = vbv;
        }
        RateControl::Vbr {
            average_kbps,
            max_kbps,
            target_quality,
            max_qp,
        } => {
            let avg_bps = average_kbps.saturating_mul(1000);
            let max_bps = max_kbps.max(average_kbps).saturating_mul(1000);
            rc.rate_control_mode = NV_ENC_PARAMS_RC_VBR;
            rc.average_bit_rate = avg_bps;
            rc.max_bit_rate = max_bps;
            rc.target_quality = target_quality.min(51);
            rc.target_quality_lsb = 0;
            if max_qp > 0 {
                rc.set_enable_max_qp(true);
                rc.max_qp = NvencQp::uniform(u32::from(max_qp.min(max_qp_limit)));
            } else {
                rc.set_enable_max_qp(false);
            }
            let vbv = compute_vbv_bits(max_bps, vbv_seconds);
            rc.vbv_buffer_size = vbv;
            rc.vbv_initial_delay = vbv;
        }
        RateControl::ConstQp { qp_i, qp_p, qp_b } => {
            rc.rate_control_mode = NV_ENC_PARAMS_RC_CONSTQP;
            rc.const_qp = NvencQp {
                qp_inter_p: u32::from(qp_p.min(max_qp_limit)),
                qp_inter_b: u32::from(qp_b.min(max_qp_limit)),
                qp_intra: u32::from(qp_i.min(max_qp_limit)),
            };
            rc.average_bit_rate = 0;
            rc.max_bit_rate = 0;
            rc.vbv_buffer_size = 0;
            rc.vbv_initial_delay = 0;
            rc.target_quality = 0;
            rc.target_quality_lsb = 0;
            rc.set_enable_max_qp(false);
        }
    }
}

fn compute_vbv_bits(peak_bps: u32, vbv_seconds: f32) -> u32 {
    if vbv_seconds <= 0.0 || !vbv_seconds.is_finite() {
        return 0;
    }
    let bits = f64::from(peak_bps) * f64::from(vbv_seconds);
    bits.clamp(0.0, f64::from(u32::MAX)) as u32
}

fn fill_vui(vui: &mut NvencVuiParameters, color: crate::types::ColorInfo) {
    vui.video_signal_type_present_flag = 1;
    vui.video_format = NV_ENC_VUI_VIDEO_FORMAT_UNSPECIFIED;
    vui.video_full_range_flag = u32::from(color.full_range);
    vui.colour_description_present_flag = 1;
    vui.colour_primaries = u32::from(color.primaries);
    vui.transfer_characteristics = u32::from(color.transfer);
    vui.colour_matrix = u32::from(color.matrix);
    vui.chroma_sample_location_flag = 0;
}

/// Refuses 4:2:2 configurations the encoder cannot take: odd widths (chroma pairs) and H.264
/// lossless tuning (High 4:4:4 only).
fn validate_422_config(config: &EncodeConfig) -> Result<(), MediaError> {
    if !matches!(config.pixel_format, PixelFormat::Nv16 | PixelFormat::P210) {
        return Ok(());
    }
    if !config.width.is_multiple_of(2) {
        return Err(MediaError::InvalidConfig(format!(
            "nvenc 4:2:2 format {:?} requires an even width, got {}",
            config.pixel_format, config.width
        )));
    }
    if config.codec == VideoCodec::H264 && config.tuning == EncodeTuning::Lossless {
        return Err(MediaError::Unsupported(format!(
            "nvenc H.264 lossless tuning does not support 4:2:2 format {:?}",
            config.pixel_format
        )));
    }
    Ok(())
}

/// Largest `lookahead_depth + b_frames` the SDK accepts (`lookaheadDepth` range 0..=31-B-frames).
const MAX_REORDER_DEPTH: u32 = 31;

/// Refuses `lookahead_depth + b_frames` beyond the SDK range.
fn validate_reorder_depth(config: &EncodeConfig) -> Result<(), MediaError> {
    let depth = u32::from(config.b_frames) + u32::from(config.lookahead_depth);
    if depth > MAX_REORDER_DEPTH {
        return Err(MediaError::InvalidConfig(format!(
            "nvenc lookahead_depth ({}) must be at most {MAX_REORDER_DEPTH} - b_frames ({}), got \
             a sum of {depth}",
            config.lookahead_depth, config.b_frames
        )));
    }
    Ok(())
}

/// Refuses B-frame and lookahead settings the device's caps for the codec do not allow.
fn check_reorder_caps(
    config: &EncodeConfig,
    max_bframes: i32,
    lookahead_supported: bool,
) -> Result<(), MediaError> {
    if i32::from(config.b_frames) > max_bframes.max(0) {
        return Err(MediaError::Unsupported(format!(
            "nvenc {:?} supports at most {} B-frames on this device, got {}",
            config.codec,
            max_bframes.max(0),
            config.b_frames
        )));
    }
    if config.lookahead_depth > 0 && !lookahead_supported {
        return Err(MediaError::Unsupported(format!(
            "nvenc {:?} does not support lookahead on this device, got lookahead_depth {}",
            config.codec, config.lookahead_depth
        )));
    }
    Ok(())
}

fn validate_host_staging_depth(
    config: &EncodeConfig,
    host_staging_slots: usize,
) -> Result<(), MediaError> {
    // The encoder keeps each input until its frame is output; host staging must cover that.
    let needed = usize::from(config.b_frames)
        + usize::from(config.lookahead_depth)
        + usize::from(config.extra_output_delay)
        + 1;
    if host_staging_slots > 0 && host_staging_slots < needed {
        return Err(MediaError::InvalidConfig(format!(
            "nvenc host_staging_slots must be 0 or at least b_frames ({}) + lookahead_depth ({}) \
             + extra_output_delay ({}) + 1 = {needed}, got {host_staging_slots}",
            config.b_frames, config.lookahead_depth, config.extra_output_delay
        )));
    }
    Ok(())
}

fn configure_codec_specific(
    codec_config: &mut NvencConfigRaw,
    config: &EncodeConfig,
    gop: u32,
) -> Result<(), MediaError> {
    let ten_bit = config.pixel_format.bytes_per_sample() == 2;
    let is_444 = matches!(
        config.pixel_format,
        PixelFormat::Yuv444P8 | PixelFormat::Yuv444P10
    );
    let is_422 = matches!(config.pixel_format, PixelFormat::Nv16 | PixelFormat::P210);
    let chroma_idc = if is_444 {
        3
    } else if is_422 {
        2
    } else {
        1
    };
    let bit_depth = if ten_bit {
        NV_ENC_BIT_DEPTH_10
    } else {
        NV_ENC_BIT_DEPTH_8
    };

    match config.codec {
        VideoCodec::H264 => {
            let lossless = config.tuning == EncodeTuning::Lossless;
            codec_config.profile_guid = if is_444 || lossless {
                NV_ENC_H264_PROFILE_HIGH_444_GUID
            } else if is_422 {
                NV_ENC_H264_PROFILE_HIGH_422_GUID
            } else {
                NV_ENC_H264_PROFILE_HIGH_GUID
            };
            #[allow(unsafe_code)]
            // SAFETY: `config.codec` is `H264` and `preset_cfg` was populated for H.264.
            let h264 = unsafe { &mut codec_config.encode_codec_config.h264 };
            h264.idr_period = gop;
            h264.set_repeat_spspps(config.repeat_headers_on_idr);
            h264.set_qp_prime_y_zero_transform_bypass(lossless);
            h264.chroma_format_idc = chroma_idc;
            h264.output_bit_depth = bit_depth;
            h264.input_bit_depth = bit_depth;
            if let Some(ir) = config.intra_refresh {
                h264.set_enable_intra_refresh(true);
                h264.set_output_recovery_point_sei(ir.recovery_point_sei);
                h264.intra_refresh_period = ir.period;
                h264.intra_refresh_cnt = ir.count;
            } else {
                h264.set_enable_intra_refresh(false);
                h264.set_output_recovery_point_sei(false);
                h264.intra_refresh_period = 0;
                h264.intra_refresh_cnt = 0;
            }
            fill_vui(&mut h264.vui_parameters, config.color);
        }
        VideoCodec::Hevc => {
            codec_config.profile_guid = if is_444 || is_422 {
                NV_ENC_HEVC_PROFILE_FREXT_GUID
            } else if ten_bit {
                NV_ENC_HEVC_PROFILE_MAIN10_GUID
            } else {
                NV_ENC_HEVC_PROFILE_MAIN_GUID
            };
            #[allow(unsafe_code)]
            // SAFETY: `config.codec` is `Hevc` and `preset_cfg` was populated for HEVC.
            let hevc = unsafe { &mut codec_config.encode_codec_config.hevc };
            hevc.idr_period = gop;
            hevc.set_repeat_spspps(config.repeat_headers_on_idr);
            hevc.set_chroma_format_idc(chroma_idc);
            hevc.output_bit_depth = bit_depth;
            hevc.input_bit_depth = bit_depth;
            if let Some(ir) = config.intra_refresh {
                hevc.set_enable_intra_refresh(true);
                hevc.set_output_recovery_point_sei(ir.recovery_point_sei);
                hevc.intra_refresh_period = ir.period;
                hevc.intra_refresh_cnt = ir.count;
            } else {
                hevc.set_enable_intra_refresh(false);
                hevc.set_output_recovery_point_sei(false);
                hevc.intra_refresh_period = 0;
                hevc.intra_refresh_cnt = 0;
            }
            fill_vui(&mut hevc.vui_parameters, config.color);
        }
        VideoCodec::Av1 => {
            codec_config.profile_guid = NV_ENC_AV1_PROFILE_MAIN_GUID;
            #[allow(unsafe_code)]
            // SAFETY: `config.codec` is `Av1` and `preset_cfg` was populated for AV1.
            let av1 = unsafe { &mut codec_config.encode_codec_config.av1 };
            av1.idr_period = gop;
            av1.set_repeat_seq_hdr(config.repeat_headers_on_idr);
            av1.set_chroma_format_idc(1);
            av1.output_bit_depth = bit_depth;
            av1.input_bit_depth = bit_depth;
            if let Some(ir) = config.intra_refresh {
                if ir.recovery_point_sei {
                    return Err(MediaError::Unsupported(
                        "nvenc AV1 does not support recovery-point SEI; set recovery_point_sei to false"
                            .into(),
                    ));
                }
                av1.set_enable_intra_refresh(true);
                av1.intra_refresh_period = ir.period;
                av1.intra_refresh_cnt = ir.count;
            } else {
                av1.set_enable_intra_refresh(false);
                av1.intra_refresh_period = 0;
                av1.intra_refresh_cnt = 0;
            }
            av1.color_primaries = u32::from(config.color.primaries);
            av1.transfer_characteristics = u32::from(config.color.transfer);
            av1.matrix_coefficients = u32::from(config.color.matrix);
            av1.color_range = u32::from(config.color.full_range);
        }
        VideoCodec::Vp9
        | VideoCodec::Mpeg1
        | VideoCodec::Mpeg2
        | VideoCodec::Mpeg4
        | VideoCodec::Vc1
        | VideoCodec::Vp8
        | VideoCodec::Jpeg => {
            unreachable!("unsupported encode codec refused upfront by validate_codec_pixel_format")
        }
    }
    Ok(())
}

fn staging_dimensions(
    width: u32,
    height: u32,
    pixel_format: PixelFormat,
) -> Result<(usize, usize), MediaError> {
    let w = usize::try_from(width)
        .map_err(|_| MediaError::InvalidConfig(format!("surface width {width} overflows usize")))?;
    let h = usize::try_from(height).map_err(|_| {
        MediaError::InvalidConfig(format!("surface height {height} overflows usize"))
    })?;
    let (width_bytes, total_rows) = match pixel_format {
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
            "staging row bytes overflow for {width}x{height} {pixel_format:?}"
        )));
    };
    let Some(total_rows) = total_rows else {
        return Err(MediaError::InvalidConfig(format!(
            "staging rows overflow for {width}x{height} {pixel_format:?}"
        )));
    };
    Ok((width_bytes, total_rows))
}

pub(crate) fn check_nvenc(
    nvenc: &NvencLib,
    gpu: &CudaGpu,
    encoder: *mut c_void,
    call: &'static str,
    status: NvencStatus,
) -> Result<(), MediaError> {
    if status == NV_ENC_SUCCESS {
        return Ok(());
    }
    if matches!(status, NV_ENC_ERR_ENCODER_BUSY | NV_ENC_ERR_LOCK_BUSY) {
        return Err(MediaError::Busy);
    }
    #[allow(unsafe_code)]
    // SAFETY: `encoder` is either null or a live session on the current CUDA context.
    let detail = unsafe { nvenc.last_error_detail(encoder) };
    let msg = if detail.is_empty() {
        status_name(status).to_owned()
    } else {
        format!("{}: {detail}", status_name(status))
    };
    if is_nvenc_device_fault(status) {
        gpu.device().failure_domain().declare_dead();
        return Err(MediaError::DeviceLost(format!("{call}: {msg}")));
    }
    if status == NV_ENC_ERR_OUT_OF_MEMORY {
        return Err(MediaError::Memory(format!("{call}: {msg}")));
    }
    if matches!(
        status,
        NV_ENC_ERR_UNSUPPORTED_PARAM | NV_ENC_ERR_UNSUPPORTED_DEVICE | NV_ENC_ERR_UNIMPLEMENTED
    ) {
        return Err(MediaError::Unsupported(format!("{call}: {msg}")));
    }
    Err(MediaError::Driver {
        call,
        code: status,
        message: msg,
    })
}

pub(crate) fn cuda_error_to_media(gpu: &CudaGpu, err: CudaError) -> MediaError {
    if is_fault(err.code) {
        gpu.device().failure_domain().declare_dead();
        MediaError::DeviceLost(err.to_string())
    } else {
        MediaError::Driver {
            call: err.call,
            code: err.code,
            message: err.name,
        }
    }
}

pub(crate) fn gpu_error_to_media(gpu: &CudaGpu, err: euhedral_gpu::GpuError) -> MediaError {
    match err {
        euhedral_gpu::GpuError::Busy => MediaError::Busy,
        euhedral_gpu::GpuError::Poisoned(_)
        | euhedral_gpu::GpuError::DeclaredDead
        | euhedral_gpu::GpuError::Fault { .. } => {
            gpu.device().failure_domain().declare_dead();
            MediaError::DeviceLost(err.to_string())
        }
        other => MediaError::Gpu(other),
    }
}

#[cfg(test)]
#[path = "../../tests/unit/nvenc/session.rs"]
mod tests;
