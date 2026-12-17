//! Lane-native, single-owner NVIDIA hardware video decoder (`libnvcuvid`).
//!
//! Runs directly on the caller's thread with zero background OS threads, zero spin-polling, and
//! zero hot-path locks. Reuses `euhedral_gpu::cuda::{CudaGpu, CudaQueue}` lent raw streams and
//! markers for asynchronous 2D surface copies and non-blocking frame unmapping.
//!
//! Thread safety: [`NvdecDecoder`] is `Send` and driven by one owner at a time via `&mut self`.

use std::cell::Cell;
use std::collections::VecDeque;
use std::ffi::{c_int, c_ulong, c_void};
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use euhedral_gpu::cuda::{CudaGpu, CudaQueue, is_fault};
use euhedral_gpu::{Gpu, GpuError, Lane, LaneEnqueue, LaneStream};
use euhedral_graph::{Clock, LaneId, LanePool, Marker};
use euhedral_memory::Place;
use euhedral_memory::backend::Reaper;
use euhedral_memory::cuda::{CuResult, CudaError};

use crate::bitstream::BitstreamFraming;
use crate::completion_clock::CompletionClock;
use crate::decode::{DecodeOutput, DecodeProbe, DecodeWaits, DecodedPicture, VideoDecoder};
use crate::error::MediaError;
use crate::surface::{SurfaceGuard, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface};
use crate::types::{EncodedPacket, PixelFormat, Timestamp, VideoFormat};

use super::config::{MAX_DECODE_SURFACES, NvdecConfig};
use super::ffi::{
    CUDA_ERROR_NOT_SUPPORTED, CUDA_SUCCESS, CUDA_VIDEO_CHROMA_FORMAT_420,
    CUDA_VIDEO_CREATE_PREFER_CUVID, CUDA_VIDEO_DEINTERLACE_MODE_WEAVE,
    CUDA_VIDEO_SURFACE_FORMAT_NV12, CUDA_VIDEO_SURFACE_FORMAT_P016, CUVID_DECODE_STATUS_ERROR,
    CUVID_DECODE_STATUS_ERROR_CONCEALED, CUVID_DECODE_STATUS_IN_PROGRESS,
    CUVID_DECODE_STATUS_INVALID, CUVID_DECODE_STATUS_SUCCESS, CUVID_PKT_DISCONTINUITY,
    CUVID_PKT_ENDOFPICTURE, CUVID_PKT_ENDOFSTREAM, CUVID_PKT_TIMESTAMP, CuVideoDecoder,
    CuVideoFormat, CuVideoPacketFlags, CuVideoParser, CudaVideoCodec, CudaVideoSurfaceFormat,
    CuvidDecodeCaps, CuvidDecodeCreateInfo, CuvidDecodeStatus, CuvidGetDecodeStatus,
    CuvidParserDispInfo, CuvidParserParams, CuvidPicParams, CuvidProcParams,
    CuvidReconfigureDecoderInfo, CuvidShortRect, CuvidSourceDataPacket, NvcuvidLib, codec_to_cuda,
    pixel_format_to_cuda,
};
use super::surface_pool::CudaSurfacePool;

/// Owned NVDEC hardware decoder handle.
///
/// Shared by [`NvdecDecoder`] and every in-flight [`MappedFrame`] so `cuvidDestroyDecoder` runs
/// only after all mapped frames have been unmapped. Skips `cuvidDestroyDecoder` when the device is
/// poisoned or declared dead.
struct DecoderHandle {
    cuvid: Arc<NvcuvidLib>,
    gpu: Arc<CudaGpu>,
    handle: CuVideoDecoder,
    decodes: AtomicU64,
}

#[allow(unsafe_code)]
// SAFETY: an NVDEC decoder handle belongs to the primary CUDA context and may be used from any
// thread once the context is current; single-owner access is enforced by `NvdecDecoder`.
unsafe impl Send for DecoderHandle {}
#[allow(unsafe_code)]
// SAFETY: immutable fields plus atomic counter; driver calls are serialized by single owner or
// final drop.
unsafe impl Sync for DecoderHandle {}

impl DecoderHandle {
    #[inline]
    fn is_poisoned(&self) -> bool {
        self.gpu.poisoned().is_some() || self.gpu.device().failure_domain().is_dead()
    }
}

impl Drop for DecoderHandle {
    fn drop(&mut self) {
        if self.is_poisoned() || self.handle.is_null() {
            return;
        }
        if let Ok(_ctx) = self.gpu.device().enter() {
            #[allow(unsafe_code)]
            // SAFETY: `self.handle` came from `cuvidCreateDecoder`, all mapped frames holding an
            // `Arc<DecoderHandle>` have already been unmapped/dropped, and the context is current.
            unsafe {
                (self.cuvid.fns.destroy_decoder)(self.handle);
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct StreamFormat {
    codec: CudaVideoCodec,
    coded_width: u32,
    coded_height: u32,
    max_width: u32,
    max_height: u32,
    width: u32,
    height: u32,
    bit_depth: u8,
    bytes_per_sample: u32,
    surfaces: u32,
    min_surfaces: u32,
    display: (i32, i32, i32, i32),
}

#[derive(Clone, Copy, Debug)]
struct PendingDecode {
    surface: c_int,
    submitted_at: Instant,
    due_at: Instant,
}

#[derive(Clone, Copy, Debug)]
struct DisplayedPicture {
    surface: c_int,
    pts: i64,
    progressive: bool,
    top_field_first: bool,
    overwritten: bool,
}

struct MappedFrame {
    decoder: Arc<DecoderHandle>,
    dev_ptr: u64,
    marker: Marker,
}

struct PendingFeed {
    data: Vec<u8>,
    offset: usize,
    pts: i64,
}

/// Guard wrapper used only when [`NvdecDecoder`] is paired with a custom `Arc<dyn SurfacePool>`
/// rather than [`CudaSurfacePool`]. Defers releasing the inner [`SurfaceGuard`] until `marker`
/// retires (no `KillSwitch`).
struct DeferredCustomGuard {
    inner: Option<SurfaceGuard>,
    reaper: Arc<Reaper<SurfaceGuard>>,
    lanes: Arc<LanePool>,
    gpu: Arc<CudaGpu>,
    marker: Marker,
}

impl Drop for DeferredCustomGuard {
    fn drop(&mut self) {
        let Some(guard) = self.inner.take() else {
            return;
        };
        if self.lanes.reached(self.marker)
            || self.lanes.is_dead()
            || self.gpu.poisoned().is_some()
            || self.gpu.device().failure_domain().is_dead()
        {
            drop(guard);
            return;
        }
        let lanes = Arc::clone(&self.lanes);
        let gpu = Arc::clone(&self.gpu);
        let marker = self.marker;
        self.reaper.push(
            move || {
                lanes.reached(marker)
                    || lanes.is_dead()
                    || gpu.poisoned().is_some()
                    || gpu.device().failure_domain().is_dead()
            },
            guard,
        );
    }
}

enum SurfacePoolHandle {
    Cuda(Arc<CudaSurfacePool>),
    Custom {
        pool: Arc<dyn SurfacePool>,
        reaper: Arc<Reaper<SurfaceGuard>>,
    },
}

impl SurfacePoolHandle {
    fn spec(&self) -> SurfacePoolSpec {
        match self {
            Self::Cuda(pool) => pool.spec(),
            Self::Custom { pool, .. } => pool.spec(),
        }
    }

    fn available(&self) -> usize {
        match self {
            Self::Cuda(pool) => pool.available(),
            Self::Custom { pool, reaper } => {
                if reaper.pending() > 0 {
                    let _ = reaper.reap();
                }
                pool.available()
            }
        }
    }

    fn has_free_slot(&self) -> bool {
        self.available() > 0
    }

    fn try_acquire(&self) -> Option<VideoSurface> {
        match self {
            Self::Cuda(pool) => pool.try_acquire(),
            Self::Custom { pool, reaper } => {
                if reaper.pending() > 0 {
                    let _ = reaper.reap();
                }
                pool.try_acquire()
            }
        }
    }

    fn arm_wake(&self) -> bool {
        match self {
            Self::Cuda(pool) => pool.arm_wake(),
            Self::Custom { pool, reaper } => {
                if reaper.pending() > 0 {
                    let _ = reaper.reap();
                }
                pool.arm_wake()
            }
        }
    }

    fn reap(&self) {
        match self {
            Self::Cuda(pool) => {
                let _ = pool.reap();
            }
            Self::Custom { reaper, .. } => {
                if reaper.pending() > 0 {
                    let _ = reaper.reap();
                }
            }
        }
    }

    fn attach_retirement(
        &self,
        surface: &mut VideoSurface,
        lanes: &Arc<LanePool>,
        gpu: &Arc<CudaGpu>,
        marker: Marker,
    ) {
        match self {
            Self::Cuda(pool) => {
                let _ = pool.attach_retirement(surface.slot, Arc::clone(lanes), marker);
            }
            Self::Custom { reaper, .. } => {
                let inner = std::mem::replace(&mut surface.guard, SurfaceGuard::None);
                surface.guard = SurfaceGuard::Boxed(Box::new(DeferredCustomGuard {
                    inner: Some(inner),
                    reaper: Arc::clone(reaper),
                    lanes: Arc::clone(lanes),
                    gpu: Arc::clone(gpu),
                    marker,
                }));
            }
        }
    }
}

/// State accessed by parser callbacks during `cuvidParseVideoData`.
struct CallbackState {
    cuvid: Arc<NvcuvidLib>,
    gpu: Arc<CudaGpu>,
    config: NvdecConfig,
    pool_spec: SurfacePoolSpec,
    clock: Clock,
    completion_clock: CompletionClock,
    format: Option<VideoFormat>,
    decoder: Option<Arc<DecoderHandle>>,
    stream_format: Option<StreamFormat>,
    decoding: VecDeque<PendingDecode>,
    displayed: VecDeque<DisplayedPicture>,
    status_unsupported: bool,
    callback_error: Option<MediaError>,
}

/// Clears `parse_slot` on drop even if a panic occurs outside the C boundary.
struct ParseSlotGuard<'a>(&'a Cell<*mut CallbackState>);

impl Drop for ParseSlotGuard<'_> {
    fn drop(&mut self) {
        self.0.set(std::ptr::null_mut());
    }
}

/// Lane-native NVIDIA hardware [`VideoDecoder`] backed by `libnvcuvid` and `euhedral-gpu` CUDA
/// lanes.
///
/// Spawns no OS threads, takes no hot-path locks, and performs zero spin-polling. Decoded pictures
/// are copied onto the configured CUDA lane's lent stream and emitted with an `euhedral-gpu`
/// [`Marker`] for zero-copy downstream synchronization.
///
/// Thread safety: `Send`; driven by one owner at a time via `&mut self`.
pub struct NvdecDecoder {
    lanes: Arc<LanePool<CudaQueue>>,
    lanes_query: Arc<LanePool>,
    lane: Arc<CudaQueue>,
    pool: SurfacePoolHandle,
    framing: Option<BitstreamFraming>,
    framing_scratch: Vec<u8>,
    parser: CuVideoParser,
    state: CallbackState,
    // Heap-allocated stable address passed as `CUVIDPARSERPARAMS::pUserData`.
    parse_slot: Box<Cell<*mut CallbackState>>,
    mapped: VecDeque<MappedFrame>,
    pending_feed: Option<PendingFeed>,
    eos_received: bool,
    eos_sent: bool,
    eos_after_feed: bool,
    eos_emitted: bool,
    waiting_for_surface_slot: bool,
}

#[allow(unsafe_code)]
// SAFETY: `NvdecDecoder` has a single owner (`&mut self`); `parser` belongs to the primary CUDA
// context, and `parse_slot` is only non-null synchronously during `cuvidParseVideoData`.
unsafe impl Send for NvdecDecoder {}

impl fmt::Debug for NvdecDecoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NvdecDecoder")
            .field("config", &self.state.config)
            .field("configured", &self.state.format.is_some())
            .field("decoding", &self.state.decoding.len())
            .field("displayed", &self.state.displayed.len())
            .field("mapped", &self.mapped.len())
            .field("eos_received", &self.eos_received)
            .field("waiting_for_surface_slot", &self.waiting_for_surface_slot)
            .finish()
    }
}

impl NvdecDecoder {
    /// Constructs a lane-native [`NvdecDecoder`] writing decoded surfaces into `pool`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `config` is invalid or `lane` is outside `lanes`,
    /// [`MediaError::DeviceLost`] if `gpu` or `lanes` is poisoned/dead, or
    /// [`MediaError::BackendUnavailable`] if `libnvcuvid` cannot be loaded.
    pub fn new(
        gpu: Arc<CudaGpu>,
        lanes: Arc<LanePool<CudaQueue>>,
        lane: LaneId,
        pool: Arc<CudaSurfacePool>,
        clock: Clock,
        config: NvdecConfig,
    ) -> Result<Self, MediaError> {
        Self::build(
            gpu,
            lanes,
            lane,
            SurfacePoolHandle::Cuda(pool),
            clock,
            config,
        )
    }

    /// Constructs a lane-native [`NvdecDecoder`] writing decoded surfaces into a custom
    /// [`SurfacePool`] returning [`SurfaceMemory::DevicePtr`] surfaces on `gpu`'s CUDA context.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `config` is invalid or `lane` is outside `lanes`,
    /// [`MediaError::DeviceLost`] if `gpu` or `lanes` is poisoned/dead, or
    /// [`MediaError::BackendUnavailable`] if `libnvcuvid` cannot be loaded.
    pub fn with_surface_pool(
        gpu: Arc<CudaGpu>,
        lanes: Arc<LanePool<CudaQueue>>,
        lane: LaneId,
        pool: Arc<dyn SurfacePool>,
        clock: Clock,
        config: NvdecConfig,
    ) -> Result<Self, MediaError> {
        Self::build(
            gpu,
            lanes,
            lane,
            SurfacePoolHandle::Custom {
                pool,
                reaper: Arc::new(Reaper::new()),
            },
            clock,
            config,
        )
    }

    fn build(
        gpu: Arc<CudaGpu>,
        lanes: Arc<LanePool<CudaQueue>>,
        lane_id: LaneId,
        pool: SurfacePoolHandle,
        clock: Clock,
        config: NvdecConfig,
    ) -> Result<Self, MediaError> {
        config.validate()?;
        let completion_clock = CompletionClock::new(config.clock_config)?;
        let lane = lanes
            .lane(lane_id)
            .map_err(|err| MediaError::InvalidConfig(err.to_string()))?
            .clone();
        if gpu.poisoned().is_some() || gpu.device().failure_domain().is_dead() || lanes.is_dead() {
            return Err(MediaError::DeviceLost(
                "cannot create NVDEC decoder on a poisoned or dead GPU".into(),
            ));
        }
        let cuvid = NvcuvidLib::shared()?;
        let lanes_query = lanes.as_queues();
        let pool_spec = pool.spec();

        Ok(Self {
            lanes,
            lanes_query,
            lane,
            pool,
            framing: None,
            framing_scratch: Vec::new(),
            parser: std::ptr::null_mut(),
            state: CallbackState {
                cuvid,
                gpu,
                config,
                pool_spec,
                clock,
                completion_clock,
                format: None,
                decoder: None,
                stream_format: None,
                decoding: VecDeque::with_capacity(config.max_queued_decodes + 1),
                displayed: VecDeque::with_capacity(8),
                status_unsupported: false,
                callback_error: None,
            },
            parse_slot: Box::new(Cell::new(std::ptr::null_mut())),
            mapped: VecDeque::with_capacity(config.output_surfaces as usize),
            pending_feed: None,
            eos_received: false,
            eos_sent: false,
            eos_after_feed: false,
            eos_emitted: false,
            waiting_for_surface_slot: false,
        })
    }

    /// Returns the last configured [`VideoFormat`], if any.
    #[inline]
    pub fn configured_format(&self) -> Option<&VideoFormat> {
        self.state.format.as_ref()
    }

    /// Returns the number of currently mapped NVDEC output surfaces awaiting stream copy completion.
    #[inline]
    pub fn mapped_in_flight(&self) -> usize {
        self.mapped.len()
    }

    /// Returns `true` when `cuvidGetDecodeStatus` returned `CUDA_ERROR_NOT_SUPPORTED` and
    /// completion pacing fell back to [`CompletionClock`].
    #[inline]
    pub fn using_completion_clock_fallback(&self) -> bool {
        self.state.status_unsupported
    }

    #[inline]
    fn is_poisoned(&self) -> bool {
        self.state.gpu.poisoned().is_some()
            || self.state.gpu.device().failure_domain().is_dead()
            || self.lanes.is_dead()
    }

    #[inline]
    fn check_alive(&self) -> Result<(), MediaError> {
        if self.is_poisoned() {
            return Err(MediaError::DeviceLost(
                "NVDEC GPU context is poisoned or declared dead".into(),
            ));
        }
        Ok(())
    }

    fn has_spare_decode_surface(&self) -> bool {
        match self.state.stream_format {
            Some(fmt) => {
                let spare = fmt.surfaces.saturating_sub(fmt.min_surfaces);
                spare == 0 || (self.state.displayed.len() as u32) + 1 < spare
            }
            None => true,
        }
    }

    fn can_accept_packet(&self) -> bool {
        !self.is_poisoned()
            && self.state.format.is_some()
            && !self.eos_received
            && self.pending_feed.is_none()
            && self.state.decoding.len() < self.state.config.max_queued_decodes
            && self.has_spare_decode_surface()
    }

    fn create_parser(&mut self, codec: CudaVideoCodec) -> Result<CuVideoParser, MediaError> {
        let mut params = CuvidParserParams {
            codec_type: codec,
            // Overridden by the sequence callback return value.
            max_num_decode_surfaces: 1,
            // Timestamps are passed through verbatim as opaque i64 ticks.
            clock_rate: 1_000_000_000,
            error_threshold: 100,
            max_display_delay: 0,
            user_data: std::ptr::from_ref::<Cell<*mut CallbackState>>(&*self.parse_slot)
                .cast_mut()
                .cast::<c_void>(),
            sequence_callback: Some(sequence_callback),
            decode_picture: Some(decode_callback),
            display_picture: Some(display_callback),
            ..CuvidParserParams::default()
        };
        let mut parser: CuVideoParser = std::ptr::null_mut();
        let _ctx = self
            .state
            .gpu
            .device()
            .enter()
            .map_err(cuda_error_to_media)?;
        #[allow(unsafe_code)]
        // SAFETY: `params` is valid and `user_data` points to `self.parse_slot`, which stays at a
        // stable heap address until after `cuvidDestroyVideoParser`.
        let code = unsafe { (self.state.cuvid.fns.create_video_parser)(&mut parser, &mut params) };
        check_cuvid(&self.state.gpu, "cuvidCreateVideoParser", code)?;
        Ok(parser)
    }

    fn destroy_parser(&mut self) {
        if self.parser.is_null() {
            return;
        }
        let parser = self.parser;
        self.parser = std::ptr::null_mut();
        if self.is_poisoned() {
            return;
        }
        if let Ok(_ctx) = self.state.gpu.device().enter() {
            #[allow(unsafe_code)]
            // SAFETY: `parser` came from `cuvidCreateVideoParser` and is not inside a parse call.
            unsafe {
                (self.state.cuvid.fns.destroy_video_parser)(parser);
            }
        }
    }

    fn ensure_parser(&mut self) -> Result<(), MediaError> {
        if !self.parser.is_null() {
            return Ok(());
        }
        let format =
            self.state.format.as_ref().ok_or_else(|| {
                MediaError::InvalidConfig("nvdec decoder is not configured".into())
            })?;
        let codec = codec_to_cuda(format.codec)?;
        let parser = self.create_parser(codec)?;
        self.parser = parser;
        let headers = self
            .framing
            .as_ref()
            .map(|f| f.headers().to_vec())
            .unwrap_or_default();
        if !headers.is_empty() {
            self.parse_chunk(&headers, 0, 0)?;
        }
        Ok(())
    }

    fn parse_chunk(
        &mut self,
        payload: &[u8],
        flags: CuVideoPacketFlags,
        pts: i64,
    ) -> Result<(), MediaError> {
        self.check_alive()?;
        if self.parser.is_null() {
            return Err(MediaError::InvalidConfig(
                "nvdec parser is not initialized".into(),
            ));
        }
        let payload_len = c_ulong::try_from(payload.len()).map_err(|_| {
            MediaError::InvalidConfig(format!(
                "packet slice length {} overflows CUVIDSOURCEDATAPACKET::payload_size",
                payload.len()
            ))
        })?;
        let mut pkt = CuvidSourceDataPacket {
            flags: flags as c_ulong,
            payload_size: payload_len,
            payload: if payload.is_empty() {
                std::ptr::null()
            } else {
                payload.as_ptr()
            },
            timestamp: pts,
        };
        let parser = self.parser;
        let parse_fn = self.state.cuvid.fns.parse_video_data;
        let device = Arc::clone(self.state.gpu.device());
        let _ctx = device.enter().map_err(cuda_error_to_media)?;

        self.state.callback_error = None;
        self.parse_slot.set(std::ptr::from_mut(&mut self.state));
        let _reset = ParseSlotGuard(&self.parse_slot);

        #[allow(unsafe_code)]
        // SAFETY: `parser` is live, `pkt.payload` outlives the call, `parse_slot` holds exclusive
        // access to `self.state` while callbacks run synchronously on this thread, and `_reset`
        // clears the slot before `self.state` is accessed again.
        let code = unsafe { parse_fn(parser, &mut pkt) };
        drop(_reset);
        drop(_ctx);

        if let Some(err) = self.state.callback_error.take() {
            return Err(err);
        }
        if code != CUDA_SUCCESS {
            return Err(classify_parse_error(
                &self.state.gpu,
                "cuvidParseVideoData",
                code,
            ));
        }
        Ok(())
    }

    fn feed_pending_slice(&mut self) -> Result<(), MediaError> {
        let Some(mut pending) = self.pending_feed.take() else {
            return Ok(());
        };
        let remaining = pending.data.len().saturating_sub(pending.offset);
        let is_last = remaining <= self.state.config.parse_slice_bytes;
        if is_last
            && pending.offset > 0
            && self.state.decoding.len() >= self.state.config.max_queued_decodes
        {
            self.pending_feed = Some(pending);
            return Ok(());
        }
        let end = if is_last {
            pending.data.len()
        } else {
            pending.offset + self.state.config.parse_slice_bytes
        };
        let mut flags = 0;
        if pending.offset == 0 {
            flags |= CUVID_PKT_TIMESTAMP;
        }
        if is_last {
            flags |= CUVID_PKT_ENDOFPICTURE;
        }
        let parsed = self.parse_chunk(&pending.data[pending.offset..end], flags, pending.pts);
        pending.offset = end;
        if !is_last && parsed.is_ok() {
            self.pending_feed = Some(pending);
            return Ok(());
        }
        parsed?;
        if self.eos_after_feed {
            self.eos_after_feed = false;
            if !self.eos_sent {
                self.parse_chunk(&[], CUVID_PKT_ENDOFSTREAM, 0)?;
                self.eos_sent = true;
            }
        }
        Ok(())
    }

    fn poll_surface_status(
        state: &mut CallbackState,
        decoder: &DecoderHandle,
        surface: c_int,
    ) -> Result<CuvidDecodeStatus, MediaError> {
        if state.status_unsupported {
            let now = state.clock.now();
            let ready = state
                .decoding
                .iter()
                .find(|entry| entry.surface == surface)
                .is_none_or(|entry| entry.due_at <= now);
            return Ok(if ready {
                CUVID_DECODE_STATUS_SUCCESS
            } else {
                CUVID_DECODE_STATUS_IN_PROGRESS
            });
        }
        let _ctx = state.gpu.device().enter().map_err(cuda_error_to_media)?;
        let mut status = CuvidGetDecodeStatus::default();
        #[allow(unsafe_code)]
        // SAFETY: `decoder.handle` is live, `surface` came from the parser, `status` is a valid
        // out pointer, and the primary context is current.
        let code =
            unsafe { (state.cuvid.fns.get_decode_status)(decoder.handle, surface, &mut status) };
        if code == CUDA_ERROR_NOT_SUPPORTED {
            state.status_unsupported = true;
            let now = state.clock.now();
            let ready = state
                .decoding
                .iter()
                .find(|entry| entry.surface == surface)
                .is_none_or(|entry| entry.due_at <= now);
            return Ok(if ready {
                CUVID_DECODE_STATUS_SUCCESS
            } else {
                CUVID_DECODE_STATUS_IN_PROGRESS
            });
        }
        check_cuvid(&state.gpu, "cuvidGetDecodeStatus", code)?;
        Ok(status.decode_status)
    }

    fn retire_decodes(&mut self) -> Result<(), MediaError> {
        let Some(decoder) = self.state.decoder.clone() else {
            self.state.decoding.clear();
            return Ok(());
        };
        while let Some(front) = self.state.decoding.front().copied() {
            let status = Self::poll_surface_status(&mut self.state, &decoder, front.surface)?;
            if status == CUVID_DECODE_STATUS_IN_PROGRESS {
                break;
            }
            self.state.decoding.pop_front();
        }
        Ok(())
    }

    fn reap_mapped(&mut self) -> Result<(), MediaError> {
        self.pool.reap();
        if self.is_poisoned() {
            // Skip all driver unmap calls when the GPU context is poisoned or dead.
            self.mapped.clear();
            return Ok(());
        }
        while let Some(front) = self.mapped.front() {
            if !(self.lanes.reached(front.marker) || self.lanes.is_dead()) {
                break;
            }
            let Some(done) = self.mapped.pop_front() else {
                break;
            };
            if self.is_poisoned() || done.decoder.is_poisoned() {
                continue;
            }
            let _ctx = self
                .state
                .gpu
                .device()
                .enter()
                .map_err(cuda_error_to_media)?;
            #[allow(unsafe_code)]
            // SAFETY: `done.dev_ptr` was mapped from `done.decoder.handle`, the lane marker
            // covering all copies reading it has retired, and the primary context is current.
            let code = unsafe {
                (self.state.cuvid.fns.unmap_video_frame)(done.decoder.handle, done.dev_ptr)
            };
            check_cuvid(&self.state.gpu, "cuvidUnmapVideoFrame64", code)?;
        }
        Ok(())
    }

    fn emit_ready(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.waiting_for_surface_slot = false;
        while let Some(head) = self.state.displayed.front().copied() {
            let Some(decoder) = self.state.decoder.clone() else {
                break;
            };
            if head.overwritten {
                self.state.displayed.pop_front();
                out.push(DecodeOutput::Corrupt(Timestamp(head.pts)));
                continue;
            }
            let status = Self::poll_surface_status(&mut self.state, &decoder, head.surface)?;
            if status == CUVID_DECODE_STATUS_IN_PROGRESS {
                break;
            }
            if status == CUVID_DECODE_STATUS_ERROR || status == CUVID_DECODE_STATUS_INVALID {
                self.state.displayed.pop_front();
                out.push(DecodeOutput::Corrupt(Timestamp(head.pts)));
                continue;
            }
            // CUVID_DECODE_STATUS_SUCCESS or CUVID_DECODE_STATUS_ERROR_CONCEALED: map and copy.
            let _ = status == CUVID_DECODE_STATUS_ERROR_CONCEALED;

            if self.mapped.len() >= self.state.config.output_surfaces as usize {
                break;
            }
            if !self.pool.has_free_slot() {
                self.waiting_for_surface_slot = true;
                break;
            }
            let Some(mut surface) = self.pool.try_acquire() else {
                self.waiting_for_surface_slot = true;
                break;
            };

            match self.map_and_copy(&decoder, head, &mut surface)? {
                Some(marker) => {
                    self.state.displayed.pop_front();
                    out.push(DecodeOutput::Picture(DecodedPicture {
                        pts: Timestamp(head.pts),
                        surface,
                        ready: Some(marker),
                    }));
                }
                None => {
                    // Marker ring on the CUDA lane is full; drop surface to return slot and retry
                    // on the next `advance`.
                    drop(surface);
                    break;
                }
            }
        }
        Ok(())
    }

    fn map_and_copy(
        &mut self,
        decoder: &Arc<DecoderHandle>,
        head: DisplayedPicture,
        surface: &mut VideoSurface,
    ) -> Result<Option<Marker>, MediaError> {
        let stream_fmt = self.state.stream_format.ok_or_else(|| {
            MediaError::InvalidConfig("nvdec stream format unavailable for frame copy".into())
        })?;
        let SurfaceMemory::DevicePtr(dst_base) = surface.memory else {
            return Err(MediaError::Unsupported(
                "nvdec requires a SurfacePool providing SurfaceMemory::DevicePtr surfaces".into(),
            ));
        };
        let planes = surface.layout.pitched.planes();
        if planes.len() < 2 {
            return Err(MediaError::InvalidConfig(format!(
                "nvdec semi-planar output requires 2 surface planes, got {}",
                planes.len()
            )));
        }
        let y_plane = planes[0];
        let uv_plane = planes[1];
        let copy_row_bytes = usize::try_from(stream_fmt.width * stream_fmt.bytes_per_sample)
            .map_err(|_| MediaError::InvalidConfig("row byte width overflows usize".into()))?;
        let y_rows = stream_fmt.height as usize;
        let uv_rows = stream_fmt.height.div_ceil(2) as usize;
        if y_plane.row_bytes() < copy_row_bytes as u64
            || y_plane.rows() < y_rows as u64
            || uv_plane.row_bytes() < copy_row_bytes as u64
            || uv_plane.rows() < uv_rows as u64
        {
            return Err(MediaError::InvalidConfig(format!(
                "surface slot {} layout ({}x{}) is smaller than decoded frame ({}x{})",
                surface.slot,
                surface.layout.width,
                surface.layout.height,
                stream_fmt.width,
                stream_fmt.height
            )));
        }

        let map_fn = self.state.cuvid.fns.map_video_frame;
        let dec_handle = decoder.handle;
        let gpu = Arc::clone(&self.state.gpu);
        let status_unsupported = self.state.status_unsupported;
        let map_start = status_unsupported.then(|| self.state.clock.now());
        let mut map_error: Option<MediaError> = None;

        let submitted = self.lane.submit_marked(|q| {
            let raw_stream = q.raw_stream().ok_or_else(|| {
                GpuError::Invalid("CUDA lane did not lend a raw stream for NVDEC copy".into())
            })?;
            let mut proc_params = CuvidProcParams {
                progressive_frame: c_int::from(head.progressive),
                top_field_first: c_int::from(head.top_field_first),
                output_stream: raw_stream.as_raw(),
                ..CuvidProcParams::default()
            };
            let mut mapped_ptr: u64 = 0;
            let mut src_pitch: u32 = 0;
            #[allow(unsafe_code)]
            // SAFETY: `dec_handle` is live, `head.surface` is a completed decode surface,
            // `raw_stream` is the lane's lent CUDA stream under exclusive SubmitGate access, and
            // `CudaQueue::submit_marked` has already made the primary CUDA context current.
            let code = unsafe {
                map_fn(
                    dec_handle,
                    head.surface,
                    &mut mapped_ptr,
                    &mut src_pitch,
                    &mut proc_params,
                )
            };
            if code != CUDA_SUCCESS {
                map_error = Some(cuvid_error(&gpu, "cuvidMapVideoFrame64", code));
                return Err(GpuError::Call {
                    call: "cuvidMapVideoFrame64",
                    code,
                    name: format!("cuvidMapVideoFrame64 failed ({code})"),
                });
            }
            let src_pitch_usize = src_pitch as usize;
            let chroma_offset = u64::from(src_pitch) * u64::from((stream_fmt.height + 1) & !1);
            #[allow(unsafe_code)]
            // SAFETY: `mapped_ptr` is a live NVDEC mapped frame and `dst_base` is a live acquired
            // device surface; both remain live until the returned marker retires (the mapped frame
            // is held in `self.mapped` and the surface has its retirement attached to the same
            // marker).
            unsafe {
                q.copy_pitched_on_device(
                    dst_base + y_plane.offset(),
                    y_plane.pitch() as usize,
                    mapped_ptr,
                    src_pitch_usize,
                    copy_row_bytes,
                    y_rows,
                )?;
                q.copy_pitched_on_device(
                    dst_base + uv_plane.offset(),
                    uv_plane.pitch() as usize,
                    mapped_ptr + chroma_offset,
                    src_pitch_usize,
                    copy_row_bytes,
                    uv_rows,
                )?;
            }
            Ok(mapped_ptr)
        });

        match submitted {
            Ok((mapped_ptr, marker)) => {
                if let Some(start) = map_start {
                    let elapsed = self.state.clock.now().saturating_duration_since(start);
                    self.state.completion_clock.observed(elapsed);
                }
                self.pool
                    .attach_retirement(surface, &self.lanes_query, &self.state.gpu, marker);
                self.mapped.push_back(MappedFrame {
                    decoder: Arc::clone(decoder),
                    dev_ptr: mapped_ptr,
                    marker,
                });
                Ok(Some(marker))
            }
            Err(GpuError::Busy) => Ok(None),
            Err(err) => {
                if let Some(media_err) = map_error {
                    return Err(media_err);
                }
                Err(gpu_error_to_media(err))
            }
        }
    }

    fn resync_parser(&mut self) -> bool {
        if self.parser.is_null()
            || self.is_poisoned()
            || self.pending_feed.as_ref().is_some_and(|f| f.offset > 0)
        {
            return false;
        }
        if !self.eos_sent && self.parse_chunk(&[], CUVID_PKT_ENDOFSTREAM, 0).is_err() {
            return false;
        }
        let headers = self
            .framing
            .as_ref()
            .map(|f| f.headers().to_vec())
            .unwrap_or_default();
        self.parse_chunk(&headers, CUVID_PKT_DISCONTINUITY, 0)
            .is_ok()
    }
}

impl Drop for NvdecDecoder {
    fn drop(&mut self) {
        if self.is_poisoned() {
            // Skip all driver calls (unmap, destroy parser, destroy decoder) on poisoned context.
            self.mapped.clear();
            self.parser = std::ptr::null_mut();
            self.state.decoder = None;
            return;
        }

        let _ = self.reap_mapped();

        if !self.mapped.is_empty() {
            let remaining: Vec<MappedFrame> = self.mapped.drain(..).collect();
            let cuvid = Arc::clone(&self.state.cuvid);
            let gpu = Arc::clone(&self.state.gpu);
            // Defer unmapping remaining in-flight frames (and dropping their `Arc<DecoderHandle>`)
            // so `cuvidDestroyDecoder` never runs while copies are still in flight.
            self.state
                .gpu
                .device()
                .defer_or_run(Place::Device, 0, move |device| {
                    if gpu.poisoned().is_some() || device.failure_domain().is_dead() {
                        return;
                    }
                    if let Ok(_ctx) = device.enter() {
                        for frame in remaining {
                            if !frame.decoder.is_poisoned() {
                                #[allow(unsafe_code)]
                                // SAFETY: deferred teardown on a healthy device with context
                                // current; unmaps before `frame.decoder` drops.
                                unsafe {
                                    (cuvid.fns.unmap_video_frame)(
                                        frame.decoder.handle,
                                        frame.dev_ptr,
                                    );
                                }
                            }
                        }
                    }
                });
        }

        // Destroy the parser before `self.parse_slot` drops.
        self.destroy_parser();
    }
}

impl VideoDecoder for NvdecDecoder {
    fn configure(&mut self, format: &VideoFormat) -> Result<(), MediaError> {
        format.validate()?;
        self.check_alive()?;
        let cuda_codec = codec_to_cuda(format.codec)?;
        let output_format = pixel_format_to_cuda(format.pixel_format)?;

        let spec = self.pool.spec();
        if spec.pixel_format != format.pixel_format {
            return Err(MediaError::InvalidConfig(format!(
                "surface pool pixel format {:?} does not match video format {:?}",
                spec.pixel_format, format.pixel_format
            )));
        }
        if spec.width < format.width || spec.height < format.height {
            return Err(MediaError::InvalidConfig(format!(
                "surface pool dimensions {}x{} are smaller than video format {}x{}",
                spec.width, spec.height, format.width, format.height
            )));
        }

        let framing = BitstreamFraming::new(format.codec, &format.codec_config)?;
        let bit_depth: u8 = match format.pixel_format {
            PixelFormat::P010 => 10,
            PixelFormat::Nv12 => 8,
            other => {
                return Err(MediaError::Unsupported(format!(
                    "nvdec does not support pixel format {other:?}"
                )));
            }
        };

        // Check hardware capabilities before mutating existing decoder state (refusal contract).
        query_decoder_caps(
            &self.state.cuvid,
            &self.state.gpu,
            cuda_codec,
            bit_depth,
            output_format,
            format.width,
            format.height,
        )?;

        // Commit new configuration cleanly.
        self.destroy_parser();
        let _ = self.reap_mapped();
        self.state.decoder = None;
        self.state.stream_format = None;
        self.state.decoding.clear();
        self.state.displayed.clear();
        self.state.status_unsupported = false;
        self.state.callback_error = None;
        self.pending_feed = None;
        self.eos_received = false;
        self.eos_sent = false;
        self.eos_after_feed = false;
        self.eos_emitted = false;
        self.waiting_for_surface_slot = false;
        self.state.completion_clock.restart();
        if let Some(interval) = format.rate.frame_interval() {
            self.state.completion_clock.set_interval(interval);
        }

        self.state.format = Some(format.clone());
        self.framing = Some(framing);
        self.ensure_parser()?;
        Ok(())
    }

    fn probe(&mut self) -> DecodeProbe {
        if self.is_poisoned() || self.state.format.is_none() {
            return DecodeProbe {
                hardware_ready: false,
                room: false,
            };
        }

        let unmap_ready = self
            .mapped
            .front()
            .is_some_and(|m| self.lanes.reached(m.marker) || self.lanes.is_dead());

        let decode_ready = match (
            self.state.decoder.clone(),
            self.state.decoding.front().copied(),
        ) {
            (Some(decoder), Some(front)) => {
                Self::poll_surface_status(&mut self.state, &decoder, front.surface)
                    .is_ok_and(|status| status != CUVID_DECODE_STATUS_IN_PROGRESS)
            }
            _ => false,
        };

        let emit_ready = if let (Some(decoder), Some(head)) = (
            self.state.decoder.clone(),
            self.state.displayed.front().copied(),
        ) {
            if head.overwritten {
                true
            } else {
                let status_done =
                    Self::poll_surface_status(&mut self.state, &decoder, head.surface)
                        .is_ok_and(|status| status != CUVID_DECODE_STATUS_IN_PROGRESS);
                status_done
                    && self.mapped.len() < self.state.config.output_surfaces as usize
                    && self.pool.has_free_slot()
            }
        } else {
            false
        };

        let slice_ready = self.pending_feed.as_ref().is_some_and(|pending| {
            let is_last = pending.data.len().saturating_sub(pending.offset)
                <= self.state.config.parse_slice_bytes;
            !is_last
                || pending.offset == 0
                || self.state.decoding.len() < self.state.config.max_queued_decodes
        });

        let eos_ready = self.eos_received
            && !self.eos_emitted
            && self.pending_feed.is_none()
            && self.state.displayed.is_empty()
            && self.state.decoding.is_empty();

        DecodeProbe {
            hardware_ready: unmap_ready || decode_ready || emit_ready || slice_ready || eos_ready,
            room: self.can_accept_packet(),
        }
    }

    fn feed(
        &mut self,
        packet: EncodedPacket,
        _out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        if let Err(err) = self.check_alive() {
            return Err((packet, err));
        }
        if self.state.format.is_none() {
            return Err((
                packet,
                MediaError::InvalidConfig("nvdec decoder is not configured".into()),
            ));
        }
        if self.eos_received {
            return Err((packet, MediaError::EndOfStream));
        }
        if !self.can_accept_packet() {
            return Err((packet, MediaError::Busy));
        }

        // Convert container framing (if length-prefixed) before touching parser state so any
        // corrupt sample returns `packet` untouched.
        let use_scratch = if let Some(framing) = &self.framing {
            if framing.length_size().is_some() {
                if let Err(err) = framing.sample(packet.data.as_slice(), &mut self.framing_scratch)
                {
                    return Err((packet, err));
                }
                true
            } else {
                false
            }
        } else {
            false
        };

        if let Err(err) = self.ensure_parser() {
            return Err((packet, err));
        }

        let payload_len = if use_scratch {
            self.framing_scratch.len()
        } else {
            packet.data.len()
        };

        if payload_len <= self.state.config.parse_slice_bytes {
            let flags = CUVID_PKT_TIMESTAMP | CUVID_PKT_ENDOFPICTURE;
            let result = if use_scratch {
                let bytes = std::mem::take(&mut self.framing_scratch);
                let res = self.parse_chunk(&bytes, flags, packet.pts.ticks());
                self.framing_scratch = bytes;
                res
            } else {
                self.parse_chunk(packet.data.as_slice(), flags, packet.pts.ticks())
            };
            if let Err(err) = result {
                return Err((packet, err));
            }
            return Ok(());
        }

        // Split oversized packets into bounded slices across visits.
        let data = if use_scratch {
            std::mem::take(&mut self.framing_scratch)
        } else {
            packet.data.as_slice().to_vec()
        };
        self.pending_feed = Some(PendingFeed {
            data,
            offset: 0,
            pts: packet.pts.ticks(),
        });
        if let Err(err) = self.feed_pending_slice() {
            self.pending_feed = None;
            return Err((packet, err));
        }
        Ok(())
    }

    fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.check_alive()?;
        if self.state.format.is_none() {
            return Err(MediaError::InvalidConfig(
                "nvdec decoder is not configured".into(),
            ));
        }
        self.eos_received = true;
        if self.pending_feed.is_some() {
            self.eos_after_feed = true;
        } else if !self.eos_sent {
            self.ensure_parser()?;
            self.parse_chunk(&[], CUVID_PKT_ENDOFSTREAM, 0)?;
            self.eos_sent = true;
        }
        self.advance(out)
    }

    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.check_alive()?;
        self.reap_mapped()?;
        self.retire_decodes()?;
        self.feed_pending_slice()?;
        self.retire_decodes()?;
        self.emit_ready(out)?;

        if self.eos_received
            && self.eos_sent
            && !self.eos_emitted
            && self.pending_feed.is_none()
            && self.state.displayed.is_empty()
            && self.state.decoding.is_empty()
        {
            self.eos_emitted = true;
            out.push(DecodeOutput::EndOfStream);
        }
        Ok(())
    }

    fn waits(&self) -> DecodeWaits {
        DecodeWaits {
            decode_submitted_at: self.state.decoding.front().map(|d| d.submitted_at),
            copies_in_flight: !self.mapped.is_empty() || !self.state.decoding.is_empty(),
            waiting_for_surface_slot: self.waiting_for_surface_slot,
        }
    }

    #[inline]
    fn available_surface_slots(&self) -> usize {
        self.pool.available()
    }

    #[inline]
    fn arm_slot_wake(&mut self) -> bool {
        self.pool.arm_wake()
    }

    fn flush(&mut self) {
        let _ = self.reap_mapped();
        let _ = self.retire_decodes();

        if !self.resync_parser() {
            self.destroy_parser();
        }
        self.state.displayed.clear();
        self.state.callback_error = None;
        self.state.completion_clock.restart();
        self.pending_feed = None;
        self.eos_received = false;
        self.eos_sent = false;
        self.eos_after_feed = false;
        self.eos_emitted = false;
        self.waiting_for_surface_slot = false;
    }
}

/// Runs a parser callback body without ever allowing a Rust panic to unwind across FFI.
fn guarded_callback(user: *mut c_void, f: impl FnOnce(&mut CallbackState) -> c_int) -> c_int {
    if user.is_null() {
        return 0;
    }
    #[allow(unsafe_code)]
    // SAFETY: `user` is `NvdecDecoder::parse_slot`, a live heap cell set exclusively during
    // `cuvidParseVideoData`.
    let state_ptr = unsafe { &*user.cast::<Cell<*mut CallbackState>>() }.get();
    if state_ptr.is_null() {
        return 0;
    }
    #[allow(unsafe_code)]
    // SAFETY: `state_ptr` is exclusively borrowed for the duration of `cuvidParseVideoData` on
    // this thread, and callbacks run sequentially on this thread.
    let state = unsafe { &mut *state_ptr };
    match catch_unwind(AssertUnwindSafe(|| f(state))) {
        Ok(result) => result,
        Err(_) => {
            state.callback_error = Some(MediaError::Driver {
                call: "cuvidParseVideoData",
                code: -1,
                message: "nvdec parser callback panicked".into(),
            });
            0
        }
    }
}

#[allow(unsafe_code)]
unsafe extern "system" fn sequence_callback(
    user: *mut c_void,
    format: *mut CuVideoFormat,
) -> c_int {
    guarded_callback(user, |st| {
        if format.is_null() {
            return 0;
        }
        // SAFETY: the parser passes a valid `CuVideoFormat` pointer for the callback duration.
        let fmt = unsafe { &*format };
        match on_sequence(st, fmt) {
            Ok(surfaces) => surfaces as c_int,
            Err(err) => {
                st.callback_error = Some(err);
                0
            }
        }
    })
}

#[allow(unsafe_code)]
unsafe extern "system" fn decode_callback(
    user: *mut c_void,
    picture: *mut CuvidPicParams,
) -> c_int {
    guarded_callback(user, |st| {
        let Some(decoder) = st.decoder.clone() else {
            st.callback_error = Some(MediaError::Corrupt(
                "nvdec received a picture before any sequence header".into(),
            ));
            return 0;
        };
        if picture.is_null() {
            return 0;
        }
        // SAFETY: the parser passes a valid `CUVIDPICPARAMS` pointer whose `CurrPicIdx` field is
        // at offset 8.
        let surface = unsafe { (*picture).curr_pic_idx };
        if let Some(waiting) = st
            .displayed
            .iter_mut()
            .find(|d| d.surface == surface && !d.overwritten)
        {
            waiting.overwritten = true;
        }
        // SAFETY: `decoder.handle` is live, `picture` is valid for the callback, and the primary
        // CUDA context is current (`parse_chunk` entered it).
        let code = unsafe { (st.cuvid.fns.decode_picture)(decoder.handle, picture) };
        decoder.decodes.fetch_add(1, Ordering::Relaxed);
        if code != CUDA_SUCCESS {
            st.callback_error = Some(classify_parse_error(&st.gpu, "cuvidDecodePicture", code));
            return 0;
        }
        let now = st.clock.now();
        let due_at = st.completion_clock.submitted(now);
        st.decoding.push_back(PendingDecode {
            surface,
            submitted_at: now,
            due_at,
        });
        1
    })
}

#[allow(unsafe_code)]
unsafe extern "system" fn display_callback(
    user: *mut c_void,
    info: *mut CuvidParserDispInfo,
) -> c_int {
    guarded_callback(user, |st| {
        if info.is_null() {
            return 1;
        }
        // SAFETY: the parser passes a valid `CUVIDPARSERDISPINFO` pointer for the callback.
        let disp = unsafe { &*info };
        st.displayed.push_back(DisplayedPicture {
            surface: disp.picture_index,
            pts: disp.timestamp,
            progressive: disp.progressive_frame != 0,
            top_field_first: disp.top_field_first != 0,
            overwritten: false,
        });
        1
    })
}

fn on_sequence(st: &mut CallbackState, fmt: &CuVideoFormat) -> Result<u32, MediaError> {
    if fmt.chroma_format != CUDA_VIDEO_CHROMA_FORMAT_420 {
        return Err(MediaError::Unsupported(format!(
            "nvdec chroma format {} is unsupported (only 4:2:0 is supported)",
            fmt.chroma_format
        )));
    }
    let bit_depth = fmt.bit_depth_luma_minus8.saturating_add(8);
    if bit_depth > 10 {
        return Err(MediaError::Unsupported(format!(
            "nvdec {bit_depth}-bit stream is unsupported (only 8-bit and 10-bit are supported)"
        )));
    }
    let area = fmt.display_area;
    let disp_w = (area.right - area.left).max(0) as u32;
    let disp_h = (area.bottom - area.top).max(0) as u32;
    let (width, height, display) = if disp_w > 0 && disp_h > 0 {
        (
            disp_w,
            disp_h,
            (area.left, area.top, area.right, area.bottom),
        )
    } else {
        (
            fmt.coded_width,
            fmt.coded_height,
            (0, 0, fmt.coded_width as i32, fmt.coded_height as i32),
        )
    };
    if width == 0 || height == 0 {
        return Err(MediaError::Corrupt(format!(
            "nvdec sequence header reported zero dimensions ({width}x{height})"
        )));
    }
    let configured = st
        .format
        .as_ref()
        .ok_or_else(|| MediaError::InvalidConfig("nvdec decoder is not configured".into()))?;
    let expected_10bit = configured.pixel_format == PixelFormat::P010;
    if (bit_depth > 8) != expected_10bit {
        return Err(MediaError::InvalidConfig(format!(
            "nvdec stream is {bit_depth}-bit, but decoder was configured for {:?}",
            configured.pixel_format
        )));
    }
    if width > st.pool_spec.width || height > st.pool_spec.height {
        return Err(MediaError::InvalidConfig(format!(
            "nvdec stream dimensions {width}x{height} exceed surface pool {}x{}",
            st.pool_spec.width, st.pool_spec.height
        )));
    }

    let min_surfaces = u32::from(fmt.min_num_decode_surfaces).max(1);
    let output_format = if bit_depth > 8 {
        CUDA_VIDEO_SURFACE_FORMAT_P016
    } else {
        CUDA_VIDEO_SURFACE_FORMAT_NV12
    };

    if let Some(existing) = st.stream_format {
        let unused = st
            .decoder
            .as_ref()
            .is_none_or(|d| d.decodes.load(Ordering::Relaxed) == 0);
        let fits = existing.codec == fmt.codec
            && existing.bit_depth == bit_depth
            && fmt.coded_width <= existing.max_width
            && fmt.coded_height <= existing.max_height
            && min_surfaces <= existing.surfaces;
        if fits
            && (existing.coded_width, existing.coded_height) == (fmt.coded_width, fmt.coded_height)
            && existing.display == display
        {
            st.stream_format = Some(StreamFormat {
                min_surfaces,
                ..existing
            });
            return Ok(existing.surfaces);
        }
        if fits {
            let decoder = st
                .decoder
                .clone()
                .ok_or_else(|| MediaError::InvalidConfig("nvdec decoder handle missing".into()))?;
            let mut reconfig = CuvidReconfigureDecoderInfo {
                width: fmt.coded_width,
                height: fmt.coded_height,
                target_width: width,
                target_height: height,
                num_decode_surfaces: existing.surfaces,
                display_area: CuvidShortRect {
                    left: display.0 as i16,
                    top: display.1 as i16,
                    right: display.2 as i16,
                    bottom: display.3 as i16,
                },
                ..CuvidReconfigureDecoderInfo::default()
            };
            #[allow(unsafe_code)]
            // SAFETY: `decoder.handle` is live, `reconfig` is within max dimensions, and the
            // primary CUDA context is current (`parse_chunk` entered it).
            let code = unsafe { (st.cuvid.fns.reconfigure_decoder)(decoder.handle, &mut reconfig) };
            check_cuvid(&st.gpu, "cuvidReconfigureDecoder", code)?;
            st.stream_format = Some(StreamFormat {
                coded_width: fmt.coded_width,
                coded_height: fmt.coded_height,
                width,
                height,
                display,
                min_surfaces,
                ..existing
            });
            return Ok(existing.surfaces);
        }
        if !unused {
            return Err(MediaError::Unsupported(
                "nvdec stream changed beyond active decoder limits; call configure() to rebuild"
                    .into(),
            ));
        }
        st.decoder = None;
        st.stream_format = None;
    }

    query_decoder_caps(
        &st.cuvid,
        &st.gpu,
        fmt.codec,
        bit_depth,
        output_format,
        fmt.coded_width,
        fmt.coded_height,
    )?;

    let surfaces = min_surfaces
        .saturating_add(st.config.extra_decode_surfaces)
        .clamp(min_surfaces, MAX_DECODE_SURFACES);
    let mut create = CuvidDecodeCreateInfo {
        width: fmt.coded_width as c_ulong,
        height: fmt.coded_height as c_ulong,
        num_decode_surfaces: surfaces as c_ulong,
        codec_type: fmt.codec,
        chroma_format: fmt.chroma_format,
        creation_flags: CUDA_VIDEO_CREATE_PREFER_CUVID as c_ulong,
        bit_depth_minus8: c_ulong::from(bit_depth - 8),
        max_width: fmt.coded_width as c_ulong,
        max_height: fmt.coded_height as c_ulong,
        display_area: CuvidShortRect {
            left: display.0 as i16,
            top: display.1 as i16,
            right: display.2 as i16,
            bottom: display.3 as i16,
        },
        output_format,
        deinterlace_mode: CUDA_VIDEO_DEINTERLACE_MODE_WEAVE,
        target_width: width as c_ulong,
        target_height: height as c_ulong,
        num_output_surfaces: st.config.output_surfaces as c_ulong,
        ..CuvidDecodeCreateInfo::default()
    };
    let mut handle: CuVideoDecoder = std::ptr::null_mut();
    #[allow(unsafe_code)]
    // SAFETY: `create` has validated parameters, `handle` is an out pointer, and the primary CUDA
    // context is current (`parse_chunk` entered it).
    let code = unsafe { (st.cuvid.fns.create_decoder)(&mut handle, &mut create) };
    check_cuvid(&st.gpu, "cuvidCreateDecoder", code)?;

    st.decoder = Some(Arc::new(DecoderHandle {
        cuvid: Arc::clone(&st.cuvid),
        gpu: Arc::clone(&st.gpu),
        handle,
        decodes: AtomicU64::new(0),
    }));
    st.stream_format = Some(StreamFormat {
        codec: fmt.codec,
        coded_width: fmt.coded_width,
        coded_height: fmt.coded_height,
        max_width: fmt.coded_width,
        max_height: fmt.coded_height,
        width,
        height,
        bit_depth,
        bytes_per_sample: if bit_depth > 8 { 2 } else { 1 },
        surfaces,
        min_surfaces,
        display,
    });
    st.status_unsupported = false;
    Ok(surfaces)
}

fn query_decoder_caps(
    cuvid: &NvcuvidLib,
    gpu: &CudaGpu,
    codec: CudaVideoCodec,
    bit_depth: u8,
    output_format: CudaVideoSurfaceFormat,
    width: u32,
    height: u32,
) -> Result<(), MediaError> {
    let _ctx = gpu.device().enter().map_err(cuda_error_to_media)?;
    let mut caps = CuvidDecodeCaps {
        codec_type: codec,
        chroma_format: CUDA_VIDEO_CHROMA_FORMAT_420,
        bit_depth_minus8: u32::from(bit_depth.saturating_sub(8)),
        ..CuvidDecodeCaps::default()
    };
    #[allow(unsafe_code)]
    // SAFETY: `caps` is a valid in/out `CUVIDDECODECAPS` struct and the primary context is current.
    let code = unsafe { (cuvid.fns.get_decoder_caps)(&mut caps) };
    check_cuvid(gpu, "cuvidGetDecoderCaps", code)?;
    if caps.is_supported == 0 {
        return Err(MediaError::Unsupported(format!(
            "nvdec codec {codec} at {bit_depth}-bit 4:2:0 is not supported by this GPU"
        )));
    }
    if width < u32::from(caps.min_width) || height < u32::from(caps.min_height) {
        return Err(MediaError::Unsupported(format!(
            "nvdec dimensions {width}x{height} are below GPU minimum {}x{}",
            caps.min_width, caps.min_height
        )));
    }
    if width > caps.max_width || height > caps.max_height {
        return Err(MediaError::Unsupported(format!(
            "nvdec dimensions {width}x{height} exceed GPU maximum {}x{}",
            caps.max_width, caps.max_height
        )));
    }
    if caps.output_format_mask & (1u16 << output_format) == 0 {
        return Err(MediaError::Unsupported(format!(
            "nvdec output surface format {output_format} is unsupported (mask {:#x})",
            caps.output_format_mask
        )));
    }
    Ok(())
}

fn check_cuvid(gpu: &CudaGpu, call: &'static str, code: CuResult) -> Result<(), MediaError> {
    if code == CUDA_SUCCESS {
        return Ok(());
    }
    Err(cuvid_error(gpu, call, code))
}

fn cuvid_error(gpu: &CudaGpu, call: &'static str, code: CuResult) -> MediaError {
    let message = match gpu.device().driver.check(call, code) {
        Ok(()) => "unknown".into(),
        Err(err) => err.name,
    };
    if is_fault(code) {
        MediaError::DeviceLost(format!(
            "{call} failed with device fault {message} ({code})"
        ))
    } else {
        MediaError::Driver {
            call,
            code,
            message,
        }
    }
}

fn classify_parse_error(gpu: &CudaGpu, call: &'static str, code: CuResult) -> MediaError {
    let message = match gpu.device().driver.check(call, code) {
        Ok(()) => "unknown".into(),
        Err(err) => err.name,
    };
    if is_fault(code) {
        MediaError::DeviceLost(format!(
            "{call} failed with device fault {message} ({code})"
        ))
    } else {
        MediaError::Corrupt(format!("{call} failed: {message} ({code})"))
    }
}

fn cuda_error_to_media(err: CudaError) -> MediaError {
    if is_fault(err.code) {
        MediaError::DeviceLost(err.to_string())
    } else {
        MediaError::Driver {
            call: err.call,
            code: err.code,
            message: err.name,
        }
    }
}

fn gpu_error_to_media(err: GpuError) -> MediaError {
    match err {
        GpuError::Busy => MediaError::Busy,
        GpuError::Fault { .. } | GpuError::Poisoned(_) | GpuError::DeclaredDead => {
            MediaError::DeviceLost(err.to_string())
        }
        other => MediaError::Gpu(other),
    }
}
