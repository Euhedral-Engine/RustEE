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
use std::time::{Duration, Instant};

use euhedral_gpu::api::check_pitched;
use euhedral_gpu::cuda::{CudaGpu, CudaQueue, is_fault};
use euhedral_gpu::{Gpu, GpuError, Lane, LaneEnqueue, LaneStream};
use euhedral_graph::{Clock, LaneId, LanePool, Marker};
use euhedral_memory::backend::Reaper;
use euhedral_memory::cuda::{CUDA_ERROR_OUT_OF_MEMORY, CuResult, CudaError};

use crate::bitstream::{
    BitstreamFraming, Vp9FrameSlots, vp9_frame_slots, vp9_superframe_frames, vp9_superframe_sizes,
};
use crate::completion_clock::CompletionClock;
use crate::decode::{DecodeOutput, DecodeProbe, DecodeWaits, DecodedPicture, VideoDecoder};
use crate::error::MediaError;
use crate::stats::NvdecDriverStats;
use crate::surface::{SurfaceGuard, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface};
use crate::types::{EncodedPacket, PixelFormat, Timestamp, VideoCodec, VideoFormat};

use super::config::{MAX_DECODE_SURFACES, NvdecConfig};
use super::ffi::{
    CUDA_ERROR_INVALID_HANDLE, CUDA_ERROR_NOT_SUPPORTED, CUDA_ERROR_UNKNOWN, CUDA_SUCCESS,
    CUDA_VIDEO_CHROMA_FORMAT_420, CUDA_VIDEO_CHROMA_FORMAT_422, CUDA_VIDEO_CHROMA_FORMAT_444,
    CUDA_VIDEO_CREATE_PREFER_CUVID, CUDA_VIDEO_DEINTERLACE_MODE_WEAVE,
    CUDA_VIDEO_SURFACE_FORMAT_NV12, CUDA_VIDEO_SURFACE_FORMAT_NV16, CUDA_VIDEO_SURFACE_FORMAT_P016,
    CUDA_VIDEO_SURFACE_FORMAT_P216, CUDA_VIDEO_SURFACE_FORMAT_YUV444,
    CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT, CUVID_DECODE_STATUS_ERROR,
    CUVID_DECODE_STATUS_ERROR_CONCEALED, CUVID_DECODE_STATUS_IN_PROGRESS,
    CUVID_DECODE_STATUS_INVALID, CUVID_DECODE_STATUS_SUCCESS, CUVID_PKT_DISCONTINUITY,
    CUVID_PKT_ENDOFPICTURE, CUVID_PKT_ENDOFSTREAM, CUVID_PKT_TIMESTAMP, CuVideoDecoder,
    CuVideoFormat, CuVideoPacketFlags, CuVideoParser, CudaVideoChromaFormat, CudaVideoCodec,
    CudaVideoSurfaceFormat, CuvidDecodeCaps, CuvidDecodeCreateInfo, CuvidDecodeStatus,
    CuvidGetDecodeStatus, CuvidIntRect, CuvidParserDispInfo, CuvidParserParams, CuvidPicParams,
    CuvidProcParams, CuvidReconfigureDecoderInfo, CuvidShortRect, CuvidSourceDataPacket,
    NvcuvidLib, codec_to_cuda,
};
use super::surface_pool::CudaSurfacePool;

/// Owned NVDEC hardware decoder handle.
///
/// Shared by [`NvdecDecoder`], queued [`DisplayedPicture`]s, and every in-flight [`MappedFrame`]
/// so `cuvidDestroyDecoder` runs only after all queued/mapped frames have finished. Skips
/// `cuvidDestroyDecoder` when the device or lane pool is poisoned or declared dead.
struct DecoderHandle {
    cuvid: Arc<NvcuvidLib>,
    gpu: Arc<CudaGpu>,
    lanes: Arc<LanePool>,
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
        self.gpu.poisoned().is_some()
            || self.gpu.device().failure_domain().is_dead()
            || self.lanes.is_dead()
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
    chroma_format: CudaVideoChromaFormat,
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

struct DisplayOrder<T> {
    ready: VecDeque<T>,
    // A partial picture cannot use a display credit while its packet needs more input.
    deferred: Vec<(usize, T)>,
}

impl<T> DisplayOrder<T> {
    fn new() -> Self {
        Self {
            ready: VecDeque::with_capacity(8),
            deferred: Vec::new(),
        }
    }

    fn release(&mut self, first: usize) {
        for (_, picture) in self.deferred.extract_if(.., |(tag, _)| *tag == first) {
            self.ready.push_back(picture);
        }
    }

    fn release_all(&mut self) {
        self.ready
            .extend(self.deferred.drain(..).map(|(_, picture)| picture));
    }

    fn clear(&mut self) {
        self.ready.clear();
        self.deferred.clear();
    }
}

struct DisplayedPicture {
    decoder: Arc<DecoderHandle>,
    surface: c_int,
    pts: i64,
    width: u32,
    height: u32,
    bytes_per_sample: u32,
    chroma_format: CudaVideoChromaFormat,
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
    // `decodes_submitted` when the packet was fed.
    decodes_before: u64,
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

    fn pending_reap(&self) -> usize {
        match self {
            Self::Cuda(pool) => pool.pending_reap(),
            Self::Custom { reaper, .. } => reaper.pending(),
        }
    }

    fn custom_pending_reap(&self) -> usize {
        match self {
            Self::Cuda(_) => 0,
            Self::Custom { reaper, .. } => reaper.pending(),
        }
    }

    fn reap_all_custom(&self) {
        if let Self::Custom { reaper, .. } = self {
            let _ = reaper.reap_all();
        }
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
                if reaper.pending() > 0 {
                    return false;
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

/// Decode state of one surface between its decode and its display.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SurfaceState {
    Closed,
    Open,
    // Open with a picture built from part of a packet: it comes out as `Corrupt`.
    OpenPartial,
    // A further picture whose packet can no longer produce a new `Picture`.
    OpenExtra(i64),
    // Partial picture whose packet still has a whole picture waiting for display.
    PartialExtra(i64, usize),
    // Whole pictures share a live surface as a packet tag until the first display.
    // If that surface is reused, another whole picture takes over the tag.
    OpenMulti(i64, usize),
}

/// The H.264 or HEVC packet being parsed and how many pictures it has started.
#[derive(Clone, Copy, Debug)]
struct ParsingPacket {
    pts: i64,
    pictures: u32,
    tag_surface: Option<c_int>,
}

/// State accessed by parser callbacks during `cuvidParseVideoData`.
struct CallbackState {
    cuvid: Arc<NvcuvidLib>,
    gpu: Arc<CudaGpu>,
    lanes: Arc<LanePool>,
    config: NvdecConfig,
    pool_spec: SurfacePoolSpec,
    clock: Clock,
    completion_clock: CompletionClock,
    format: Option<VideoFormat>,
    decoder: Option<Arc<DecoderHandle>>,
    stream_format: Option<StreamFormat>,
    decoding: VecDeque<PendingDecode>,
    displayed: DisplayOrder<DisplayedPicture>,
    // Per decode surface: decoded into and not yet handed to display. A second field keeps its
    // frame's state; cleared by flush, a new decoder handle and the emitted end of stream.
    surface_states: Vec<SurfaceState>,
    // Set while `close_partial_picture` parses: a picture decoded then is partial.
    closing_partial: bool,
    // Set while an H.264 or HEVC packet is parsed, over all its slices.
    parsing_packet: Option<ParsingPacket>,
    // The decode surface in each VP9 reference slot, for frames shown again; `None` when unknown.
    vp9_slots: [Option<c_int>; 8],
    // Decode submissions so far; tells whether one parse started a decode.
    decodes_submitted: u64,
    status_unsupported: bool,
    callback_error: Option<MediaError>,
    driver_stats: NvdecDriverStats,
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
    flush_generation: u64,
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
            .field("displayed", &self.state.displayed.ready.len())
            .field("mapped", &self.mapped.len())
            .field("eos_received", &self.eos_received)
            .field("waiting_for_surface_slot", &self.waiting_for_surface_slot)
            .field("flush_generation", &self.flush_generation)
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
            lanes_query: Arc::clone(&lanes_query),
            lane,
            pool,
            framing: None,
            framing_scratch: Vec::new(),
            parser: std::ptr::null_mut(),
            state: CallbackState {
                cuvid,
                gpu,
                lanes: lanes_query,
                config,
                pool_spec,
                clock,
                completion_clock,
                format: None,
                decoder: None,
                stream_format: None,
                decoding: VecDeque::with_capacity(config.max_queued_decodes + 1),
                displayed: DisplayOrder::new(),
                surface_states: Vec::new(),
                closing_partial: false,
                parsing_packet: None,
                vp9_slots: [None; 8],
                decodes_submitted: 0,
                status_unsupported: false,
                callback_error: None,
                driver_stats: NvdecDriverStats::default(),
            },
            parse_slot: Box::new(Cell::new(std::ptr::null_mut())),
            mapped: VecDeque::with_capacity(config.output_surfaces as usize),
            pending_feed: None,
            eos_received: false,
            eos_sent: false,
            eos_after_feed: false,
            eos_emitted: false,
            waiting_for_surface_slot: false,
            flush_generation: 0,
        })
    }

    /// Returns the last configured [`VideoFormat`], if any.
    #[inline]
    pub fn configured_format(&self) -> Option<&VideoFormat> {
        self.state.format.as_ref()
    }

    /// Returns the current flush generation, starting at `0` and advancing on each
    /// [`VideoDecoder::flush`].
    #[inline]
    pub const fn flush_generation(&self) -> u64 {
        self.flush_generation
    }

    /// Returns the `(ulMaxWidth, ulMaxHeight)` allocated for the active NVDEC decoder, if any.
    #[inline]
    pub fn active_max_coded_size(&self) -> Option<(u32, u32)> {
        self.state
            .stream_format
            .map(|sf| (sf.max_width, sf.max_height))
    }

    /// Returns the number of internal decode surfaces allocated for the active stream, if any.
    #[inline]
    pub fn active_decode_surface_count(&self) -> Option<u32> {
        self.state.stream_format.map(|sf| sf.surfaces)
    }

    /// Borrows the accumulated NVDEC driver call timing statistics.
    #[inline]
    pub fn driver_stats(&self) -> &NvdecDriverStats {
        &self.state.driver_stats
    }

    /// Returns a copy of the accumulated NVDEC driver call timing statistics and resets all
    /// counters to zero.
    #[inline]
    pub fn take_driver_stats(&mut self) -> NvdecDriverStats {
        std::mem::take(&mut self.state.driver_stats)
    }

    /// Resets all NVDEC driver call timing statistics to zero.
    #[inline]
    pub fn reset_driver_stats(&mut self) {
        self.state.driver_stats.reset();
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
            Some(fmt) => has_spare_surface_for(
                fmt.surfaces,
                fmt.min_surfaces,
                self.state.displayed.ready.len() as u32,
            ),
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

    fn destroy_parser(&mut self) {
        if self.parser.is_null() {
            return;
        }
        let parser = self.parser;
        self.parser = std::ptr::null_mut();
        if self.is_poisoned() {
            return;
        }
        destroy_parser_raw(&self.state.cuvid, &self.state.gpu, parser);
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
        let parser =
            create_parser_with_slot(&self.state.cuvid, &self.state.gpu, codec, &self.parse_slot)?;
        self.parser = parser;
        let headers = self
            .framing
            .as_ref()
            .map(|f| f.headers().to_vec())
            .unwrap_or_default();
        if !headers.is_empty()
            && let Err(err) = self.parse_chunk(&headers, 0, 0)
        {
            self.destroy_parser();
            return Err(err);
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
        parse_chunk_on(
            self.parser,
            &self.parse_slot,
            &mut self.state,
            payload,
            flags,
            pts,
        )
    }

    /// Parses part of a packet. The H.264 and HEVC parsers decode only the first picture of data
    /// sent with `CUVID_PKT_ENDOFPICTURE`, so the end of their packet is a parse of its own.
    fn parse_packet_chunk(
        &mut self,
        payload: &[u8],
        flags: CuVideoPacketFlags,
        pts: i64,
    ) -> Result<(), MediaError> {
        if flags & CUVID_PKT_ENDOFPICTURE == 0 || self.state.parsing_packet.is_none() {
            return self.parse_chunk(payload, flags, pts);
        }
        self.parse_chunk(payload, flags & !CUVID_PKT_ENDOFPICTURE, pts)?;
        self.parse_chunk(&[], CUVID_PKT_ENDOFPICTURE, pts)
    }

    /// Decoded-not-displayed surfaces, plus pictures queued for output, plus decode jobs whose
    /// surface neither counts (those from before a flush), plus a packet still being parsed in
    /// slices or an end of stream not yet parsed after it; 0 once the context is poisoned.
    ///
    /// Every queued decode job is covered, so `feed` refuses for a full queue only while this is
    /// above 0.
    fn pending_decodes(&self) -> usize {
        if self.is_poisoned() {
            return 0;
        }
        let open = |surface: c_int| {
            usize::try_from(surface)
                .ok()
                .and_then(|index| self.state.surface_states.get(index))
                .is_some_and(|state| *state != SurfaceState::Closed)
        };
        let displayed = |surface: c_int| {
            self.state
                .displayed
                .ready
                .iter()
                .chain(
                    self.state
                        .displayed
                        .deferred
                        .iter()
                        .map(|(_, picture)| picture),
                )
                .any(|picture| {
                    picture.surface == surface
                        && self
                            .state
                            .decoder
                            .as_ref()
                            .is_some_and(|cur| Arc::ptr_eq(cur, &picture.decoder))
                })
        };
        let uncounted_jobs = self
            .state
            .decoding
            .iter()
            .filter(|job| !open(job.surface) && !displayed(job.surface))
            .count();
        self.state
            .surface_states
            .iter()
            .filter(|state| **state != SurfaceState::Closed)
            .count()
            + self.state.displayed.ready.len()
            + self.state.displayed.deferred.len()
            + uncounted_jobs
            + usize::from(self.pending_feed.is_some() || self.eos_after_feed)
    }

    /// Parses the end of stream that waited for a packet parsed in slices. It stays owed, and is
    /// retried on the next `advance`, until the parse succeeds.
    fn send_eos_after_feed(&mut self) -> Result<(), MediaError> {
        if !self.eos_after_feed {
            return Ok(());
        }
        if !self.eos_sent {
            self.parse_chunk(&[], CUVID_PKT_ENDOFSTREAM, 0)?;
            self.eos_sent = true;
        }
        self.eos_after_feed = false;
        Ok(())
    }

    fn feed_pending_slice(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        let Some(mut pending) = self.pending_feed.take() else {
            return self.send_eos_after_feed();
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
        let first_offset = pending.offset;
        let parsed =
            self.parse_packet_chunk(&pending.data[pending.offset..end], flags, pending.pts);
        pending.offset = end;
        if !is_last && parsed.is_ok() {
            self.pending_feed = Some(pending);
            return Ok(());
        }
        if parsed.is_ok() {
            self.state.parsing_packet = None;
        }
        if let Err(err) = parsed {
            // A later slice of an accepted packet failed: it is corrupt unless a picture of it was
            // submitted. A pending end of stream is still sent.
            if first_offset > 0 {
                self.close_partial_picture();
                if self.state.decodes_submitted == pending.decodes_before {
                    out.push(DecodeOutput::Corrupt(Timestamp(pending.pts)));
                }
                // A failed end of stream stays owed for the next `advance`.
                let _ = self.send_eos_after_feed();
                // Corrupt data is covered by the packet's output; any other cause reaches the caller.
                if matches!(err, MediaError::Corrupt(_)) {
                    return Ok(());
                }
            }
            return Err(err);
        }
        self.send_eos_after_feed()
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
        let _ctx = state
            .gpu
            .device()
            .enter()
            .map_err(|err| cuda_error_to_media(&state.gpu, err))?;
        let mut status = CuvidGetDecodeStatus::default();
        let started = Instant::now();
        #[allow(unsafe_code)]
        // SAFETY: `decoder.handle` is live, `surface` came from the parser, `status` is a valid
        // out pointer, and the primary context is current.
        let code =
            unsafe { (state.cuvid.fns.get_decode_status)(decoder.handle, surface, &mut status) };
        state.driver_stats.query_status.record_duration(
            started.elapsed(),
            state.config.slow_driver_call_threshold_ns,
        );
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
                .map_err(|err| cuda_error_to_media(&self.state.gpu, err))?;
            let started = Instant::now();
            #[allow(unsafe_code)]
            // SAFETY: `done.dev_ptr` was mapped from `done.decoder.handle`, the lane marker
            // covering all copies reading it has retired, and the primary context is current.
            let code = unsafe {
                (self.state.cuvid.fns.unmap_video_frame)(done.decoder.handle, done.dev_ptr)
            };
            self.state.driver_stats.unmap.record_duration(
                started.elapsed(),
                self.state.config.slow_driver_call_threshold_ns,
            );
            check_cuvid(&self.state.gpu, "cuvidUnmapVideoFrame64", code)?;
        }
        Ok(())
    }

    fn emit_ready(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.waiting_for_surface_slot = false;
        while let Some(head) = self.state.displayed.ready.front() {
            let head_decoder = Arc::clone(&head.decoder);
            let head_surface = head.surface;
            let head_pts = head.pts;
            let head_overwritten = head.overwritten;
            let head_width = head.width;
            let head_height = head.height;
            let head_bps = head.bytes_per_sample;
            let head_chroma = head.chroma_format;
            let head_progressive = head.progressive;
            let head_tff = head.top_field_first;

            // A job still decoding the surface stays queued, and `pending_decodes` counts it.
            if head_overwritten {
                self.state.displayed.ready.pop_front();
                out.push(DecodeOutput::Corrupt(Timestamp(head_pts)));
                continue;
            }
            let status = Self::poll_surface_status(&mut self.state, &head_decoder, head_surface)?;
            if status == CUVID_DECODE_STATUS_IN_PROGRESS {
                break;
            }
            // Keep `decoding` consistent if the surface finished between `retire_decodes` and this
            // poll so emitting a picture never leaves its completed decode blocking `feed()`.
            if self
                .state
                .decoder
                .as_ref()
                .is_some_and(|cur| Arc::ptr_eq(cur, &head_decoder))
            {
                self.state
                    .decoding
                    .retain(|entry| entry.surface != head_surface);
            }
            if status == CUVID_DECODE_STATUS_ERROR || status == CUVID_DECODE_STATUS_INVALID {
                self.state.displayed.ready.pop_front();
                out.push(DecodeOutput::Corrupt(Timestamp(head_pts)));
                continue;
            }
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

            let frame_meta = FrameCopyMeta {
                surface: head_surface,
                width: head_width,
                height: head_height,
                bytes_per_sample: head_bps,
                chroma_format: head_chroma,
                progressive: head_progressive,
                top_field_first: head_tff,
            };

            match self.map_and_copy(&head_decoder, frame_meta, &mut surface)? {
                Some(marker) => {
                    self.state.displayed.ready.pop_front();
                    out.push(DecodeOutput::Picture(DecodedPicture {
                        pts: Timestamp(head_pts),
                        surface,
                        ready: Some(marker),
                        flush_generation: self.flush_generation,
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
        frame: FrameCopyMeta,
        surface: &mut VideoSurface,
    ) -> Result<Option<Marker>, MediaError> {
        let SurfaceMemory::DevicePtr(dst_base) = surface.memory else {
            return Err(MediaError::Unsupported(
                "nvdec requires a SurfacePool providing SurfaceMemory::DevicePtr surfaces".into(),
            ));
        };
        let (plane_plans, plane_count) = build_plane_copy_plans(dst_base, frame, surface)?;

        let map_fn = self.state.cuvid.fns.map_video_frame;
        let unmap_fn = self.state.cuvid.fns.unmap_video_frame;
        let dec_handle = decoder.handle;
        let gpu = Arc::clone(&self.state.gpu);
        let status_unsupported = self.state.status_unsupported;
        let map_start = status_unsupported.then(|| self.state.clock.now());
        let mut map_error: Option<MediaError> = None;
        let mut mapped_ptr_in_flight: Option<u64> = None;
        let mut any_copy_enqueued = false;
        let mut map_elapsed: Option<Duration> = None;
        let mut error_unmap_elapsed: Option<Duration> = None;

        let submitted = self.lane.submit_marked(|q| {
            let raw_stream = q.raw_stream().ok_or_else(|| {
                GpuError::Invalid("CUDA lane did not lend a raw stream for NVDEC copy".into())
            })?;
            let mut proc_params = CuvidProcParams {
                progressive_frame: c_int::from(frame.progressive),
                top_field_first: c_int::from(frame.top_field_first),
                output_stream: raw_stream.as_raw(),
                ..CuvidProcParams::default()
            };
            let mut mapped_ptr: u64 = 0;
            let mut src_pitch: u32 = 0;
            let map_started = Instant::now();
            #[allow(unsafe_code)]
            // SAFETY: `dec_handle` is live, `frame.surface` is a completed decode surface,
            // `raw_stream` is the lane's lent CUDA stream under exclusive SubmitGate access, and
            // `CudaQueue::submit_marked` has already made the primary CUDA context current.
            let code = unsafe {
                map_fn(
                    dec_handle,
                    frame.surface,
                    &mut mapped_ptr,
                    &mut src_pitch,
                    &mut proc_params,
                )
            };
            map_elapsed = Some(map_started.elapsed());
            if code != CUDA_SUCCESS {
                let err = cuvid_error(&gpu, "cuvidMapVideoFrame64", code);
                let name = err.to_string();
                map_error = Some(err);
                return Err(if is_fault(code) {
                    GpuError::Fault {
                        call: "cuvidMapVideoFrame64",
                        code,
                        name,
                    }
                } else {
                    GpuError::Call {
                        call: "cuvidMapVideoFrame64",
                        code,
                        name,
                    }
                });
            }

            // Pre-validate all plane source offsets and 2D copy geometry BEFORE enqueuing the
            // first copy so any invalid geometry immediately unmaps `mapped_ptr` cleanly with
            // zero GPU copies enqueued.
            let src_pitch_usize = src_pitch as usize;
            let aligned_h = frame.height.checked_add(1).map(|v| v & !1);
            let plane_stride =
                aligned_h.and_then(|h| u64::from(src_pitch).checked_mul(u64::from(h)));
            let mut src_ptrs = [0u64; 3];
            let geom_ok: Result<(), GpuError> = (|| {
                let stride = plane_stride.ok_or_else(|| {
                    GpuError::Invalid("NVDEC mapped frame plane stride overflow".into())
                })?;
                for i in 0..plane_count {
                    let off = stride.checked_mul(i as u64).ok_or_else(|| {
                        GpuError::Invalid("NVDEC mapped frame plane offset overflow".into())
                    })?;
                    src_ptrs[i] = mapped_ptr.checked_add(off).ok_or_else(|| {
                        GpuError::Invalid("NVDEC mapped frame plane pointer overflow".into())
                    })?;
                    let plan = plane_plans[i];
                    check_pitched(plan.dst_pitch, src_pitch_usize, plan.row_bytes, plan.rows)?;
                }
                Ok(())
            })();
            if let Err(err) = geom_ok {
                if !decoder.is_poisoned() {
                    let unmap_started = Instant::now();
                    #[allow(unsafe_code)]
                    // SAFETY: `mapped_ptr` was just mapped and no copy was enqueued on it.
                    unsafe {
                        unmap_fn(dec_handle, mapped_ptr);
                    }
                    error_unmap_elapsed = Some(unmap_started.elapsed());
                }
                return Err(err);
            }

            for i in 0..plane_count {
                let plan = plane_plans[i];
                #[allow(unsafe_code)]
                // SAFETY: `src_ptrs[i]` and `plan.dst_ptr` lie inside the live mapped frame and
                // acquired surface; all planes' geometry was validated above.
                let copy_res = unsafe {
                    q.copy_pitched_on_device(
                        plan.dst_ptr,
                        plan.dst_pitch,
                        src_ptrs[i],
                        src_pitch_usize,
                        plan.row_bytes,
                        plan.rows,
                    )
                };
                if let Err(err) = copy_res {
                    if !any_copy_enqueued
                        && !decoder.is_poisoned()
                        && !matches!(err, GpuError::Fault { .. })
                    {
                        let unmap_started = Instant::now();
                        #[allow(unsafe_code)]
                        // SAFETY: plane 0 copy failed synchronously without enqueuing work on
                        // `mapped_ptr`.
                        unsafe {
                            unmap_fn(dec_handle, mapped_ptr);
                        }
                        error_unmap_elapsed = Some(unmap_started.elapsed());
                    }
                    return Err(err);
                }
                any_copy_enqueued = true;
                mapped_ptr_in_flight = Some(mapped_ptr);
            }
            Ok(mapped_ptr)
        });

        let slow_threshold_ns = self.state.config.slow_driver_call_threshold_ns;
        if let Some(elapsed) = map_elapsed {
            self.state
                .driver_stats
                .map
                .record_duration(elapsed, slow_threshold_ns);
        }
        if let Some(elapsed) = error_unmap_elapsed {
            self.state
                .driver_stats
                .unmap
                .record_duration(elapsed, slow_threshold_ns);
        }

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
            Err(GpuError::Busy) if !any_copy_enqueued => Ok(None),
            Err(err) => {
                // If an earlier plane copy already entered the CUDA stream before a later plane or
                // marker recording failed, guard both `mapped_ptr` and `surface` behind a fallback
                // marker (or cold-error stream sync + unmap) so neither is leaked or freed
                // mid-copy.
                if any_copy_enqueued
                    && let Some(mapped_ptr) = mapped_ptr_in_flight
                    && !self.is_poisoned()
                    && !decoder.is_poisoned()
                    && !matches!(err, GpuError::Fault { .. })
                {
                    match self.lane.mark() {
                        Ok(fallback_marker) => {
                            self.pool.attach_retirement(
                                surface,
                                &self.lanes_query,
                                &self.state.gpu,
                                fallback_marker,
                            );
                            self.mapped.push_back(MappedFrame {
                                decoder: Arc::clone(decoder),
                                dev_ptr: mapped_ptr,
                                marker: fallback_marker,
                            });
                        }
                        Err(_) => {
                            sync_lane(&self.lane, &self.state.gpu);
                            if !self.is_poisoned()
                                && let Ok(_ctx) = self.state.gpu.device().enter()
                            {
                                let unmap_started = Instant::now();
                                #[allow(unsafe_code)]
                                // SAFETY: the lane was synchronized above so in-flight plane
                                // copies finished.
                                unsafe {
                                    unmap_fn(dec_handle, mapped_ptr);
                                }
                                self.state
                                    .driver_stats
                                    .unmap
                                    .record_duration(unmap_started.elapsed(), slow_threshold_ns);
                            }
                        }
                    }
                }
                if let Some(media_err) = map_error {
                    return Err(media_err);
                }
                Err(gpu_error_to_media(&self.state.gpu, err))
            }
        }
    }

    /// Submits a picture the parser holds from part of a packet, so it comes out as `Corrupt`.
    /// The packet's parse ends here.
    fn close_partial_picture(&mut self) {
        if self.parser.is_null() || self.is_poisoned() {
            self.state.parsing_packet = None;
            return;
        }
        let headers = self
            .framing
            .as_ref()
            .map(|f| f.headers().to_vec())
            .unwrap_or_default();
        self.state.closing_partial = true;
        let _ = self.parse_chunk(&headers, CUVID_PKT_DISCONTINUITY, 0);
        self.state.closing_partial = false;
        self.state.parsing_packet = None;
    }

    /// Queues the surface in VP9 reference `slot` for display under `pts`; it comes out as `Corrupt`
    /// when the slot holds no known frame or the surface is decoded into again before its copy.
    /// Returns `false` when there is no decoder yet and `Corrupt(pts)` went to `out` instead.
    fn show_vp9_slot(&mut self, slot: u8, pts: i64, out: &mut Vec<DecodeOutput>) -> bool {
        let st = &mut self.state;
        let (Some(decoder), Some(format)) = (st.decoder.clone(), st.stream_format) else {
            out.push(DecodeOutput::Corrupt(Timestamp(pts)));
            return false;
        };
        let surface = st.vp9_slots[usize::from(slot)];
        // A hidden frame shown here is closed like one the parser displays.
        let state = surface
            .and_then(|surface| usize::try_from(surface).ok())
            .and_then(|index| st.surface_states.get_mut(index))
            .map_or(SurfaceState::Closed, |state| {
                std::mem::replace(state, SurfaceState::Closed)
            });
        st.displayed.ready.push_back(DisplayedPicture {
            decoder,
            surface: surface.unwrap_or(-1),
            pts,
            width: format.width,
            height: format.height,
            bytes_per_sample: format.bytes_per_sample,
            chroma_format: format.chroma_format,
            progressive: true,
            top_field_first: false,
            overwritten: surface.is_none()
                || matches!(
                    state,
                    SurfaceState::OpenPartial | SurfaceState::OpenExtra(_)
                ),
        });
        true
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

#[derive(Clone, Copy)]
struct FrameCopyMeta {
    surface: c_int,
    width: u32,
    height: u32,
    bytes_per_sample: u32,
    chroma_format: CudaVideoChromaFormat,
    progressive: bool,
    top_field_first: bool,
}

#[derive(Clone, Copy, Default)]
struct PlaneCopyPlan {
    dst_ptr: u64,
    dst_pitch: usize,
    row_bytes: usize,
    rows: usize,
}

fn build_plane_copy_plans(
    dst_base: u64,
    frame: FrameCopyMeta,
    surface: &VideoSurface,
) -> Result<([PlaneCopyPlan; 3], usize), MediaError> {
    let planes = surface.layout.pitched.planes();
    let mut plans = [PlaneCopyPlan::default(); 3];
    if frame.chroma_format == CUDA_VIDEO_CHROMA_FORMAT_444 {
        if planes.len() < 3 {
            return Err(MediaError::InvalidConfig(format!(
                "nvdec 4:4:4 planar output requires 3 surface planes, got {}",
                planes.len()
            )));
        }
        let row_bytes = copy_row_bytes_444(frame.width, frame.bytes_per_sample)?;
        let rows = frame.height as usize;
        for (idx, plane) in planes[..3].iter().enumerate() {
            if plane.row_bytes() < row_bytes as u64 || plane.rows() < rows as u64 {
                return Err(MediaError::InvalidConfig(format!(
                    "surface slot {} layout ({}x{}) is smaller than decoded frame ({}x{})",
                    surface.slot,
                    surface.layout.width,
                    surface.layout.height,
                    frame.width,
                    frame.height
                )));
            }
            let dst_ptr = dst_base.checked_add(plane.offset()).ok_or_else(|| {
                MediaError::InvalidConfig(format!("plane {idx} destination pointer overflow"))
            })?;
            let dst_pitch = usize::try_from(plane.pitch()).map_err(|_| {
                MediaError::InvalidConfig(format!("plane {idx} pitch overflows usize"))
            })?;
            plans[idx] = PlaneCopyPlan {
                dst_ptr,
                dst_pitch,
                row_bytes,
                rows,
            };
        }
        return Ok((plans, 3));
    }

    if planes.len() < 2 {
        return Err(MediaError::InvalidConfig(format!(
            "nvdec semi-planar output requires 2 surface planes, got {}",
            planes.len()
        )));
    }
    let (y_copy_row_bytes, uv_copy_row_bytes) =
        copy_row_bytes_420(frame.width, frame.bytes_per_sample)?;
    let y_rows = frame.height as usize;
    let uv_rows = if frame.chroma_format == CUDA_VIDEO_CHROMA_FORMAT_422 {
        frame.height as usize
    } else {
        frame.height.div_ceil(2) as usize
    };
    let specs = [
        (planes[0], y_copy_row_bytes, y_rows, "Y"),
        (planes[1], uv_copy_row_bytes, uv_rows, "UV"),
    ];
    for (idx, (plane, row_bytes, rows, label)) in specs.into_iter().enumerate() {
        if plane.row_bytes() < row_bytes as u64 || plane.rows() < rows as u64 {
            return Err(MediaError::InvalidConfig(format!(
                "surface slot {} layout ({}x{}) is smaller than decoded frame ({}x{})",
                surface.slot,
                surface.layout.width,
                surface.layout.height,
                frame.width,
                frame.height
            )));
        }
        let dst_ptr = dst_base.checked_add(plane.offset()).ok_or_else(|| {
            MediaError::InvalidConfig(format!("{label} plane destination pointer overflow"))
        })?;
        let dst_pitch = usize::try_from(plane.pitch()).map_err(|_| {
            MediaError::InvalidConfig(format!("{label} plane pitch overflows usize"))
        })?;
        plans[idx] = PlaneCopyPlan {
            dst_ptr,
            dst_pitch,
            row_bytes,
            rows,
        };
    }
    Ok((plans, 2))
}

impl Drop for NvdecDecoder {
    fn drop(&mut self) {
        if self.is_poisoned() {
            // Skip all driver calls (unmap, destroy parser, destroy decoder) on poisoned context.
            self.mapped.clear();
            self.state.displayed.clear();
            self.parser = std::ptr::null_mut();
            self.state.decoder = None;
            self.pool.reap_all_custom();
            return;
        }

        let _ = self.reap_mapped();

        let has_in_flight = !self.mapped.is_empty() || self.pool.custom_pending_reap() > 0;
        if has_in_flight && !self.is_poisoned() {
            // Cold teardown backstop: wait for this lane's queued copies to finish before
            // unmapping frames, releasing custom surface guards, and destroying the decoder.
            sync_lane(&self.lane, &self.state.gpu);
            if !self.is_poisoned() && !self.mapped.is_empty() {
                if let Ok(_ctx) = self.state.gpu.device().enter() {
                    for frame in self.mapped.drain(..) {
                        if !frame.decoder.is_poisoned() {
                            #[allow(unsafe_code)]
                            // SAFETY: `self.lane` was synchronized above so all copies reading
                            // `frame.dev_ptr` have completed; primary context is current.
                            unsafe {
                                (self.state.cuvid.fns.unmap_video_frame)(
                                    frame.decoder.handle,
                                    frame.dev_ptr,
                                );
                            }
                        }
                    }
                } else {
                    self.mapped.clear();
                }
            } else {
                self.mapped.clear();
            }
            self.pool.reap_all_custom();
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
        let (chroma_format, bit_depth, output_format) =
            decode_pixel_format_params(format.pixel_format)?;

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

        // Check hardware capabilities before creating or mutating any decoder state.
        let _ = query_decoder_caps(
            &self.state.cuvid,
            &self.state.gpu,
            DecoderCapsQuery {
                codec: cuda_codec,
                chroma_format,
                bit_depth,
                output_format,
                width: format.width,
                height: format.height,
            },
        )?;

        // Stage the new parser and out-of-band header parse before tearing down existing state
        // so any failure preserves the previous configuration untouched (refusal contract).
        let mut staged_clock = CompletionClock::new(self.state.config.clock_config)?;
        if let Some(interval) = format.rate.frame_interval() {
            staged_clock.set_interval(interval);
        }
        let mut staged_state = CallbackState {
            cuvid: Arc::clone(&self.state.cuvid),
            gpu: Arc::clone(&self.state.gpu),
            lanes: Arc::clone(&self.lanes_query),
            config: self.state.config,
            pool_spec: self.state.pool_spec,
            clock: self.state.clock.clone(),
            completion_clock: staged_clock,
            format: Some(format.clone()),
            decoder: None,
            stream_format: None,
            decoding: VecDeque::with_capacity(self.state.config.max_queued_decodes + 1),
            displayed: DisplayOrder::new(),
            surface_states: Vec::new(),
            closing_partial: false,
            parsing_packet: None,
            vp9_slots: [None; 8],
            decodes_submitted: 0,
            status_unsupported: false,
            callback_error: None,
            driver_stats: self.state.driver_stats,
        };
        let staged_slot = Box::new(Cell::new(std::ptr::null_mut()));
        let staged_parser =
            create_parser_with_slot(&self.state.cuvid, &self.state.gpu, cuda_codec, &staged_slot)?;
        if !framing.headers().is_empty()
            && let Err(err) = parse_chunk_on(
                staged_parser,
                &staged_slot,
                &mut staged_state,
                framing.headers(),
                0,
                0,
            )
        {
            if !self.is_poisoned() {
                destroy_parser_raw(&self.state.cuvid, &self.state.gpu, staged_parser);
            }
            return Err(err);
        }

        // Staging succeeded: commit cleanly, destroying only the old parser (old `DecoderHandle`
        // stays alive in any still-in-flight `self.mapped` entries until they retire).
        self.destroy_parser();
        let _ = self.reap_mapped();
        self.parser = staged_parser;
        self.parse_slot = staged_slot;
        self.state = staged_state;
        self.framing = Some(framing);
        self.pending_feed = None;
        self.eos_received = false;
        self.eos_sent = false;
        self.eos_after_feed = false;
        self.eos_emitted = false;
        self.waiting_for_surface_slot = false;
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

        let emit_ready = if let Some(head) = self.state.displayed.ready.front() {
            if head.overwritten {
                true
            } else {
                let head_decoder = Arc::clone(&head.decoder);
                let head_surface = head.surface;
                let status_done =
                    Self::poll_surface_status(&mut self.state, &head_decoder, head_surface)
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
        }) || (self.pending_feed.is_none() && self.eos_after_feed);

        let eos_ready = self.eos_received
            && self.eos_sent
            && !self.eos_emitted
            && self.pending_feed.is_none()
            && self.state.displayed.ready.is_empty()
            && self.state.decoding.is_empty();

        DecodeProbe {
            hardware_ready: unmap_ready || decode_ready || emit_ready || slice_ready || eos_ready,
            room: self.can_accept_packet(),
        }
    }

    /// An error after a picture was submitted for decode is not a refusal: the packet is accepted
    /// and its pts comes out once, as `Picture` or `Corrupt`. An H.264 or HEVC packet holding
    /// several pictures reports its first whole picture in display order before any
    /// `Corrupt` for that packet, including a partial picture from error recovery. If that
    /// whole picture fails to decode or is overwritten before output, the packet gives
    /// only `Corrupt`. The two fields of one H.264 frame are one
    /// picture; HEVC codes each field as a picture of its own. An AV1 or VP9 packet that shows
    /// several frames gives the first, then one `Corrupt` under its pts for each further one. A
    /// VP9 packet that shows an earlier frame again gives that frame under its pts, or `Corrupt`
    /// when the frame is gone; in a superframe, a frame shown again counts as one of the packet's
    /// shown frames, in packet order.
    fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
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
            // A device lost since `check_alive` is never reported as `Busy`.
            let err = self.check_alive().err().unwrap_or(MediaError::Busy);
            return Err((packet, err));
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

        let decodes_before = self.state.decodes_submitted;
        let displayed_before = self.state.displayed.ready.len();
        let payload_len = if use_scratch {
            self.framing_scratch.len()
        } else {
            packet.data.len()
        };

        // AV1 and VP9 show a frame in the parse that decodes it, so their packets are parsed whole:
        // the AV1 parser fails on a temporal unit cut short, and the VP9 parser decodes a frame from
        // its first slice.
        let codec = self.state.format.as_ref().map(|format| format.codec);
        let vp9 = codec == Some(VideoCodec::Vp9);
        let shows_in_parse = vp9 || codec == Some(VideoCodec::Av1);
        let mut split_superframe = false;
        if vp9 {
            let payload = if use_scratch {
                self.framing_scratch.as_slice()
            } else {
                packet.data.as_slice()
            };
            // The parser decodes and shows nothing for a frame shown again in a packet of its own.
            if let Some(Vp9FrameSlots::ShowExisting(slot)) = vp9_frame_slots(payload)
                && vp9_superframe_sizes(payload).is_none()
            {
                self.show_vp9_slot(slot, packet.pts.ticks(), out);
                return Ok(());
            }
            // Nor for one inside a superframe: such a packet is parsed a frame at a time, and each
            // frame shown again is taken from its slot in packet order.
            split_superframe = vp9_superframe_frames(payload).is_some_and(|mut frames| {
                frames.any(|frame| {
                    matches!(vp9_frame_slots(frame), Some(Vp9FrameSlots::ShowExisting(_)))
                })
            });
        }
        // H.264 and HEVC pictures are counted per packet: each one after the first is reported
        // damaged under the packet's pts.
        self.state.parsing_packet = matches!(codec, Some(VideoCodec::H264 | VideoCodec::Hevc))
            .then_some(ParsingPacket {
                pts: packet.pts.ticks(),
                pictures: 0,
                tag_surface: None,
            });
        if shows_in_parse || payload_len <= self.state.config.parse_slice_bytes {
            let flags = CUVID_PKT_TIMESTAMP | CUVID_PKT_ENDOFPICTURE;
            let pts = packet.pts.ticks();
            let mut shown_again = 0;
            // Frames shown again before the decoder exists come out as `Corrupt` at once.
            let mut corrupt_at_once = 0;
            let result = if split_superframe {
                let scratch = if use_scratch {
                    std::mem::take(&mut self.framing_scratch)
                } else {
                    Vec::new()
                };
                let payload = if use_scratch {
                    scratch.as_slice()
                } else {
                    packet.data.as_slice()
                };
                let mut res = Ok(());
                for frame in vp9_superframe_frames(payload).into_iter().flatten() {
                    if let Some(Vp9FrameSlots::ShowExisting(slot)) = vp9_frame_slots(frame) {
                        shown_again += 1;
                        corrupt_at_once += usize::from(!self.show_vp9_slot(slot, pts, out));
                    } else if let Err(err) = self.parse_packet_chunk(frame, flags, pts) {
                        res = Err(err);
                        break;
                    }
                }
                if use_scratch {
                    self.framing_scratch = scratch;
                }
                res
            } else if use_scratch {
                let bytes = std::mem::take(&mut self.framing_scratch);
                let res = self.parse_packet_chunk(&bytes, flags, packet.pts.ticks());
                self.framing_scratch = bytes;
                res
            } else {
                self.parse_packet_chunk(packet.data.as_slice(), flags, packet.pts.ticks())
            };
            let failed = match result {
                Ok(()) => None,
                Err(err) => {
                    self.close_partial_picture();
                    if self.state.decodes_submitted == decodes_before && shown_again == 0 {
                        return Err((packet, err));
                    }
                    Some(err)
                }
            };
            self.state.parsing_packet = None;
            if shows_in_parse {
                // Once a hidden frame is decoded, the VP9 parser labels each shown frame with an
                // earlier packet's timestamp. A packet shows one frame: any further one is damaged.
                let shown_here = self.state.displayed.ready.iter_mut().skip(displayed_before);
                for (index, shown) in shown_here.enumerate() {
                    if vp9 || index > 0 {
                        shown.pts = pts;
                    }
                    shown.overwritten |= index + corrupt_at_once > 0;
                }
            }
            // A packet that shows nothing under its pts lost its picture: it had no shown frame, was
            // cut short after a hidden frame, or the parser does not show it.
            if shows_in_parse
                && corrupt_at_once == 0
                && !self
                    .state
                    .displayed
                    .ready
                    .iter()
                    .skip(displayed_before)
                    .any(|d| d.pts == packet.pts.ticks())
            {
                out.push(DecodeOutput::Corrupt(packet.pts));
            }
            if let Some(err) = failed {
                report_accepted_error(err, out);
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
            decodes_before,
        });
        if let Err(err) = self.feed_pending_slice(out) {
            self.close_partial_picture();
            let submitted = self.state.decodes_submitted != decodes_before;
            if !submitted {
                return Err((packet, err));
            }
            report_accepted_error(err, out);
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
        if self.pending_feed.is_some() {
            self.eos_received = true;
            self.eos_after_feed = true;
        } else if !self.eos_sent {
            self.ensure_parser()?;
            self.parse_chunk(&[], CUVID_PKT_ENDOFSTREAM, 0)?;
            self.eos_received = true;
            self.eos_sent = true;
        } else {
            self.eos_received = true;
        }
        self.advance(out)
    }

    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.check_alive()?;
        self.reap_mapped()?;
        self.retire_decodes()?;
        // Pictures already decoded still come out while a slice or a held end of stream fails.
        let fed = self.feed_pending_slice(out);
        if self.is_poisoned() {
            // The parse's device fault, not a later driver call's error, reaches the caller.
            return fed.and_then(|()| self.check_alive());
        }
        self.retire_decodes()?;
        if self.eos_sent {
            self.state.displayed.release_all();
        }
        self.emit_ready(out)?;
        fed?;

        if self.eos_received
            && self.eos_sent
            && !self.eos_emitted
            && self.pending_feed.is_none()
            && self.state.displayed.ready.is_empty()
            && self.state.decoding.is_empty()
        {
            self.eos_emitted = true;
            self.state.surface_states.clear();
            out.push(DecodeOutput::EndOfStream);
        }
        Ok(())
    }

    fn waits(&self) -> DecodeWaits {
        DecodeWaits {
            decode_submitted_at: self.state.decoding.front().map(|d| d.submitted_at),
            copies_in_flight: !self.mapped.is_empty()
                || !self.state.decoding.is_empty()
                || self.pool.pending_reap() > 0,
            waiting_for_surface_slot: self.waiting_for_surface_slot,
            pending_decodes: self.pending_decodes(),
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
        self.flush_generation = self.flush_generation.wrapping_add(1);
        let _ = self.reap_mapped();

        if !self.resync_parser() {
            self.destroy_parser();
        }
        // Discard any pre-flush frames pushed by synchronous display callbacks during
        // EOS/discontinuity parsing so they never leak into subsequent `advance()` calls.
        self.state.displayed.clear();
        self.state.surface_states.clear();
        // Jobs still decoding keep filling the queue, and `pending_decodes` counts them, until
        // `advance` retires them.
        self.state.parsing_packet = None;
        self.state.vp9_slots = [None; 8];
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

fn create_parser_with_slot(
    cuvid: &NvcuvidLib,
    gpu: &CudaGpu,
    codec: CudaVideoCodec,
    parse_slot: &Cell<*mut CallbackState>,
) -> Result<CuVideoParser, MediaError> {
    let mut params = CuvidParserParams {
        codec_type: codec,
        // Overridden by the sequence callback return value.
        max_num_decode_surfaces: 1,
        // Timestamps are passed through verbatim as opaque i64 ticks.
        clock_rate: 1_000_000_000,
        error_threshold: 100,
        max_display_delay: 0,
        user_data: std::ptr::from_ref::<Cell<*mut CallbackState>>(parse_slot)
            .cast_mut()
            .cast::<c_void>(),
        sequence_callback: Some(sequence_callback),
        decode_picture: Some(decode_callback),
        display_picture: Some(display_callback),
        ..CuvidParserParams::default()
    };
    let mut parser: CuVideoParser = std::ptr::null_mut();
    let _ctx = gpu
        .device()
        .enter()
        .map_err(|err| cuda_error_to_media(gpu, err))?;
    #[allow(unsafe_code)]
    // SAFETY: `params` is valid and `user_data` points to `parse_slot`, which stays at a stable
    // heap address until after `cuvidDestroyVideoParser`.
    let code = unsafe { (cuvid.fns.create_video_parser)(&mut parser, &mut params) };
    check_cuvid(gpu, "cuvidCreateVideoParser", code)?;
    Ok(parser)
}

fn destroy_parser_raw(cuvid: &NvcuvidLib, gpu: &CudaGpu, parser: CuVideoParser) {
    if parser.is_null() {
        return;
    }
    if let Ok(_ctx) = gpu.device().enter() {
        #[allow(unsafe_code)]
        // SAFETY: `parser` came from `cuvidCreateVideoParser` and is not inside a parse call.
        unsafe {
            (cuvid.fns.destroy_video_parser)(parser);
        }
    }
}

fn parse_chunk_on(
    parser: CuVideoParser,
    parse_slot: &Cell<*mut CallbackState>,
    state: &mut CallbackState,
    payload: &[u8],
    flags: CuVideoPacketFlags,
    pts: i64,
) -> Result<(), MediaError> {
    if parser.is_null() {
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
        flags: to_c_ulong(flags),
        payload_size: payload_len,
        payload: if payload.is_empty() {
            std::ptr::null()
        } else {
            payload.as_ptr()
        },
        timestamp: pts,
    };
    let parse_fn = state.cuvid.fns.parse_video_data;
    let device = Arc::clone(state.gpu.device());
    let _ctx = device
        .enter()
        .map_err(|err| cuda_error_to_media(&state.gpu, err))?;

    state.callback_error = None;
    parse_slot.set(std::ptr::from_mut(state));
    let _reset = ParseSlotGuard(parse_slot);

    let parse_started = Instant::now();
    #[allow(unsafe_code)]
    // SAFETY: `parser` is live, `pkt.payload` outlives the call, `parse_slot` holds exclusive
    // access to `state` while callbacks run synchronously on this thread, and `_reset` clears the
    // slot before `state` is accessed again.
    let code = unsafe { parse_fn(parser, &mut pkt) };
    let parse_elapsed = parse_started.elapsed();
    drop(_reset);
    drop(_ctx);
    state
        .driver_stats
        .parse
        .record_duration(parse_elapsed, state.config.slow_driver_call_threshold_ns);

    if let Some(err) = state.callback_error.take() {
        return Err(err);
    }
    // The parser returns CUDA_ERROR_UNKNOWN for a bitstream it cannot parse: not a device fault.
    if code == CUDA_ERROR_UNKNOWN {
        return Err(MediaError::Corrupt(format!(
            "cuvidParseVideoData failed: CUDA_ERROR_UNKNOWN ({code})"
        )));
    }
    if code != CUDA_SUCCESS {
        return Err(classify_parse_error(
            &state.gpu,
            "cuvidParseVideoData",
            code,
        ));
    }
    Ok(())
}

/// Cold teardown / error-recovery synchronization of `lane`'s CUDA stream.
fn sync_lane(lane: &CudaQueue, gpu: &CudaGpu) {
    if gpu.poisoned().is_some() || gpu.device().failure_domain().is_dead() {
        return;
    }
    let stream_sync = gpu.device().driver.fns.stream_synchronize;
    let _ = lane.submit(|q| {
        if let Some(raw) = q.raw_stream() {
            #[allow(unsafe_code)]
            // SAFETY: cold teardown/error synchronization on `lane`'s stream while context is
            // current and device is not poisoned.
            let code = unsafe { stream_sync(raw.as_raw()) };
            if is_fault(code) {
                gpu.device().failure_domain().declare_dead();
            }
        }
        Ok(())
    });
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
                // A refused format still ends the frames decoded before it.
                st.vp9_slots = [None; 8];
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
        // SAFETY: as above; the field flags precede the codec-specific union.
        let second_field =
            unsafe { (*picture).field_pic_flag != 0 && (*picture).second_field != 0 };
        let decode_started = Instant::now();
        // SAFETY: `decoder.handle` is live, `picture` is valid for the callback, and the primary
        // CUDA context is current (`parse_chunk_on` entered it).
        let code = unsafe { (st.cuvid.fns.decode_picture)(decoder.handle, picture) };
        st.driver_stats.decode_submit.record_duration(
            decode_started.elapsed(),
            st.config.slow_driver_call_threshold_ns,
        );
        if code != CUDA_SUCCESS {
            st.callback_error = Some(classify_parse_error(&st.gpu, "cuvidDecodePicture", code));
            // The parser has moved its references to the frame that failed.
            st.vp9_slots = [None; 8];
            return 0;
        }
        decoder.decodes.fetch_add(1, Ordering::Relaxed);
        // A VP9 frame can be shown again, so several waiting pictures may hold the surface.
        st.displayed
            .ready
            .iter_mut()
            .filter(|d| Arc::ptr_eq(&d.decoder, &decoder) && d.surface == surface)
            .for_each(|d| d.overwritten = true);
        if st
            .format
            .as_ref()
            .is_some_and(|f| f.codec == VideoCodec::Vp9)
        {
            // SAFETY: the parser passes the picture's bitstream, valid for the callback.
            let frame = unsafe { picture_bitstream(&*picture) };
            update_vp9_slots(&mut st.vp9_slots, surface, vp9_frame_slots(frame));
        }
        let now = st.clock.now();
        let due_at = st.completion_clock.submitted(now);
        st.decoding.push_back(PendingDecode {
            surface,
            submitted_at: now,
            due_at,
        });
        st.decodes_submitted += 1;
        decode_surface(
            &mut st.surface_states,
            &mut st.displayed,
            &mut st.parsing_packet,
            surface,
            second_field,
            st.closing_partial,
        );
        1
    })
}

fn decode_surface<T>(
    states: &mut Vec<SurfaceState>,
    display: &mut DisplayOrder<T>,
    packet: &mut Option<ParsingPacket>,
    surface: c_int,
    second_field: bool,
    closing_partial: bool,
) {
    let Ok(slot) = usize::try_from(surface) else {
        return;
    };
    if states.len() <= slot {
        states.resize(slot + 1, SurfaceState::Closed);
    }
    let previous = states[slot];
    if second_field && !closing_partial && previous != SurfaceState::Closed {
        return;
    }

    // Replacing the tag with another whole picture of this packet keeps the tag live.
    if !closing_partial
        && !second_field
        && let Some(current) = packet.as_mut()
        && current.tag_surface == Some(surface)
        && matches!(previous, SurfaceState::Open | SurfaceState::OpenMulti(..))
    {
        current.pictures += 1;
        states[slot] = SurfaceState::OpenMulti(current.pts, slot);
        return;
    }
    if let SurfaceState::OpenMulti(pts, tag) = previous
        && tag == slot
    {
        states[slot] = SurfaceState::Closed;
        let replacement = replace_tag(states, display, pts, tag);
        if let Some(current) = packet.as_mut()
            && current.tag_surface == Some(surface)
        {
            current.tag_surface = replacement.map(|index| index as c_int);
        }
    }
    let next = if closing_partial {
        // A partial further picture of a packet is reported under the packet's pts.
        match *packet {
            Some(packet) if packet.pictures > 0 => {
                match join_multi_picture(states, packet.pts, packet.tag_surface, surface) {
                    SurfaceState::OpenMulti(pts, first) => SurfaceState::PartialExtra(pts, first),
                    other => other,
                }
            }
            _ => SurfaceState::OpenPartial,
        }
    } else {
        match packet.as_mut() {
            Some(packet) if !second_field => {
                packet.pictures += 1;
                let (pts, pictures) = (packet.pts, packet.pictures);
                if pictures == 1 {
                    packet.tag_surface = Some(surface);
                    SurfaceState::Open
                } else {
                    let first = packet.tag_surface;
                    join_multi_picture(states, pts, first, surface)
                }
            }
            _ => SurfaceState::Open,
        }
    };
    states[slot] = next;
}

fn replace_tag<T>(
    states: &mut [SurfaceState],
    display: &mut DisplayOrder<T>,
    pts: i64,
    old: usize,
) -> Option<usize> {
    let next = states
        .iter()
        .position(|state| matches!(*state, SurfaceState::OpenMulti(_, tag) if tag == old));
    let Some(next) = next else {
        demote_multi_pictures(states, pts, old);
        display.release(old);
        return None;
    };
    for state in states {
        if let SurfaceState::OpenMulti(_, tag) | SurfaceState::PartialExtra(_, tag) = state
            && *tag == old
        {
            *tag = next;
        }
    }
    for (tag, _) in &mut display.deferred {
        if *tag == old {
            *tag = next;
        }
    }
    Some(next)
}

/// A further picture can compete for display only while its packet has a live tag.
fn join_multi_picture(
    states: &mut [SurfaceState],
    pts: i64,
    tag_surface: Option<c_int>,
    surface: c_int,
) -> SurfaceState {
    let first = tag_surface
        .filter(|first| *first != surface)
        .and_then(|first| usize::try_from(first).ok());
    let Some((first, state)) = first.and_then(|first| Some((first, states.get_mut(first)?))) else {
        return SurfaceState::OpenExtra(pts);
    };
    match *state {
        SurfaceState::Open => *state = SurfaceState::OpenMulti(pts, first),
        SurfaceState::OpenMulti(_, tag) if tag == first => {}
        _ => return SurfaceState::OpenExtra(pts),
    }
    SurfaceState::OpenMulti(pts, first)
}

/// No further picture of the packet can be selected.
fn demote_multi_pictures(states: &mut [SurfaceState], pts: i64, first: usize) {
    for state in states {
        if matches!(*state, SurfaceState::OpenMulti(_, tag) | SurfaceState::PartialExtra(_, tag) if tag == first)
        {
            *state = SurfaceState::OpenExtra(pts);
        }
    }
}

/// The bitstream of the picture the parser submits.
///
/// # Safety
///
/// `picture` comes from the parser's decode callback, which owns its bitstream until it returns.
#[allow(unsafe_code)]
unsafe fn picture_bitstream(picture: &CuvidPicParams) -> &[u8] {
    if picture.bitstream_data.is_null() {
        return &[];
    }
    // SAFETY: the parser's bitstream holds `bitstream_data_len` bytes (see above).
    unsafe {
        std::slice::from_raw_parts(picture.bitstream_data, picture.bitstream_data_len as usize)
    }
}

/// Records which reference slots a VP9 frame decoded into `surface` refreshes. A surface decoded
/// into again no longer holds what any other slot pointed to; an unreadable header leaves every
/// slot unknown.
fn update_vp9_slots(slots: &mut [Option<c_int>; 8], surface: c_int, header: Option<Vp9FrameSlots>) {
    let Some(Vp9FrameSlots::Refresh(refresh)) = header else {
        *slots = [None; 8];
        return;
    };
    for (index, slot) in slots.iter_mut().enumerate() {
        if refresh >> index & 1 == 1 {
            *slot = Some(surface);
        } else if *slot == Some(surface) {
            *slot = None;
        }
    }
}

fn display_surface<T>(
    states: &mut [SurfaceState],
    display: &mut DisplayOrder<T>,
    surface: c_int,
    timestamp: i64,
    picture: impl FnOnce(i64, bool) -> T,
) {
    let surface_state = usize::try_from(surface)
        .ok()
        .and_then(|slot| states.get_mut(slot))
        .map_or(SurfaceState::Closed, |state| {
            std::mem::replace(state, SurfaceState::Closed)
        });
    // The parser invents a timestamp for a further picture of a packet.
    let (pts, overwritten) = match surface_state {
        SurfaceState::OpenPartial => (timestamp, true),
        SurfaceState::OpenExtra(pts) => (pts, true),
        SurfaceState::PartialExtra(pts, first) => {
            display.deferred.push((first, picture(pts, true)));
            return;
        }
        SurfaceState::OpenMulti(pts, first) => {
            demote_multi_pictures(states, pts, first);
            display.ready.push_back(picture(pts, false));
            display.release(first);
            return;
        }
        SurfaceState::Closed | SurfaceState::Open => (timestamp, false),
    };

    display.ready.push_back(picture(pts, overwritten));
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
        let (Some(decoder), Some(stream_fmt)) = (st.decoder.clone(), st.stream_format) else {
            st.callback_error = Some(MediaError::Corrupt(
                "nvdec received display callback before sequence header".into(),
            ));
            return 0;
        };
        // SAFETY: the parser passes a valid `CUVIDPARSERDISPINFO` pointer for the callback.
        let disp = unsafe { &*info };
        display_surface(
            &mut st.surface_states,
            &mut st.displayed,
            disp.picture_index,
            disp.timestamp,
            |pts, overwritten| DisplayedPicture {
                decoder,
                surface: disp.picture_index,
                pts,
                width: stream_fmt.width,
                height: stream_fmt.height,
                bytes_per_sample: stream_fmt.bytes_per_sample,
                chroma_format: stream_fmt.chroma_format,
                progressive: disp.progressive_frame != 0,
                top_field_first: disp.top_field_first != 0,
                overwritten,
            },
        );
        1
    })
}

fn on_sequence(st: &mut CallbackState, fmt: &CuVideoFormat) -> Result<u32, MediaError> {
    let bit_depth = stream_bit_depth(fmt.bit_depth_luma_minus8, fmt.bit_depth_chroma_minus8);
    let configured = st
        .format
        .as_ref()
        .ok_or_else(|| MediaError::InvalidConfig("nvdec decoder is not configured".into()))?;
    let output_format = validate_stream_chroma(fmt.chroma_format, configured.pixel_format)?;
    let (width, height, display_rect, display) =
        checked_display_rect(fmt.display_area, fmt.coded_width, fmt.coded_height)?;

    validate_stream_bit_depth(bit_depth, configured.pixel_format)?;
    if width > st.pool_spec.width || height > st.pool_spec.height {
        return Err(MediaError::InvalidConfig(format!(
            "nvdec stream dimensions {width}x{height} exceed surface pool {}x{}",
            st.pool_spec.width, st.pool_spec.height
        )));
    }

    let target_width = align_even_u32(width)?;
    let target_height = align_even_u32(height)?;

    let min_surfaces = u32::from(fmt.min_num_decode_surfaces).max(1);

    if let Some(existing) = st.stream_format {
        let unused = st
            .decoder
            .as_ref()
            .is_none_or(|d| d.decodes.load(Ordering::Relaxed) == 0);
        // Active mappings (`self.mapped`) or queued `DisplayedPicture`s hold extra `Arc` clones
        // of the current `DecoderHandle`.
        let has_active_refs = st
            .decoder
            .as_ref()
            .is_some_and(|d| Arc::strong_count(d) > 1);
        let fits = existing.codec == fmt.codec
            && existing.chroma_format == fmt.chroma_format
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
        // A frame decoded before the format change cannot be shown after it.
        st.vp9_slots = [None; 8];
        if fits && !has_active_refs {
            let decoder = st
                .decoder
                .clone()
                .ok_or_else(|| MediaError::InvalidConfig("nvdec decoder handle missing".into()))?;
            let mut reconfig = CuvidReconfigureDecoderInfo {
                width: fmt.coded_width,
                height: fmt.coded_height,
                target_width,
                target_height,
                num_decode_surfaces: existing.surfaces,
                display_area: display_rect,
                ..CuvidReconfigureDecoderInfo::default()
            };
            let reconfig_started = Instant::now();
            #[allow(unsafe_code)]
            // SAFETY: `decoder.handle` is live with zero active mappings/displayed pictures,
            // `reconfig` is within max dimensions, and the primary CUDA context is current.
            let code = unsafe { (st.cuvid.fns.reconfigure_decoder)(decoder.handle, &mut reconfig) };
            st.driver_stats.reconfigure.record_duration(
                reconfig_started.elapsed(),
                st.config.slow_driver_call_threshold_ns,
            );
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
        if !fits && !unused {
            return Err(MediaError::Unsupported(
                "nvdec stream changed beyond active decoder limits; call configure() to rebuild"
                    .into(),
            ));
        }
        // Create a fresh `DecoderHandle` when the existing decoder was unused or when an in-range
        // format change arrives while active mappings/displayed frames still reference the old
        // handle. Clear stale decode-queue entries belonging to the replaced handle.
        st.decoder = None;
        st.stream_format = None;
        st.decoding.clear();
        st.surface_states.clear();
        st.displayed.release_all();
    }

    let caps = query_decoder_caps(
        &st.cuvid,
        &st.gpu,
        DecoderCapsQuery {
            codec: fmt.codec,
            chroma_format: fmt.chroma_format,
            bit_depth,
            output_format,
            width: fmt.coded_width,
            height: fmt.coded_height,
        },
    )?;

    let (max_width, max_height) = resolve_max_coded_size(
        fmt.coded_width,
        fmt.coded_height,
        st.config.max_coded_width,
        st.config.max_coded_height,
        st.config.coded_size_round_up,
        caps.max_width,
        caps.max_height,
    )?;
    let surfaces = choose_decode_surface_count(
        min_surfaces,
        st.config.extra_decode_surfaces,
        st.config.output_surfaces,
        max_width,
        max_height,
        configured.pixel_format,
        st.config.surface_memory_budget_bytes,
    );
    let mut create = CuvidDecodeCreateInfo {
        width: to_c_ulong(fmt.coded_width),
        height: to_c_ulong(fmt.coded_height),
        num_decode_surfaces: to_c_ulong(surfaces),
        codec_type: fmt.codec,
        chroma_format: fmt.chroma_format,
        creation_flags: to_c_ulong(CUDA_VIDEO_CREATE_PREFER_CUVID),
        bit_depth_minus8: c_ulong::from(bit_depth - 8),
        max_width: to_c_ulong(max_width),
        max_height: to_c_ulong(max_height),
        display_area: display_rect,
        output_format,
        deinterlace_mode: CUDA_VIDEO_DEINTERLACE_MODE_WEAVE,
        target_width: to_c_ulong(target_width),
        target_height: to_c_ulong(target_height),
        num_output_surfaces: to_c_ulong(st.config.output_surfaces),
        ..CuvidDecodeCreateInfo::default()
    };
    let mut handle: CuVideoDecoder = std::ptr::null_mut();
    let create_started = Instant::now();
    #[allow(unsafe_code)]
    // SAFETY: `create` has validated parameters, `handle` is an out pointer, and the primary CUDA
    // context is current (`parse_chunk_on` entered it).
    let code = unsafe { (st.cuvid.fns.create_decoder)(&mut handle, &mut create) };
    st.driver_stats.create.record_duration(
        create_started.elapsed(),
        st.config.slow_driver_call_threshold_ns,
    );
    check_cuvid(&st.gpu, "cuvidCreateDecoder", code)?;

    st.decoder = Some(Arc::new(DecoderHandle {
        cuvid: Arc::clone(&st.cuvid),
        gpu: Arc::clone(&st.gpu),
        lanes: Arc::clone(&st.lanes),
        handle,
        decodes: AtomicU64::new(0),
    }));
    st.stream_format = Some(StreamFormat {
        codec: fmt.codec,
        chroma_format: fmt.chroma_format,
        coded_width: fmt.coded_width,
        coded_height: fmt.coded_height,
        max_width,
        max_height,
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

/// Resolves `(ulMaxWidth, ulMaxHeight)` for `cuvidCreateDecoder` from the initial stream coded
/// size, optional configured maximums, optional pixel rounding granularity, and GPU caps.
///
/// Rounds `(coded_w, coded_h)` up to `round_up` when `round_up > 1` (falling back to GPU caps on
/// overflow), raises each axis to any configured maximum, and clamps to `[coded_dim, cap_max_dim]`.
///
/// # Errors
///
/// Returns [`MediaError::Corrupt`] if `coded_w == 0` or `coded_h == 0`, or
/// [`MediaError::Unsupported`] if `(coded_w, coded_h)` exceeds `(cap_max_w, cap_max_h)`.
pub fn resolve_max_coded_size(
    coded_w: u32,
    coded_h: u32,
    cfg_max_w: Option<u32>,
    cfg_max_h: Option<u32>,
    round_up: u32,
    cap_max_w: u32,
    cap_max_h: u32,
) -> Result<(u32, u32), MediaError> {
    if coded_w == 0 || coded_h == 0 {
        return Err(MediaError::Corrupt(format!(
            "nvdec coded dimensions must be non-zero, got {coded_w}x{coded_h}"
        )));
    }
    if coded_w > cap_max_w || coded_h > cap_max_h {
        return Err(MediaError::Unsupported(format!(
            "nvdec coded dimensions {coded_w}x{coded_h} exceed GPU maximum {cap_max_w}x{cap_max_h}"
        )));
    }
    let round_dim = |dim: u32, cap: u32| -> u32 {
        if round_up <= 1 {
            return dim;
        }
        dim.checked_next_multiple_of(round_up).unwrap_or(cap)
    };
    let mut max_w = round_dim(coded_w, cap_max_w);
    let mut max_h = round_dim(coded_h, cap_max_h);
    if let Some(cfg_w) = cfg_max_w {
        max_w = max_w.max(cfg_w);
    }
    if let Some(cfg_h) = cfg_max_h {
        max_h = max_h.max(cfg_h);
    }
    Ok((
        max_w.clamp(coded_w, cap_max_w),
        max_h.clamp(coded_h, cap_max_h),
    ))
}

/// Computes the NVDEC internal decode surface count bounded by [`MAX_DECODE_SURFACES`] and an
/// optional device-memory budget in bytes.
///
/// When `budget_bytes` is `Some`, estimates per-surface bytes from `(pixel_format, max_width,
/// even-aligned max_height)`, subtracts `output_surfaces` from the total surfaces that fit, and
/// clamps the result to `[min_surfaces.clamp(1, MAX_DECODE_SURFACES), requested]`. Never drops
/// below `min_surfaces` so the stream remains decodable.
pub fn choose_decode_surface_count(
    min_surfaces: u32,
    extra_surfaces: u32,
    output_surfaces: u32,
    max_width: u32,
    max_height: u32,
    pixel_format: PixelFormat,
    budget_bytes: Option<u64>,
) -> u32 {
    let floor = min_surfaces.clamp(1, MAX_DECODE_SURFACES);
    let requested = min_surfaces
        .saturating_add(extra_surfaces)
        .clamp(floor, MAX_DECODE_SURFACES);
    let Some(budget) = budget_bytes else {
        return requested;
    };
    let Some(bytes_per_surface) =
        estimated_decode_surface_bytes(pixel_format, max_width, max_height)
    else {
        return floor;
    };
    if bytes_per_surface == 0 {
        return requested;
    }
    let total_fit = budget / bytes_per_surface;
    let decode_fit = total_fit.saturating_sub(u64::from(output_surfaces));
    let fit_u32 = u32::try_from(decode_fit).unwrap_or(u32::MAX);
    fit_u32.clamp(floor, requested)
}

fn estimated_decode_surface_bytes(
    pixel_format: PixelFormat,
    max_width: u32,
    max_height: u32,
) -> Option<u64> {
    if max_width == 0 || max_height == 0 {
        return Some(0);
    }
    let w = u64::from(max_width);
    let h = u64::from(max_height).checked_add(1)? & !1;
    let luma_pixels = w.checked_mul(h)?;
    match pixel_format {
        PixelFormat::Nv12 | PixelFormat::Iyuv => w.checked_mul(h / 2)?.checked_mul(3),
        PixelFormat::Nv16 => luma_pixels.checked_mul(2),
        PixelFormat::P210 => luma_pixels.checked_mul(4),
        PixelFormat::P010 | PixelFormat::P012 | PixelFormat::Yuv444P8 => luma_pixels.checked_mul(3),
        PixelFormat::Yuv444P10 | PixelFormat::Yuv444P12 => luma_pixels.checked_mul(6),
        PixelFormat::Rgba8 | PixelFormat::Bgra8 | PixelFormat::Rgba10 | PixelFormat::Bgra10 => {
            luma_pixels.checked_mul(4)
        }
    }
}

#[inline]
#[allow(clippy::unnecessary_cast)]
const fn to_c_ulong(value: u32) -> c_ulong {
    // Widens u32 -> u64 on LP64 Unix and is an identity cast on LLP64 Windows.
    value as c_ulong
}

#[inline]
fn has_spare_surface_for(surfaces: u32, min_surfaces: u32, displayed: u32) -> bool {
    let spare = surfaces.saturating_sub(min_surfaces);
    spare <= 1 || displayed.saturating_add(1) < spare
}

#[inline]
fn align_even_u32(dim: u32) -> Result<u32, MediaError> {
    dim.checked_add(1)
        .map(|v| v & !1)
        .ok_or_else(|| MediaError::Corrupt(format!("nvdec dimension {dim} overflows alignment")))
}

fn decode_pixel_format_params(
    pixel_format: PixelFormat,
) -> Result<(CudaVideoChromaFormat, u8, CudaVideoSurfaceFormat), MediaError> {
    match pixel_format {
        PixelFormat::Nv12 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_NV12,
        )),
        PixelFormat::P010 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_P016,
        )),
        PixelFormat::Nv16 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_422,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_NV16,
        )),
        PixelFormat::P210 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_422,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_P216,
        )),
        PixelFormat::Yuv444P8 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444,
        )),
        PixelFormat::Yuv444P10 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT,
        )),
        PixelFormat::P012 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            12,
            CUDA_VIDEO_SURFACE_FORMAT_P016,
        )),
        PixelFormat::Yuv444P12 => Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            12,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT,
        )),
        other => Err(MediaError::Unsupported(format!(
            "nvdec output does not support pixel format {other:?}; expected Nv12, P010, P012, Nv16, P210, Yuv444P8, Yuv444P10, or Yuv444P12"
        ))),
    }
}

/// Stream bit depth: the larger of the luma and chroma depths.
fn stream_bit_depth(luma_minus8: u8, chroma_minus8: u8) -> u8 {
    luma_minus8.max(chroma_minus8).saturating_add(8)
}

/// Refuses a stream deeper than 12 bits with `Unsupported`, and a stream whose depth class
/// (8, 9-10 or 11-12 bits) differs from the configured format's with `InvalidConfig`.
fn validate_stream_bit_depth(
    stream_bit_depth: u8,
    configured_format: PixelFormat,
) -> Result<(), MediaError> {
    if stream_bit_depth > 12 {
        return Err(MediaError::Unsupported(format!(
            "nvdec {stream_bit_depth}-bit stream is unsupported (only 8-bit, 10-bit and 12-bit are supported)"
        )));
    }
    let (_, configured_bit_depth, _) = decode_pixel_format_params(configured_format)?;
    let depth_class = |depth: u8| match depth {
        ..=8 => 8,
        9..=10 => 10,
        _ => 12,
    };
    if depth_class(stream_bit_depth) != configured_bit_depth {
        return Err(MediaError::InvalidConfig(format!(
            "nvdec stream is {stream_bit_depth}-bit, but decoder was configured for {configured_format:?}"
        )));
    }
    Ok(())
}

fn validate_stream_chroma(
    stream_chroma: CudaVideoChromaFormat,
    configured_format: PixelFormat,
) -> Result<CudaVideoSurfaceFormat, MediaError> {
    if stream_chroma != CUDA_VIDEO_CHROMA_FORMAT_420
        && stream_chroma != CUDA_VIDEO_CHROMA_FORMAT_422
        && stream_chroma != CUDA_VIDEO_CHROMA_FORMAT_444
    {
        return Err(MediaError::Unsupported(format!(
            "nvdec chroma format {stream_chroma} ({}) is unsupported (only 4:2:0, 4:2:2 and 4:4:4 are supported)",
            chroma_format_name(stream_chroma)
        )));
    }
    let (expected_chroma, _, output_format) = decode_pixel_format_params(configured_format)?;
    if stream_chroma != expected_chroma {
        return Err(MediaError::Unsupported(format!(
            "nvdec stream chroma format {stream_chroma} ({}) does not match configured pixel format {configured_format:?} ({})",
            chroma_format_name(stream_chroma),
            chroma_format_name(expected_chroma)
        )));
    }
    Ok(output_format)
}

#[inline]
const fn chroma_format_name(chroma: CudaVideoChromaFormat) -> &'static str {
    match chroma {
        0 => "monochrome",
        CUDA_VIDEO_CHROMA_FORMAT_420 => "4:2:0",
        CUDA_VIDEO_CHROMA_FORMAT_422 => "4:2:2",
        CUDA_VIDEO_CHROMA_FORMAT_444 => "4:4:4",
        _ => "unknown",
    }
}

fn copy_row_bytes_420(width: u32, bytes_per_sample: u32) -> Result<(usize, usize), MediaError> {
    let y_bytes = width
        .checked_mul(bytes_per_sample)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| MediaError::InvalidConfig("Y row byte width overflows usize".into()))?;
    let uv_bytes = width
        .div_ceil(2)
        .checked_mul(2)
        .and_then(|v| v.checked_mul(bytes_per_sample))
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| MediaError::InvalidConfig("UV row byte width overflows usize".into()))?;
    Ok((y_bytes, uv_bytes))
}

fn copy_row_bytes_444(width: u32, bytes_per_sample: u32) -> Result<usize, MediaError> {
    width
        .checked_mul(bytes_per_sample)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| MediaError::InvalidConfig("4:4:4 row byte width overflows usize".into()))
}

type CheckedDisplayRect = (u32, u32, CuvidShortRect, (i32, i32, i32, i32));

fn checked_display_rect(
    area: CuvidIntRect,
    coded_width: u32,
    coded_height: u32,
) -> Result<CheckedDisplayRect, MediaError> {
    if area.left < 0 || area.top < 0 || area.right < area.left || area.bottom < area.top {
        return Err(MediaError::Corrupt(format!(
            "nvdec sequence header reported invalid display_area ({}, {}, {}, {})",
            area.left, area.top, area.right, area.bottom
        )));
    }
    let disp_w_i32 = area
        .right
        .checked_sub(area.left)
        .ok_or_else(|| MediaError::Corrupt("nvdec display_area width overflow".into()))?;
    let disp_h_i32 = area
        .bottom
        .checked_sub(area.top)
        .ok_or_else(|| MediaError::Corrupt("nvdec display_area height overflow".into()))?;

    let (width, height, display) = if disp_w_i32 > 0 && disp_h_i32 > 0 {
        (
            disp_w_i32 as u32,
            disp_h_i32 as u32,
            (area.left, area.top, area.right, area.bottom),
        )
    } else {
        let coded_w_i32 = i32::try_from(coded_width).map_err(|_| {
            MediaError::Corrupt(format!("nvdec coded_width {coded_width} overflows i32"))
        })?;
        let coded_h_i32 = i32::try_from(coded_height).map_err(|_| {
            MediaError::Corrupt(format!("nvdec coded_height {coded_height} overflows i32"))
        })?;
        (coded_width, coded_height, (0, 0, coded_w_i32, coded_h_i32))
    };

    if width == 0 || height == 0 {
        return Err(MediaError::Corrupt(format!(
            "nvdec sequence header reported zero dimensions ({width}x{height})"
        )));
    }

    let short_rect = CuvidShortRect {
        left: i16::try_from(display.0).map_err(|_| {
            MediaError::Corrupt(format!(
                "nvdec display_area.left {} overflows i16",
                display.0
            ))
        })?,
        top: i16::try_from(display.1).map_err(|_| {
            MediaError::Corrupt(format!(
                "nvdec display_area.top {} overflows i16",
                display.1
            ))
        })?,
        right: i16::try_from(display.2).map_err(|_| {
            MediaError::Corrupt(format!(
                "nvdec display_area.right {} overflows i16",
                display.2
            ))
        })?,
        bottom: i16::try_from(display.3).map_err(|_| {
            MediaError::Corrupt(format!(
                "nvdec display_area.bottom {} overflows i16",
                display.3
            ))
        })?,
    };
    Ok((width, height, short_rect, display))
}

#[derive(Clone, Copy)]
struct DecoderCapsQuery {
    codec: CudaVideoCodec,
    chroma_format: CudaVideoChromaFormat,
    bit_depth: u8,
    output_format: CudaVideoSurfaceFormat,
    width: u32,
    height: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DecoderCaps {
    max_width: u32,
    max_height: u32,
}

fn query_decoder_caps(
    cuvid: &NvcuvidLib,
    gpu: &CudaGpu,
    query: DecoderCapsQuery,
) -> Result<DecoderCaps, MediaError> {
    let _ctx = gpu
        .device()
        .enter()
        .map_err(|err| cuda_error_to_media(gpu, err))?;
    let mut caps = CuvidDecodeCaps {
        codec_type: query.codec,
        chroma_format: query.chroma_format,
        bit_depth_minus8: u32::from(query.bit_depth.saturating_sub(8)),
        ..CuvidDecodeCaps::default()
    };
    #[allow(unsafe_code)]
    // SAFETY: `caps` is a valid in/out `CUVIDDECODECAPS` struct and the primary context is current.
    let code = unsafe { (cuvid.fns.get_decoder_caps)(&mut caps) };
    check_cuvid(gpu, "cuvidGetDecoderCaps", code)?;
    if caps.is_supported == 0 {
        return Err(MediaError::Unsupported(format!(
            "nvdec codec {} at {}-bit {} is not supported by this GPU",
            query.codec,
            query.bit_depth,
            chroma_format_name(query.chroma_format)
        )));
    }
    if query.width < u32::from(caps.min_width) || query.height < u32::from(caps.min_height) {
        return Err(MediaError::Unsupported(format!(
            "nvdec dimensions {}x{} are below GPU minimum {}x{}",
            query.width, query.height, caps.min_width, caps.min_height
        )));
    }
    if query.width > caps.max_width || query.height > caps.max_height {
        return Err(MediaError::Unsupported(format!(
            "nvdec dimensions {}x{} exceed GPU maximum {}x{}",
            query.width, query.height, caps.max_width, caps.max_height
        )));
    }
    if caps.output_format_mask & (1u16 << query.output_format) == 0 {
        return Err(MediaError::Unsupported(format!(
            "nvdec output surface format {} is unsupported (mask {:#x})",
            query.output_format, caps.output_format_mask
        )));
    }
    Ok(DecoderCaps {
        max_width: caps.max_width,
        max_height: caps.max_height,
    })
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
        gpu.device().failure_domain().declare_dead();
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
        gpu.device().failure_domain().declare_dead();
        MediaError::DeviceLost(format!(
            "{call} failed with device fault {message} ({code})"
        ))
    } else if matches!(code, CUDA_ERROR_OUT_OF_MEMORY | CUDA_ERROR_INVALID_HANDLE) {
        MediaError::Driver {
            call,
            code,
            message,
        }
    } else {
        MediaError::Corrupt(format!("{call} failed: {message} ({code})"))
    }
}

/// Reports an error of a packet that was accepted. Only a terminal error reaches the caller as
/// `Failed`; any other error is covered by the packet's own picture output.
fn report_accepted_error(err: MediaError, out: &mut Vec<DecodeOutput>) {
    if is_terminal(&err) {
        out.push(DecodeOutput::Failed(err));
    }
}

/// Whether `err` ends the stream rather than one packet.
fn is_terminal(err: &MediaError) -> bool {
    matches!(
        err,
        MediaError::DeviceLost(_) | MediaError::Unsupported(_) | MediaError::InvalidConfig(_)
    )
}

fn cuda_error_to_media(gpu: &CudaGpu, err: CudaError) -> MediaError {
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

fn gpu_error_to_media(gpu: &CudaGpu, err: GpuError) -> MediaError {
    match err {
        GpuError::Busy => MediaError::Busy,
        GpuError::Fault { .. } | GpuError::Poisoned(_) | GpuError::DeclaredDead => {
            gpu.device().failure_domain().declare_dead();
            MediaError::DeviceLost(err.to_string())
        }
        other => MediaError::Gpu(other),
    }
}

#[cfg(test)]
#[path = "../../tests/unit/nvdec/decoder.rs"]
mod tests;
