//! Backend-neutral video encoder configuration, trait, and two-key [`EncodeSession`].
//!
//! [`EncodeSession`] separates submission (`submit`) from bitstream locking (`pump_locks` /
//! `on_lock_done`) so filling all bitstream buffers never deadlocks the submission path.
//!
//! With `b_frames > 0` or `lookahead_depth > 0` the encoder holds frames for reordering:
//! [`EncodeStatus::Busy`] means it kept the buffer and fills it on a later submit or on
//! [`EncodeSession::drain`]. Locks stay in submission order; each locked frame carries the pts,
//! picture type and tag the encoder reports, which are not those of the submit that supplied its
//! buffer.
//!
//! Thread safety: config and metadata value types are `Send + Sync`. [`VideoEncoder`] and
//! [`EncodeSession`] are `Send` and driven by one owner at a time via `&mut self`.

use std::collections::VecDeque;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::time::Instant;

use euhedral_data_structures::queues::PlainQueue;
use euhedral_graph::Marker;

use crate::buf::{MediaBuf, MediaBufPool};
use crate::completion_clock::CompletionClock;
use crate::error::MediaError;
use crate::lock_runner::{
    BitstreamLockRunner, BitstreamLocker, FailedLockDisposition, LockOutcome, LockRequest,
};
use crate::types::{ColorInfo, PixelFormat, Rational, Timestamp, VideoCodec};

/// Encoder rate-control mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateControl {
    /// Constant bitrate in kilobits per second.
    Cbr { bitrate_kbps: u32 },
    /// Variable bitrate with target average/peak kilobits per second and quality bounds.
    Vbr {
        average_kbps: u32,
        max_kbps: u32,
        target_quality: u8,
        max_qp: u8,
    },
    /// Constant quantization parameters for I, P, and B pictures.
    ConstQp { qp_i: u8, qp_p: u8, qp_b: u8 },
}

impl RateControl {
    /// Validates bitrate bounds.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] when required bitrates are zero or `max_kbps < average_kbps`.
    pub fn validate(&self) -> Result<(), MediaError> {
        match *self {
            Self::Cbr { bitrate_kbps } => {
                if bitrate_kbps == 0 {
                    return Err(MediaError::InvalidConfig(
                        "CBR bitrate_kbps must be non-zero, got 0".into(),
                    ));
                }
            }
            Self::Vbr {
                average_kbps,
                max_kbps,
                ..
            } => {
                if average_kbps == 0 {
                    return Err(MediaError::InvalidConfig(
                        "VBR average_kbps must be non-zero, got 0".into(),
                    ));
                }
                if max_kbps < average_kbps {
                    return Err(MediaError::InvalidConfig(format!(
                        "VBR max_kbps ({max_kbps}) must be >= average_kbps ({average_kbps})"
                    )));
                }
            }
            Self::ConstQp { .. } => {}
        }
        Ok(())
    }
}

/// Speed-versus-quality encoder preset (`P1` fastest to `P7` highest quality).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EncodePreset {
    P1 = 1,
    P2 = 2,
    P3 = 3,
    P4 = 4,
    P5 = 5,
    P6 = 6,
    P7 = 7,
}

impl EncodePreset {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes an [`EncodePreset`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::P1),
            2 => Some(Self::P2),
            3 => Some(Self::P3),
            4 => Some(Self::P4),
            5 => Some(Self::P5),
            6 => Some(Self::P6),
            7 => Some(Self::P7),
            _ => None,
        }
    }
}

/// Encoder latency and quality tuning profile.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EncodeTuning {
    HighQuality = 1,
    LowLatency = 2,
    UltraLowLatency = 3,
    Lossless = 4,
}

impl EncodeTuning {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes an [`EncodeTuning`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::HighQuality),
            2 => Some(Self::LowLatency),
            3 => Some(Self::UltraLowLatency),
            4 => Some(Self::Lossless),
            _ => None,
        }
    }
}

/// Multi-engine split-frame encoding policy.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SplitFrameMode {
    Auto = 0,
    Disabled = 1,
    ForcedTwo = 2,
}

impl SplitFrameMode {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a [`SplitFrameMode`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Auto),
            1 => Some(Self::Disabled),
            2 => Some(Self::ForcedTwo),
            _ => None,
        }
    }
}

/// Multi-pass rate-control analysis mode.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MultiPassMode {
    Disabled = 0,
    QuarterResolution = 1,
    FullResolution = 2,
}

impl MultiPassMode {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a [`MultiPassMode`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Disabled),
            1 => Some(Self::QuarterResolution),
            2 => Some(Self::FullResolution),
            _ => None,
        }
    }
}

/// Gradual intra-refresh configuration for video encoding.
///
/// Spreads intra macroblocks/CTUs across `count` consecutive frames every `period` frames so a
/// decoder can recover from packet loss without full IDR bitrate spikes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntraRefreshConfig {
    /// Interval in frames between the starts of successive intra-refresh waves.
    pub period: u32,
    /// Duration in frames of each intra-refresh wave (must be `> 0` and `< period`).
    pub count: u32,
    /// Emit recovery-point SEI messages (`H.264` and `HEVC` only; unsupported on `AV1`).
    pub recovery_point_sei: bool,
}

impl IntraRefreshConfig {
    /// Creates an intra-refresh configuration with `recovery_point_sei` enabled by default.
    #[inline]
    pub const fn new(period: u32, count: u32) -> Self {
        Self {
            period,
            count,
            recovery_point_sei: true,
        }
    }

    /// Sets whether recovery-point SEI messages are emitted alongside intra-refresh waves.
    #[inline]
    pub const fn with_recovery_point_sei(mut self, enabled: bool) -> Self {
        self.recovery_point_sei = enabled;
        self
    }

    /// Validates intra-refresh period and wave length bounds.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `count == 0` or `period <= count`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.count == 0 {
            return Err(MediaError::InvalidConfig(
                "intra_refresh count must be non-zero, got 0".into(),
            ));
        }
        if self.period <= self.count {
            return Err(MediaError::InvalidConfig(format!(
                "intra_refresh period ({}) must be greater than count ({})",
                self.period, self.count
            )));
        }
        Ok(())
    }
}

/// Configuration for opening a [`VideoEncoder`] session.
#[derive(Clone, Debug, PartialEq)]
pub struct EncodeConfig {
    pub codec: VideoCodec,
    pub width: u32,
    pub height: u32,
    pub pixel_format: PixelFormat,
    pub rate: Rational,
    pub color: ColorInfo,
    pub preset: EncodePreset,
    pub tuning: EncodeTuning,
    pub rate_control: RateControl,
    pub vbv_seconds: f32,
    pub gop_length: u32,
    /// Consecutive B-frames between reference frames (`0` disables reordering).
    pub b_frames: u8,
    pub repeat_headers_on_idr: bool,
    pub split_frame: SplitFrameMode,
    pub multipass: MultiPassMode,
    /// Bitstream buffer count; at least `b_frames + lookahead_depth + extra_output_delay + 1` so the encoder can hold
    /// its reorder and lookahead frames and still accept the frame that releases them.
    pub bitstream_buffers: usize,
    pub intra_refresh: Option<IntraRefreshConfig>,
    /// Rate-control lookahead depth in frames (`0` disables lookahead). The encoder reads an
    /// input again until its frame is output, so a surface slot or host buffer is reusable only
    /// after [`EncodeSession::on_lock_done`] returns that frame.
    pub lookahead_depth: u8,
    /// Extra frames of output delay: the session locks a frame only after this many more submits
    /// than `b_frames + lookahead_depth` require, and `bitstream_buffers` must cover them. `0` is
    /// right for most devices; raise it if locks return stale or invalid data on a given driver
    /// or card. At most [`MAX_EXTRA_OUTPUT_DELAY`].
    pub extra_output_delay: u8,
}

/// Largest accepted [`EncodeConfig::extra_output_delay`].
pub const MAX_EXTRA_OUTPUT_DELAY: u8 = 8;

impl EncodeConfig {
    fn minimum_bitstream_buffers(&self) -> usize {
        usize::from(self.b_frames)
            + usize::from(self.lookahead_depth)
            + usize::from(self.extra_output_delay)
            + 1
    }

    /// Enables gradual intra refresh on this encode configuration.
    #[inline]
    pub const fn with_intra_refresh(mut self, config: IntraRefreshConfig) -> Self {
        self.intra_refresh = Some(config);
        self
    }

    /// Validates dimensions, frame rate, rate control, VBV duration, intra refresh, and bitstream
    /// buffer count.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] naming the rejected field and value.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.width == 0 || self.height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "encode dimensions must be non-zero, got {}x{}",
                self.width, self.height
            )));
        }
        if self.rate.num == 0 || self.rate.den == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "encode frame rate must have non-zero num and den, got {}/{}",
                self.rate.num, self.rate.den
            )));
        }
        self.rate_control.validate()?;
        if !self.vbv_seconds.is_finite() || self.vbv_seconds < 0.0 {
            return Err(MediaError::InvalidConfig(format!(
                "encode vbv_seconds must be finite and >= 0.0, got {}",
                self.vbv_seconds
            )));
        }
        if self.bitstream_buffers == 0 {
            return Err(MediaError::InvalidConfig(
                "encode bitstream_buffers must be non-zero, got 0".into(),
            ));
        }
        if self.extra_output_delay > MAX_EXTRA_OUTPUT_DELAY {
            return Err(MediaError::InvalidConfig(format!(
                "encode extra_output_delay must be at most {MAX_EXTRA_OUTPUT_DELAY}, got {}",
                self.extra_output_delay
            )));
        }
        let min_buffers = self.minimum_bitstream_buffers();
        if self.bitstream_buffers < min_buffers {
            return Err(MediaError::InvalidConfig(format!(
                "encode bitstream_buffers must be at least b_frames ({}) + lookahead_depth ({}) \
                 + extra_output_delay ({}) + 1 = {min_buffers}, got {}",
                self.b_frames,
                self.lookahead_depth,
                self.extra_output_delay,
                self.bitstream_buffers
            )));
        }
        if let Some(ir) = self.intra_refresh {
            ir.validate()?;
            if self.b_frames > 0 {
                return Err(MediaError::InvalidConfig(format!(
                    "intra_refresh requires b_frames == 0, got {}",
                    self.b_frames
                )));
            }
        }
        Ok(())
    }
}

/// Per-frame metadata accompanying an [`EncodeInput`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodeMeta {
    pub tag: u64,
    pub pts: Timestamp,
    pub force_idr: bool,
}

/// Uncompressed picture input handed to a [`VideoEncoder`].
#[derive(Debug)]
pub enum EncodeInput {
    /// Pre-registered surface pool slot, optionally ordered behind a GPU [`Marker`].
    RegisteredSurface {
        slot: u32,
        wait_marker: Option<Marker>,
    },
    /// Host memory picture buffer.
    Host {
        width: u32,
        height: u32,
        stride: u32,
        pixel_format: PixelFormat,
        data: MediaBuf,
    },
}

/// Outcome of an accepted [`VideoEncoder::submit`] call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeStatus {
    /// Frame was queued into the provided bitstream buffer index.
    Queued,
    /// Frame was accepted into encoder lookahead/reorder state. The encoder keeps the bitstream
    /// buffer and fills it on a later submit or drain; the buffer must not be reused or locked
    /// until then.
    Busy,
}

/// Backend-neutral asynchronous video encoder driven by one owner via `&mut self`.
///
/// Refusal contract: if [`submit`](Self::submit) returns `Err((input, err))`, `input` is returned
/// untouched and `buffer_index` was not consumed.
///
/// Reordering contract: after [`EncodeStatus::Busy`] the encoder owns `buffer_index` until a later
/// `Queued` submit or [`drain`](Self::drain) fills it; buffers are locked in submission order.
pub trait VideoEncoder: Send {
    fn configure(&mut self, config: &EncodeConfig) -> Result<Vec<u8>, MediaError>;

    fn bitstream_buffer_count(&self) -> usize;

    fn locker(&self) -> Arc<dyn BitstreamLocker>;

    fn submit(
        &mut self,
        input: EncodeInput,
        meta: EncodeMeta,
        buffer_index: usize,
    ) -> Result<EncodeStatus, (EncodeInput, MediaError)>;

    fn reconfigure_bitrate(&mut self, rate_control: RateControl) -> Result<(), MediaError>;

    /// Ends the stream: the encoder fills every buffer it held, and each is then locked normally.
    ///
    /// # Errors
    ///
    /// Returns the error when the encoder could not confirm the end of stream; held buffers stay
    /// owned by the encoder.
    fn drain(&mut self) -> Result<(), MediaError>;

    /// Resets the encoder: held frames are discarded, never locked.
    ///
    /// # Errors
    ///
    /// Returns the error when the encoder could not confirm the reset; held buffers stay owned by
    /// the encoder.
    fn flush(&mut self) -> Result<(), MediaError>;

    /// Reports that the frame submitted with `pts` was locked, so its input is no longer needed.
    /// Only called for reordering encoders, whose in-flight pts values are distinct.
    fn frame_locked(&mut self, pts: Timestamp);
}

#[derive(Debug)]
enum BufferState {
    Free,
    /// Kept by the encoder (`Busy`) until a later submit or drain fills it.
    Retained,
    Queued,
    Dispatched {
        epoch: u64,
        lock: PendingLock,
        receipt: Arc<AtomicU8>,
    },
    Retry(PendingLock),
    Unavailable,
}

/// A buffer the encoder kept for reordering, in submission order.
#[derive(Clone, Copy, Debug)]
struct Retained {
    /// 1-based submit count within the stream.
    seq: u64,
    tag: u64,
    pts: Timestamp,
    buffer_index: usize,
    idr: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PendingLock {
    tag: u64,
    pts: Timestamp,
    buffer_index: usize,
    idr: bool,
    finished_at: Instant,
    due_at: Instant,
}

const LOCK_PENDING: u8 = 0;
const LOCK_DELIVERED: u8 = 1;
const LOCK_ABANDONED: u8 = 2;

struct LockDelivery(Arc<AtomicU8>);

impl LockDelivery {
    fn deliver(self, callback: impl FnOnce(LockOutcome), outcome: LockOutcome) {
        self.0.store(LOCK_DELIVERED, Ordering::Release);
        callback(outcome);
    }
}

impl Drop for LockDelivery {
    fn drop(&mut self) {
        let _ = self.0.compare_exchange(
            LOCK_PENDING,
            LOCK_ABANDONED,
            Ordering::Release,
            Ordering::Relaxed,
        );
    }
}

const REORDERED_UNLOCK_FAILURE: &str = "a frame was lost after an unsuccessful unlock";

/// Plain single-owner encode session implementing two-key discipline: frame submission and
/// bitstream locking progress independently so full bitstream buffers never deadlock submits.
pub struct EncodeSession<E: VideoEncoder> {
    encoder: E,
    free_buffers: PlainQueue<usize>,
    buffer_states: Vec<BufferState>,
    pending_locks: VecDeque<PendingLock>,
    retained: VecDeque<Retained>,
    submitted: u64,
    output_through: u64,
    lock_gate: u64,
    in_flight: Vec<(Timestamp, u64)>,
    idr_clock: CompletionClock,
    p_clock: CompletionClock,
    device_free: Option<Instant>,
    buf_pool: Arc<MediaBufPool>,
    headers: Vec<u8>,
    gop_length: u32,
    frames_since_idr: u32,
    epoch: u64,
    configured: bool,
    reorders: bool,
    draining: bool,
    failed: Option<&'static str>,
    unavailable_error: Option<MediaError>,
    surviving_buffers: usize,
    min_buffers: usize,
    reordered_lock: Option<usize>,
}

impl<E: VideoEncoder> fmt::Debug for EncodeSession<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EncodeSession")
            .field("configured", &self.configured)
            .field("epoch", &self.epoch)
            .field("free_buffers", &self.free_buffer_count())
            .field("pending_locks", &self.pending_locks.len())
            .field("retained", &self.retained.len())
            .field("idr_estimate", &self.idr_clock.estimate())
            .field("p_estimate", &self.p_clock.estimate())
            .finish_non_exhaustive()
    }
}

impl<E: VideoEncoder> EncodeSession<E> {
    /// Creates an unconfigured encode session with separate IDR and P [`CompletionClock`]s.
    pub fn new(
        encoder: E,
        buf_pool: Arc<MediaBufPool>,
        idr_clock: CompletionClock,
        p_clock: CompletionClock,
    ) -> Self {
        Self {
            encoder,
            free_buffers: PlainQueue::new(8),
            buffer_states: Vec::new(),
            pending_locks: VecDeque::new(),
            retained: VecDeque::new(),
            submitted: 0,
            output_through: 0,
            lock_gate: 0,
            in_flight: Vec::new(),
            idr_clock,
            p_clock,
            device_free: None,
            buf_pool,
            headers: Vec::new(),
            gop_length: 0,
            frames_since_idr: 0,
            epoch: 0,
            configured: false,
            reorders: false,
            draining: false,
            failed: None,
            unavailable_error: None,
            surviving_buffers: 0,
            min_buffers: 0,
            reordered_lock: None,
        }
    }

    /// Validates `config`, configures the underlying encoder, initializes the free bitstream
    /// buffer queue, and returns the encoder's out-of-band headers.
    ///
    /// Returns [`MediaError::Busy`] without changing the session while a dispatched lock
    /// still awaits [`on_lock_done`](Self::on_lock_done), even after a flush.
    pub fn configure(&mut self, config: &EncodeConfig) -> Result<&[u8], MediaError> {
        if self.buffer_states.iter().any(|state| {
            matches!(state, BufferState::Dispatched { receipt, .. }
                if receipt.load(Ordering::Acquire) != LOCK_ABANDONED)
        }) {
            return Err(MediaError::Busy);
        }
        config.validate()?;
        let headers = self.encoder.configure(config)?;
        let count = self.encoder.bitstream_buffer_count();
        if count == 0 {
            return Err(MediaError::InvalidConfig(
                "encoder reported 0 bitstream buffers after configure".into(),
            ));
        }

        self.epoch = self.epoch.wrapping_add(1);
        self.free_buffers = PlainQueue::bounded(count);
        self.buffer_states.clear();
        self.buffer_states.resize_with(count, || BufferState::Free);
        self.unavailable_error = None;
        self.surviving_buffers = count;
        self.min_buffers = config.minimum_bitstream_buffers();
        self.reordered_lock = None;
        for index in 0..count {
            let _ = self.free_buffers.offer(index);
        }
        self.pending_locks.clear();
        self.retained.clear();
        self.submitted = 0;
        self.output_through = 0;
        self.lock_gate = if config.lookahead_depth > 0 || config.extra_output_delay > 0 {
            u64::from(config.b_frames)
                + u64::from(config.lookahead_depth)
                + u64::from(config.extra_output_delay)
        } else {
            0
        };
        self.in_flight.clear();
        self.device_free = None;
        self.idr_clock.restart();
        self.p_clock.restart();
        if let Some(interval) = config.rate.frame_interval() {
            self.idr_clock.set_interval(interval);
            self.p_clock.set_interval(interval);
        }
        self.headers = headers;
        self.gop_length = config.gop_length;
        self.frames_since_idr = 0;
        self.reorders = config.b_frames > 0 || config.lookahead_depth > 0;
        self.draining = false;
        self.failed = None;
        self.configured = true;
        Ok(&self.headers)
    }

    /// Submits `input` at `now` using the next free bitstream buffer.
    ///
    /// Every submitted frame's buffer stays retained (not free) until the encoder has output it:
    /// after a `Queued` submit, and with lookahead after `b_frames + lookahead_depth` further
    /// submits, or after [`drain`](Self::drain). Released buffers are queued for locking in
    /// submission order. [`EncodeStatus::Busy`] means the encoder produced no output for this
    /// submit.
    ///
    /// Refusal contract: if the session is unconfigured or draining, no bitstream buffer is
    /// free, `meta.pts` is already in flight while the encoder reorders, or the encoder refuses
    /// the input, returns `Err((input, err))` untouched without leaking a buffer.
    pub fn submit(
        &mut self,
        input: EncodeInput,
        meta: EncodeMeta,
        now: Instant,
    ) -> Result<EncodeStatus, (EncodeInput, MediaError)> {
        if !self.configured {
            return Err((
                input,
                MediaError::InvalidConfig("encode session is not configured".into()),
            ));
        }
        if let Some(error) = &self.unavailable_error
            && self.surviving_buffers < self.min_buffers
        {
            return Err((input, error.clone()));
        }
        if let Some(cause) = self.failed {
            return Err((input, Self::failed_error(cause)));
        }
        if self.draining {
            return Err((input, MediaError::EndOfStream));
        }
        if self.reorders && self.in_flight.iter().any(|&(pts, _)| pts == meta.pts) {
            return Err((
                input,
                MediaError::InvalidConfig(format!(
                    "pts {} is already in flight; reordering encoders need distinct pts",
                    meta.pts.0
                )),
            ));
        }
        let Some(buffer_index) = self.free_buffers.poll() else {
            return Err((input, MediaError::Busy));
        };
        let status = match self.encoder.submit(input, meta, buffer_index) {
            Ok(status) => status,
            Err((input, err)) => {
                let disposition = self
                    .encoder
                    .locker()
                    .failed_lock_disposition(buffer_index, &err);
                if disposition == FailedLockDisposition::Unavailable {
                    self.buffer_states[buffer_index] = BufferState::Unavailable;
                    self.surviving_buffers -= 1;
                    self.unavailable_error = Some(err.clone());
                } else {
                    let _ = self.free_buffers.offer(buffer_index);
                }
                return Err((input, err));
            }
        };
        let idr = meta.force_idr
            || self.frames_since_idr == 0
            || (self.gop_length > 0 && self.frames_since_idr >= self.gop_length);
        self.frames_since_idr = if idr {
            1
        } else {
            self.frames_since_idr.saturating_add(1)
        };
        if self.reorders {
            self.in_flight.push((meta.pts, meta.tag));
        }
        self.submitted += 1;
        self.buffer_states[buffer_index] = BufferState::Retained;
        self.retained.push_back(Retained {
            seq: self.submitted,
            tag: meta.tag,
            pts: meta.pts,
            buffer_index,
            idr,
        });
        if status == EncodeStatus::Queued {
            self.output_through = self.submitted;
        }
        self.release_ready(now);
        Ok(status)
    }

    /// Ends the stream at `now`: stops accepting submits, makes the encoder fill every buffer it
    /// holds, and queues those locks in submission order behind the ones already queued. Every
    /// submitted frame then comes out through normal [`pump_locks`](Self::pump_locks) /
    /// [`on_lock_done`](Self::on_lock_done) rounds.
    ///
    /// Idempotent once the encoder confirmed the end of stream. A new stream starts after
    /// [`flush`](Self::flush) or [`configure`](Self::configure).
    ///
    /// # Errors
    ///
    /// [`MediaError::InvalidConfig`] if unconfigured, or the encoder's error when it could not
    /// confirm the end of stream; held buffers then stay retained and the session keeps accepting.
    pub fn drain(&mut self, now: Instant) -> Result<(), MediaError> {
        if !self.configured {
            return Err(MediaError::InvalidConfig(
                "encode session is not configured".into(),
            ));
        }
        if let Some(cause) = self.failed
            && cause != REORDERED_UNLOCK_FAILURE
        {
            return Err(Self::failed_error(cause));
        }
        if self.draining {
            return Ok(());
        }
        self.encoder.drain()?;
        self.draining = true;
        self.release_retained(now);
        Ok(())
    }

    fn failed_error(cause: &str) -> MediaError {
        MediaError::Corrupt(format!(
            "encode session failed ({cause}); flush or configure to restart"
        ))
    }

    /// Queues the locks of every retained buffer, oldest first.
    fn release_retained(&mut self, now: Instant) {
        while let Some(held) = self.retained.pop_front() {
            self.queue_lock(held, now);
        }
    }

    /// Queues, oldest first, the retained buffers the encoder has output: those covered by the
    /// last `Queued` submit and, with lookahead, followed by enough later submits for the
    /// encoder to have finished them.
    fn release_ready(&mut self, now: Instant) {
        while let Some(&front) = self.retained.front() {
            if front.seq > self.output_through || self.submitted - front.seq < self.lock_gate {
                break;
            }
            self.retained.pop_front();
            self.queue_lock(front, now);
        }
    }

    /// Queues `held`'s lock behind the pending ones. One clock per frame, chosen by the submit's
    /// IDR prediction; [`on_lock_done`](Self::on_lock_done) feeds the clock of the picture type
    /// the encoder reports.
    fn queue_lock(&mut self, held: Retained, now: Instant) {
        let (due_at, finished_at) = if held.idr {
            self.idr_clock.submitted_after(now, self.device_free)
        } else {
            self.p_clock.submitted_after(now, self.device_free)
        };
        self.device_free = Some(finished_at);
        self.buffer_states[held.buffer_index] = BufferState::Queued;
        self.pending_locks.push_back(PendingLock {
            tag: held.tag,
            pts: held.pts,
            buffer_index: held.buffer_index,
            idr: held.idr,
            finished_at,
            due_at,
        });
    }

    /// Re-anchors the predicted lock deadline for pending submission `tag` directly from `now`
    /// once its input has been consumed by the device, re-chaining later pending locks if needed
    /// to preserve FIFO order.
    ///
    /// Idempotent for repeated calls with the same `(tag, now)`. Returns `true` if `tag` was
    /// still pending and updated.
    pub fn mark_input_consumed(&mut self, tag: u64, now: Instant) -> bool {
        let Some(idx) = self.pending_locks.iter().position(|item| item.tag == tag) else {
            return false;
        };
        let is_idr = self.pending_locks[idx].idr;
        let (due_at, finished_at) = if is_idr {
            self.idr_clock.deadline_from(now)
        } else {
            self.p_clock.deadline_from(now)
        };
        self.pending_locks[idx].finished_at = finished_at;
        self.pending_locks[idx].due_at = due_at;

        let mut prev_finished = finished_at;
        let mut prev_due = due_at;
        for i in (idx + 1)..self.pending_locks.len() {
            let entry = &mut self.pending_locks[i];
            let clock = if entry.idr {
                &self.idr_clock
            } else {
                &self.p_clock
            };
            let (rechained_due, rechained_finished) = clock.deadline_from(prev_finished);
            if rechained_finished > entry.finished_at {
                entry.finished_at = rechained_finished;
                entry.due_at = rechained_due;
            }
            if entry.due_at < prev_due {
                entry.due_at = prev_due;
            }
            prev_finished = entry.finished_at;
            prev_due = entry.due_at;
        }
        self.device_free = self.pending_locks.back().map(|tail| tail.finished_at);
        true
    }

    /// Queues a failed lock for an explicit retry through [`pump_locks`](Self::pump_locks).
    ///
    /// Returns false when the index has no retryable failure or the retry was already queued.
    /// A successful [`flush`](Self::flush) discards frames awaiting retry.
    pub fn retry_lock(&mut self, buffer_index: usize) -> bool {
        let Some(state) = self.buffer_states.get_mut(buffer_index) else {
            return false;
        };
        let BufferState::Retry(lock) = *state else {
            return false;
        };
        *state = BufferState::Queued;
        self.pending_locks.push_front(lock);
        true
    }

    /// Dispatches the head pending bitstream lock to `runner` if it is due at `now` and `runner`
    /// accepts it.
    ///
    /// Returns `true` if a lock request was accepted by `runner`.
    pub fn pump_locks<R, F>(&mut self, now: Instant, runner: &R, on_done: F) -> bool
    where
        R: BitstreamLockRunner + ?Sized,
        F: FnOnce(LockOutcome) + Send + 'static,
    {
        let Some(&head) = self.pending_locks.front() else {
            return false;
        };
        if self
            .reordered_lock
            .is_some_and(|index| index != head.buffer_index)
            || now < head.due_at
            || !runner.is_idle()
        {
            return false;
        }
        let head = self
            .pending_locks
            .pop_front()
            .expect("front pending lock was just checked");
        let receipt = Arc::new(AtomicU8::new(LOCK_PENDING));
        let delivery = LockDelivery(Arc::clone(&receipt));
        let req = LockRequest {
            tag: head.tag,
            pts: head.pts,
            buffer_index: head.buffer_index,
            idr: head.idr,
            due_at: head.due_at,
            locker: self.encoder.locker(),
            buf_pool: Arc::clone(&self.buf_pool),
            on_done: Box::new(move |outcome| delivery.deliver(on_done, outcome)),
        };
        match runner.try_submit(req) {
            Ok(()) => {
                if self.reorders {
                    self.reordered_lock = Some(head.buffer_index);
                }
                self.buffer_states[head.buffer_index] = BufferState::Dispatched {
                    epoch: self.epoch,
                    lock: head,
                    receipt,
                };
                true
            }
            Err(_refused) => {
                self.pending_locks.push_front(head);
                false
            }
        }
    }

    /// Settles a dispatched lock and returns its outcome. A successful lock releases the
    /// buffer and updates the appropriate completion clock. A retryable failure keeps the
    /// frame reserved until a retry succeeds or the encoder is flushed.
    /// A permanently unavailable index stays excluded through flush.
    ///
    /// When the encoder reorders, successful output is matched to its submitter by PTS.
    /// An ordinary failed completion or an unknown PTS requires a flush before submitting
    /// again. A retryable reordered frame blocks later locks until its retry completes.
    ///
    /// Duplicate, out-of-range, or mismatched outcomes are ignored without corrupting the free
    /// buffer list or completion clocks.
    pub fn on_lock_done(&mut self, mut outcome: LockOutcome) -> LockOutcome {
        let Some(state) = self.buffer_states.get_mut(outcome.buffer_index) else {
            return outcome;
        };
        let BufferState::Dispatched { epoch, lock, .. } = *state else {
            return outcome;
        };
        if lock.tag != outcome.tag || (outcome.result.is_err() && lock.pts != outcome.pts) {
            return outcome;
        }
        let disposition = outcome.result.as_ref().err().map(|error| {
            self.encoder
                .locker()
                .failed_lock_disposition(outcome.buffer_index, error)
        });
        if disposition == Some(FailedLockDisposition::Unavailable) {
            *state = BufferState::Unavailable;
            self.surviving_buffers -= 1;
            self.unavailable_error = outcome.result.as_ref().err().cloned();
            if epoch == self.epoch && self.reorders {
                self.reordered_lock = None;
                self.failed.get_or_insert(REORDERED_UNLOCK_FAILURE);
            }
            return outcome;
        }
        if epoch != self.epoch {
            *state = BufferState::Free;
            let _ = self.free_buffers.offer(outcome.buffer_index);
            return outcome;
        }
        if disposition == Some(FailedLockDisposition::Retry) {
            *state = BufferState::Retry(lock);
            return outcome;
        }
        if self.reordered_lock == Some(outcome.buffer_index) {
            self.reordered_lock = None;
        }
        if self.reorders {
            // A reordering encoder's lock identity cannot be trusted after a failure: keep the
            // buffer out of the pool, leave the in-flight table alone and refuse later submits.
            let frame = match &outcome.result {
                Ok(_) => self
                    .in_flight
                    .iter()
                    .position(|&(pts, _)| pts == outcome.pts),
                Err(_) => None,
            };
            let Some(at) = frame else {
                if outcome.result.is_ok() {
                    outcome.result = Err(MediaError::Corrupt(format!(
                        "encoder returned pts {} that is not in flight",
                        outcome.pts.0
                    )));
                }
                *state = BufferState::Retained;
                self.failed = Some("a frame was lost or misidentified");
                return outcome;
            };
            let (pts, frame_tag) = self.in_flight.swap_remove(at);
            outcome.tag = frame_tag;
            self.encoder.frame_locked(pts);
        }
        *state = BufferState::Free;
        let _ = self.free_buffers.offer(outcome.buffer_index);
        if outcome.result.is_ok() {
            if outcome.idr {
                self.idr_clock.observed(outcome.lock_wait);
            } else {
                self.p_clock.observed(outcome.lock_wait);
            }
        }
        outcome
    }

    /// Dynamically updates encoder rate control.
    pub fn reconfigure_bitrate(&mut self, rate_control: RateControl) -> Result<(), MediaError> {
        rate_control.validate()?;
        self.encoder.reconfigure_bitrate(rate_control)
    }

    /// Resets the stream: the encoder discards its held frames, the session epoch advances,
    /// queued and retained buffers return to the free pool (their frames are never locked), pending
    /// locks are cleared, and both completion clocks restart. Submission resumes when enough
    /// usable indices survive for the configured output delay.
    ///
    /// Dispatched buffers remain checked out until [`on_lock_done`](Self::on_lock_done) settles
    /// their outcomes. A successful flush discards an abandoned request whose callback was
    /// dropped, while a terminal backend error keeps that index unavailable.
    ///
    /// # Errors
    ///
    /// Returns the encoder's error when it could not confirm the reset. Nothing is changed, since
    /// the encoder may still own held frames and buffers, and every submit is refused with
    /// [`MediaError::Corrupt`] until a later `flush` succeeds or [`configure`](Self::configure)
    /// runs.
    pub fn flush(&mut self) -> Result<(), MediaError> {
        if let Err(err) = self.encoder.flush() {
            // The encoder may still own held frames and buffers: change nothing, refuse submits.
            self.failed = Some("the encoder could not confirm a flush");
            return Err(err);
        }
        self.epoch = self.epoch.wrapping_add(1);
        self.pending_locks.clear();
        self.retained.clear();
        self.in_flight.clear();
        self.device_free = None;
        self.idr_clock.restart();
        self.p_clock.restart();
        self.frames_since_idr = 0;
        self.draining = false;
        self.failed = None;
        self.reordered_lock = None;
        for (index, state) in self.buffer_states.iter_mut().enumerate() {
            let discard = match state {
                BufferState::Dispatched { receipt, .. }
                    if receipt.load(Ordering::Acquire) == LOCK_ABANDONED =>
                {
                    if let Some(error) = self.encoder.locker().unavailable_error(index) {
                        *state = BufferState::Unavailable;
                        self.surviving_buffers -= 1;
                        self.unavailable_error = Some(error);
                        continue;
                    }
                    true
                }
                BufferState::Queued | BufferState::Retained | BufferState::Retry(_) => true,
                _ => false,
            };
            if discard {
                *state = BufferState::Free;
                let _ = self.free_buffers.offer(index);
            }
        }
        Ok(())
    }

    /// Returns the due instant of the next pending bitstream lock, if any.
    #[inline]
    pub fn next_lock_due(&self) -> Option<Instant> {
        self.pending_locks
            .front()
            .filter(|item| {
                self.reordered_lock
                    .is_none_or(|index| index == item.buffer_index)
            })
            .map(|item| item.due_at)
    }

    /// Number of idle, reusable bitstream buffers.
    ///
    /// A terminal failure can leave too few usable buffers for the configured stream delay.
    /// In that case new submissions return the terminal error even if this count is nonzero.
    #[inline]
    pub fn free_buffer_count(&self) -> usize {
        self.free_buffers.size_long() as usize
    }

    /// Number of submitted frames still waiting to be dispatched for bitstream locking.
    #[inline]
    pub fn pending_lock_count(&self) -> usize {
        self.pending_locks.len()
    }

    /// Number of buffers the encoder holds for reordering until a later submit or drain.
    #[inline]
    pub fn retained_buffer_count(&self) -> usize {
        self.retained.len()
    }

    /// Out-of-band codec headers returned by the last [`configure`](Self::configure) call.
    #[inline]
    pub fn headers(&self) -> &[u8] {
        &self.headers
    }

    /// Borrows the IDR [`CompletionClock`].
    #[inline]
    pub fn idr_clock(&self) -> &CompletionClock {
        &self.idr_clock
    }

    /// Borrows the non-IDR (P/B) [`CompletionClock`].
    #[inline]
    pub fn p_clock(&self) -> &CompletionClock {
        &self.p_clock
    }

    /// Borrows the underlying encoder.
    #[inline]
    pub fn encoder(&self) -> &E {
        &self.encoder
    }

    /// Mutably borrows the underlying encoder.
    #[inline]
    pub fn encoder_mut(&mut self) -> &mut E {
        &mut self.encoder
    }
}
