//! Configuration for [`NvdecDecoder`](super::NvdecDecoder).
//!
//! Thread safety: immutable value type (`Send + Sync`).

use crate::completion_clock::{CompletionClock, CompletionClockConfig};
use crate::error::MediaError;
use crate::stats::DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS;

/// Default maximum compressed bytes fed to `cuvidParseVideoData` in one visit (`512 KiB`).
pub const DEFAULT_PARSE_SLICE_BYTES: usize = 512 * 1024;
/// Default maximum hardware decode jobs queued simultaneously (`1`).
pub const DEFAULT_MAX_QUEUED_DECODES: usize = 1;
/// Default maximum post-processed output surfaces mapped simultaneously (`4`).
pub const DEFAULT_OUTPUT_SURFACES: u32 = 4;
/// Default extra decode surfaces requested above the parser's minimum reference count (`4`).
pub const DEFAULT_EXTRA_DECODE_SURFACES: u32 = 4;
/// Upper bound on internal decode surfaces permitted by the NVIDIA Video Codec SDK (`32`).
pub const MAX_DECODE_SURFACES: u32 = 32;

/// Caller-configurable knobs for [`NvdecDecoder`](super::NvdecDecoder).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct NvdecConfig {
    /// Maximum bytes passed to one `cuvidParseVideoData` call so large packets split across visits.
    /// AV1 and VP9 packets are always parsed whole.
    pub parse_slice_bytes: usize,
    /// Maximum hardware decode jobs queued before `feed` refuses with [`MediaError::Busy`].
    pub max_queued_decodes: usize,
    /// Maximum NVDEC output surfaces mapped concurrently for stream copies.
    pub output_surfaces: u32,
    /// Extra decode surfaces allocated above the stream's minimum DPB size (clamped to
    /// [`MAX_DECODE_SURFACES`]).
    pub extra_decode_surfaces: u32,
    /// Optional maximum coded width pre-allocated on `cuvidCreateDecoder` so larger streams up to
    /// this width reconfigure in place via `cuvidReconfigureDecoder` (clamped by GPU caps).
    pub max_coded_width: Option<u32>,
    /// Optional maximum coded height pre-allocated on `cuvidCreateDecoder` so larger streams up to
    /// this height reconfigure in place via `cuvidReconfigureDecoder` (clamped by GPU caps).
    pub max_coded_height: Option<u32>,
    /// Optional pixel rounding granularity applied to initial coded dimensions when computing
    /// `ulMaxWidth` / `ulMaxHeight` (`0` disables rounding).
    pub coded_size_round_up: u32,
    /// Optional device-memory budget in bytes used to bound NVDEC internal decode surfaces down
    /// toward the stream's `min_surfaces`.
    pub surface_memory_budget_bytes: Option<u64>,
    /// Threshold in nanoseconds at or above which an NVDEC driver call is counted as slow
    /// (`0` disables slow-call counting).
    pub slow_driver_call_threshold_ns: u64,
    /// Completion clock configuration used when `cuvidGetDecodeStatus` returns
    /// `CUDA_ERROR_NOT_SUPPORTED`.
    pub clock_config: CompletionClockConfig,
}

impl Default for NvdecConfig {
    fn default() -> Self {
        Self {
            parse_slice_bytes: DEFAULT_PARSE_SLICE_BYTES,
            max_queued_decodes: DEFAULT_MAX_QUEUED_DECODES,
            output_surfaces: DEFAULT_OUTPUT_SURFACES,
            extra_decode_surfaces: DEFAULT_EXTRA_DECODE_SURFACES,
            max_coded_width: None,
            max_coded_height: None,
            coded_size_round_up: 0,
            surface_memory_budget_bytes: None,
            slow_driver_call_threshold_ns: DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS,
            clock_config: CompletionClockConfig::default(),
        }
    }
}

impl NvdecConfig {
    /// Sets the pre-allocated maximum coded dimensions for in-place decoder reconfiguration.
    #[inline]
    pub const fn with_max_coded_size(mut self, width: u32, height: u32) -> Self {
        self.max_coded_width = Some(width);
        self.max_coded_height = Some(height);
        self
    }

    /// Sets the pixel rounding granularity for computing `ulMaxWidth` and `ulMaxHeight`
    /// (`0` disables rounding).
    #[inline]
    pub const fn with_coded_size_round_up(mut self, granularity: u32) -> Self {
        self.coded_size_round_up = granularity;
        self
    }

    /// Sets the device-memory budget in bytes used to bound NVDEC internal decode surfaces.
    #[inline]
    pub const fn with_surface_memory_budget_bytes(mut self, bytes: u64) -> Self {
        self.surface_memory_budget_bytes = Some(bytes);
        self
    }

    /// Sets the slow-call threshold in nanoseconds for NVDEC driver call timing statistics.
    #[inline]
    pub const fn with_slow_driver_call_threshold_ns(mut self, ns: u64) -> Self {
        self.slow_driver_call_threshold_ns = ns;
        self
    }

    /// Validates all decoder limits and the embedded [`CompletionClockConfig`].
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `parse_slice_bytes == 0`,
    /// `max_queued_decodes == 0`, `output_surfaces == 0`, any set `max_coded_width`,
    /// `max_coded_height`, or `surface_memory_budget_bytes` is `0`, or `clock_config` is invalid.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.parse_slice_bytes == 0 {
            return Err(MediaError::InvalidConfig(
                "nvdec parse_slice_bytes must be non-zero, got 0".into(),
            ));
        }
        if self.max_queued_decodes == 0 {
            return Err(MediaError::InvalidConfig(
                "nvdec max_queued_decodes must be non-zero, got 0".into(),
            ));
        }
        if self.output_surfaces == 0 {
            return Err(MediaError::InvalidConfig(
                "nvdec output_surfaces must be non-zero, got 0".into(),
            ));
        }
        if self.max_coded_width == Some(0) {
            return Err(MediaError::InvalidConfig(
                "nvdec max_coded_width must be non-zero when set, got 0".into(),
            ));
        }
        if self.max_coded_height == Some(0) {
            return Err(MediaError::InvalidConfig(
                "nvdec max_coded_height must be non-zero when set, got 0".into(),
            ));
        }
        if self.surface_memory_budget_bytes == Some(0) {
            return Err(MediaError::InvalidConfig(
                "nvdec surface_memory_budget_bytes must be non-zero when set, got 0".into(),
            ));
        }
        let _ = CompletionClock::new(self.clock_config)?;
        Ok(())
    }
}
