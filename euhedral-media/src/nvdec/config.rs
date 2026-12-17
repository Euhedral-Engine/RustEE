//! Configuration for [`NvdecDecoder`](super::NvdecDecoder).
//!
//! Thread safety: immutable value type (`Send + Sync`).

use crate::completion_clock::{CompletionClock, CompletionClockConfig};
use crate::error::MediaError;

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
    pub parse_slice_bytes: usize,
    /// Maximum hardware decode jobs queued before `feed` refuses with [`MediaError::Busy`].
    pub max_queued_decodes: usize,
    /// Maximum NVDEC output surfaces mapped concurrently for stream copies.
    pub output_surfaces: u32,
    /// Extra decode surfaces allocated above the stream's minimum DPB size (clamped to
    /// [`MAX_DECODE_SURFACES`]).
    pub extra_decode_surfaces: u32,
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
            clock_config: CompletionClockConfig::default(),
        }
    }
}

impl NvdecConfig {
    /// Validates all decoder limits and the embedded [`CompletionClockConfig`].
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `parse_slice_bytes == 0`,
    /// `max_queued_decodes == 0`, `output_surfaces == 0`, or `clock_config` is invalid.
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
        let _ = CompletionClock::new(self.clock_config)?;
        Ok(())
    }
}
