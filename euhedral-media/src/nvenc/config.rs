//! Configuration and external CUDA surface registration descriptors for [`NvencEncoder`](super::NvencEncoder).
//!
//! Thread safety: all value types in this module are `Send + Sync`.

use crate::error::MediaError;
use crate::stats::DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS;
use crate::surface::SurfaceLayout;

use super::ffi::pixel_format_to_nvenc;

/// Default number of reusable host-to-device staging slots allocated for `EncodeInput::Host`.
pub const DEFAULT_HOST_STAGING_SLOTS: usize = 2;

/// Default element width in bytes passed to `cuMemAllocPitch_v2` for host staging GPU surfaces.
pub const DEFAULT_PITCHED_ELEMENT_BYTES: u32 = 16;

/// Backend-specific configuration for [`NvencEncoder`](super::NvencEncoder).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NvencConfig {
    /// Number of reusable pinned-host + pitched-GPU staging slots allocated at `configure()` for
    /// `EncodeInput::Host` submissions. Set to `0` to disable host staging allocations when using
    /// registered GPU surfaces exclusively.
    pub host_staging_slots: usize,
    /// Element size in bytes (`4`, `8`, or `16`) passed to `cuMemAllocPitch_v2` when allocating
    /// host staging GPU surfaces.
    pub pitched_element_bytes: u32,
    /// Threshold in nanoseconds at or above which an NVENC driver call is counted as slow
    /// (`0` disables slow-call counting).
    pub slow_driver_call_threshold_ns: u64,
}

impl Default for NvencConfig {
    fn default() -> Self {
        Self {
            host_staging_slots: DEFAULT_HOST_STAGING_SLOTS,
            pitched_element_bytes: DEFAULT_PITCHED_ELEMENT_BYTES,
            slow_driver_call_threshold_ns: DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS,
        }
    }
}

impl NvencConfig {
    /// Sets the slow-call threshold in nanoseconds for NVENC driver call timing statistics.
    #[inline]
    pub const fn with_slow_driver_call_threshold_ns(mut self, ns: u64) -> Self {
        self.slow_driver_call_threshold_ns = ns;
        self
    }

    /// Validates NVENC backend configuration parameters.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `pitched_element_bytes` is not `4`, `8`, or `16`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if !matches!(self.pitched_element_bytes, 4 | 8 | 16) {
            return Err(MediaError::InvalidConfig(format!(
                "nvenc pitched_element_bytes must be 4, 8, or 16, got {}",
                self.pitched_element_bytes
            )));
        }
        Ok(())
    }
}

/// Backend-neutral descriptor of one external CUDA pitched surface registered with
/// [`NvencEncoder::register_surfaces`](super::NvencEncoder::register_surfaces).
///
/// The caller retains ownership of the underlying CUDA device memory and must keep it alive while
/// registered with the encoder (and while any in-flight encode reads it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NvencSurfaceRegistration {
    /// Logical surface slot index referenced by `EncodeInput::RegisteredSurface::slot`.
    pub slot: u32,
    /// Non-zero CUDA device pointer (`CUdeviceptr`) to the start of plane 0.
    pub device_ptr: u64,
    /// Validated multi-plane surface layout whose luma/packed pitch is a multiple of 4 (`Iyuv`
    /// uses half the luma pitch for U and V planes).
    pub layout: SurfaceLayout,
}

impl NvencSurfaceRegistration {
    /// Validates that this surface descriptor satisfies NVENC `CUdeviceptr` registration invariants.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `device_ptr == 0`, dimensions are zero, plane
    /// pitches or offsets do not match [`SurfaceLayout::with_pitch`], pitch is not a multiple of
    /// 4, or pitch overflows `u32`; returns [`MediaError::Unsupported`] if the pixel format has
    /// no NVENC mapping.
    pub fn validate(&self) -> Result<u32, MediaError> {
        if self.device_ptr == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} has null device_ptr 0",
                self.slot
            )));
        }
        if self.layout.width == 0 || self.layout.height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} dimensions must be non-zero, got {}x{}",
                self.slot, self.layout.width, self.layout.height
            )));
        }
        let _ = pixel_format_to_nvenc(self.layout.pixel_format)?;
        let planes = self.layout.pitched.planes();
        let Some(first) = planes.first() else {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} has no planes",
                self.slot
            )));
        };
        if first.offset() != 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} plane 0 must start at offset 0, got {}",
                self.slot,
                first.offset()
            )));
        }
        let pitch_u64 = first.pitch();
        if pitch_u64 == 0 || !pitch_u64.is_multiple_of(4) {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} pitch must be a non-zero multiple of 4, got {pitch_u64}",
                self.slot
            )));
        }
        let pitch = u32::try_from(pitch_u64).map_err(|_| {
            MediaError::InvalidConfig(format!(
                "surface registration slot {} pitch {pitch_u64} overflows u32",
                self.slot
            ))
        })?;
        let expected = SurfaceLayout::with_pitch(
            self.layout.width,
            self.layout.height,
            self.layout.pixel_format,
            pitch_u64,
        )?;
        if self.layout.pitched != expected.pitched {
            return Err(MediaError::InvalidConfig(format!(
                "surface registration slot {} pitched layout does not match {}x{} {:?} with pitch {pitch_u64}",
                self.slot, self.layout.width, self.layout.height, self.layout.pixel_format
            )));
        }
        Ok(pitch)
    }
}
