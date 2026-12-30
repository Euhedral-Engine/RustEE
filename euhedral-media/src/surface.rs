//! Backend-neutral video surface descriptors, pool seam, and zero-allocation slot release guards.
//!
//! Thread safety: [`SurfacePool`] is `Send + Sync`. [`VideoSurface`] and [`SurfaceGuard`] are
//! `Send + Sync`; dropping a [`VideoSurface`] releases its pool slot via [`SurfaceGuard`].

use std::any::Any;
use std::fmt;
use std::sync::Arc;

use euhedral_memory::{PitchedLayout, PlaneLayout};

use crate::buf::MediaBuf;
use crate::error::MediaError;
use crate::types::PixelFormat;

/// Fixed specification for allocating a [`SurfacePool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SurfacePoolSpec {
    pub width: u32,
    pub height: u32,
    pub pixel_format: PixelFormat,
    pub slots: u32,
}

impl SurfacePoolSpec {
    /// Validates that dimensions and slot count are non-zero.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `width == 0`, `height == 0`, or `slots == 0`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.width == 0 || self.height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface pool dimensions must be non-zero, got {}x{}",
                self.width, self.height
            )));
        }
        if self.slots == 0 {
            return Err(MediaError::InvalidConfig(
                "surface pool slots must be non-zero, got 0".into(),
            ));
        }
        Ok(())
    }
}

/// Validated byte layout of one uncompressed video surface backed by [`PitchedLayout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurfaceLayout {
    pub width: u32,
    pub height: u32,
    pub pixel_format: PixelFormat,
    pub pitched: PitchedLayout,
}

impl SurfaceLayout {
    /// Constructs a tightly packed [`SurfaceLayout`] (`pitch == row_bytes`) for `width x height`
    /// in `pixel_format`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if dimensions are zero, or [`MediaError::Layout`] on
    /// geometry overflow.
    pub fn tight(width: u32, height: u32, pixel_format: PixelFormat) -> Result<Self, MediaError> {
        Self::build(width, height, pixel_format, None)
    }

    /// Constructs a [`SurfaceLayout`] whose luma/packed plane uses row `pitch` in bytes.
    ///
    /// For [`PixelFormat::Iyuv`], the U and V planes use `pitch / 2`, so `pitch` must be even.
    /// All other formats share `pitch` uniformly across their planes.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if dimensions are zero or if `pixel_format` is
    /// [`PixelFormat::Iyuv`] with an odd `pitch`, or [`MediaError::Layout`] if `pitch` (or
    /// `pitch / 2` for `Iyuv` chroma) is smaller than any plane's active row width or on geometry
    /// overflow.
    pub fn with_pitch(
        width: u32,
        height: u32,
        pixel_format: PixelFormat,
        pitch: u64,
    ) -> Result<Self, MediaError> {
        Self::build(width, height, pixel_format, Some(pitch))
    }

    fn build(
        width: u32,
        height: u32,
        pixel_format: PixelFormat,
        luma_pitch: Option<u64>,
    ) -> Result<Self, MediaError> {
        if width == 0 || height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface dimensions must be non-zero, got {}x{}",
                width, height
            )));
        }
        let w = u64::from(width);
        let h = u64::from(height);
        let plane_pitch = |row_bytes: u64| luma_pitch.unwrap_or(row_bytes);
        let pitched = match pixel_format {
            PixelFormat::Nv12 => {
                let y = PlaneLayout::new(0, plane_pitch(w), w, h)?;
                let uv_row = w.div_ceil(2) * 2;
                let uv_rows = h.div_ceil(2);
                let uv = PlaneLayout::new(y.end_offset(), plane_pitch(uv_row), uv_row, uv_rows)?;
                PitchedLayout::from_planes(&[y, uv])?
            }
            PixelFormat::Nv16 => {
                let y = PlaneLayout::new(0, plane_pitch(w), w, h)?;
                let uv_row = w.div_ceil(2) * 2;
                let uv = PlaneLayout::new(y.end_offset(), plane_pitch(uv_row), uv_row, h)?;
                PitchedLayout::from_planes(&[y, uv])?
            }
            PixelFormat::P010 | PixelFormat::P012 | PixelFormat::P210 => {
                let y_row = w * 2;
                let y = PlaneLayout::new(0, plane_pitch(y_row), y_row, h)?;
                let uv_row = w.div_ceil(2) * 4;
                let uv_rows = if pixel_format == PixelFormat::P210 {
                    h
                } else {
                    h.div_ceil(2)
                };
                let uv = PlaneLayout::new(y.end_offset(), plane_pitch(uv_row), uv_row, uv_rows)?;
                PitchedLayout::from_planes(&[y, uv])?
            }
            PixelFormat::Rgba8 | PixelFormat::Bgra8 | PixelFormat::Rgba10 | PixelFormat::Bgra10 => {
                let row = w * 4;
                let plane = PlaneLayout::new(0, plane_pitch(row), row, h)?;
                PitchedLayout::single(plane)
            }
            PixelFormat::Yuv444P8 => {
                let p = plane_pitch(w);
                let y = PlaneLayout::new(0, p, w, h)?;
                let u = PlaneLayout::new(y.end_offset(), p, w, h)?;
                let v = PlaneLayout::new(u.end_offset(), p, w, h)?;
                PitchedLayout::from_planes(&[y, u, v])?
            }
            PixelFormat::Yuv444P10 | PixelFormat::Yuv444P12 => {
                let row = w * 2;
                let p = plane_pitch(row);
                let y = PlaneLayout::new(0, p, row, h)?;
                let u = PlaneLayout::new(y.end_offset(), p, row, h)?;
                let v = PlaneLayout::new(u.end_offset(), p, row, h)?;
                PitchedLayout::from_planes(&[y, u, v])?
            }
            PixelFormat::Iyuv => {
                let uv_row = w.div_ceil(2);
                let uv_rows = h.div_ceil(2);
                let (y_pitch, uv_pitch) = match luma_pitch {
                    Some(p) => {
                        if !p.is_multiple_of(2) {
                            return Err(MediaError::InvalidConfig(format!(
                                "Iyuv luma pitch must be even so chroma pitch is half luma pitch, got {p}"
                            )));
                        }
                        (p, p / 2)
                    }
                    None => (w, uv_row),
                };
                let y = PlaneLayout::new(0, y_pitch, w, h)?;
                let u = PlaneLayout::new(y.end_offset(), uv_pitch, uv_row, uv_rows)?;
                let v = PlaneLayout::new(u.end_offset(), uv_pitch, uv_row, uv_rows)?;
                PitchedLayout::from_planes(&[y, u, v])?
            }
        };
        Ok(Self {
            width,
            height,
            pixel_format,
            pitched,
        })
    }
}

/// Backing storage handle for a [`VideoSurface`].
#[non_exhaustive]
#[derive(Debug)]
pub enum SurfaceMemory {
    /// Opaque device address (e.g. a CUDA device pointer) described by `SurfaceLayout::pitched`.
    DevicePtr(u64),
    /// Host byte buffer holding the packed or pitched planes.
    Host(MediaBuf),
    /// A decoded buffer held by a presentation target.
    Presentation(PresentationBuffer),
}

/// How an output buffer is returned to its presentation target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PresentationRelease {
    /// Requests rendering at a CLOCK_MONOTONIC timestamp in nanoseconds.
    PresentAt(i64),
    /// Returns the buffer without rendering.
    Discard,
}

/// Releases buffers belonging to one presentation epoch.
///
/// Implementations must return promptly without blocking and may enqueue the release for later
/// execution. After invalidation, a release must never act on a buffer from another epoch.
pub trait PresentationReleaseSink: Send + Sync {
    fn release(&self, index: u32, action: PresentationRelease);
}

/// Single-use ownership of a decoded output buffer. Dropping it requests discard.
///
/// Thread safety: the token may be transferred between threads or borrowed concurrently.
pub struct PresentationBuffer {
    release: Option<Arc<dyn PresentationReleaseSink>>,
    index: u32,
    tag: Option<u64>,
}

impl PresentationBuffer {
    /// Takes ownership of one live output buffer in the sink's epoch.
    pub fn new(release: Arc<dyn PresentationReleaseSink>, index: u32, tag: Option<u64>) -> Self {
        Self {
            release: Some(release),
            index,
            tag,
        }
    }

    /// Returns the caller's identity for the packet producing this output.
    pub fn tag(&self) -> Option<u64> {
        self.tag
    }

    /// Consumes the buffer and requests presentation at the supplied monotonic timestamp.
    pub fn present_at(mut self, display_ns: i64) {
        self.finish(PresentationRelease::PresentAt(display_ns));
    }

    /// Consumes the buffer and requests release without rendering.
    pub fn discard(mut self) {
        self.finish(PresentationRelease::Discard);
    }

    fn finish(&mut self, action: PresentationRelease) {
        if let Some(release) = self.release.take() {
            release.release(self.index, action);
        }
    }
}

impl fmt::Debug for PresentationBuffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PresentationBuffer")
            .field("index", &self.index)
            .field("tag", &self.tag)
            .finish_non_exhaustive()
    }
}

impl Drop for PresentationBuffer {
    fn drop(&mut self) {
        self.finish(PresentationRelease::Discard);
    }
}

/// Lifetime guard that returns a [`VideoSurface`]'s slot to its owning pool on drop without
/// allocating on the common slot-release path.
pub enum SurfaceGuard {
    /// Surface is not owned by a pool.
    None,
    /// Releases `slot` back to `pool` when dropped.
    Slot {
        pool: Arc<dyn SurfacePool>,
        slot: u32,
    },
    /// Arbitrary backend-owned lifetime token dropped with the surface.
    Boxed(Box<dyn Any + Send + Sync>),
}

impl fmt::Debug for SurfaceGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::None => f.write_str("SurfaceGuard::None"),
            Self::Slot { slot, .. } => f
                .debug_struct("SurfaceGuard::Slot")
                .field("slot", slot)
                .finish(),
            Self::Boxed(_) => f.write_str("SurfaceGuard::Boxed(..)"),
        }
    }
}

impl Drop for SurfaceGuard {
    fn drop(&mut self) {
        if let Self::Slot { pool, slot } = self {
            pool.release(*slot);
        }
    }
}

/// One acquired video surface slot, its validated layout, backing memory, and release guard.
#[derive(Debug)]
pub struct VideoSurface {
    pub slot: u32,
    pub layout: SurfaceLayout,
    pub memory: SurfaceMemory,
    pub guard: SurfaceGuard,
}

/// Reusable wake callback installed once on a [`SurfacePool`] for external-wake notifications.
pub type WakeDoorbell = Arc<dyn Fn() + Send + Sync>;

/// Thread-safe fixed-capacity pool of reusable [`VideoSurface`] slots.
///
/// Implementations must be non-blocking: [`try_acquire`](Self::try_acquire) returns `None` at once
/// when exhausted, and [`available`](Self::available) / [`has_free_slot`](Self::has_free_slot)
/// inspect free-slot availability without allocating or locking.
///
/// For external-wake or full-park integrations, callers may install a reusable doorbell callback
/// once via [`set_wake_doorbell`](Self::set_wake_doorbell) and arm one-shot notifications with
/// [`arm_wake`](Self::arm_wake), which returns `true` if armed while exhausted or `false` if a
/// slot is already available.
pub trait SurfacePool: Send + Sync {
    fn spec(&self) -> SurfacePoolSpec;

    fn capacity(&self) -> usize;

    fn available(&self) -> usize;

    #[inline]
    fn has_free_slot(&self) -> bool {
        self.available() > 0
    }

    fn try_acquire(&self) -> Option<VideoSurface>;

    fn release(&self, slot: u32);

    /// Installs or clears the optional wake doorbell invoked when an armed pool frees a slot.
    ///
    /// Refusal contract: returns `Err(doorbell)` untouched if unsupported or contended.
    fn set_wake_doorbell(
        &self,
        doorbell: Option<WakeDoorbell>,
    ) -> Result<(), Option<WakeDoorbell>> {
        Err(doorbell)
    }

    /// Arms a one-shot wake notification for the next freed slot.
    ///
    /// Returns `true` if armed while exhausted, or `false` if a slot is already available or wake
    /// notifications are unsupported.
    #[inline]
    fn arm_wake(&self) -> bool {
        false
    }
}
