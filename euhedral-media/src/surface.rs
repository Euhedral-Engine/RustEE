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
        if width == 0 || height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "surface dimensions must be non-zero, got {}x{}",
                width, height
            )));
        }
        let w = u64::from(width);
        let h = u64::from(height);
        let pitched = match pixel_format {
            PixelFormat::Nv12 => {
                let y = PlaneLayout::new(0, w, w, h)?;
                let uv_row = w.div_ceil(2) * 2;
                let uv_rows = h.div_ceil(2);
                let uv = PlaneLayout::new(y.end_offset(), uv_row, uv_row, uv_rows)?;
                PitchedLayout::from_planes(&[y, uv])?
            }
            PixelFormat::P010 => {
                let y_row = w * 2;
                let y = PlaneLayout::new(0, y_row, y_row, h)?;
                let uv_row = w.div_ceil(2) * 4;
                let uv_rows = h.div_ceil(2);
                let uv = PlaneLayout::new(y.end_offset(), uv_row, uv_row, uv_rows)?;
                PitchedLayout::from_planes(&[y, uv])?
            }
            PixelFormat::Rgba8 | PixelFormat::Bgra8 => {
                let row = w * 4;
                let plane = PlaneLayout::new(0, row, row, h)?;
                PitchedLayout::single(plane)
            }
            PixelFormat::Yuv444P8 => {
                let y = PlaneLayout::new(0, w, w, h)?;
                let u = PlaneLayout::new(y.end_offset(), w, w, h)?;
                let v = PlaneLayout::new(u.end_offset(), w, w, h)?;
                PitchedLayout::from_planes(&[y, u, v])?
            }
            PixelFormat::Yuv444P10 => {
                let row = w * 2;
                let y = PlaneLayout::new(0, row, row, h)?;
                let u = PlaneLayout::new(y.end_offset(), row, row, h)?;
                let v = PlaneLayout::new(u.end_offset(), row, row, h)?;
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

/// Thread-safe fixed-capacity pool of reusable [`VideoSurface`] slots.
///
/// Implementations must be non-blocking: [`try_acquire`](Self::try_acquire) returns `None` at once
/// when exhausted. [`register_waker`](Self::register_waker) installs a one-shot callback invoked
/// when a slot next becomes free, returning `true` if parked or `false` if a slot is already
/// available and the caller should retry `try_acquire` immediately.
pub trait SurfacePool: Send + Sync {
    fn spec(&self) -> SurfacePoolSpec;

    fn capacity(&self) -> usize;

    fn try_acquire(&self) -> Option<VideoSurface>;

    fn release(&self, slot: u32);

    fn register_waker(&self, waker: Arc<dyn Fn() + Send + Sync>) -> bool;
}
