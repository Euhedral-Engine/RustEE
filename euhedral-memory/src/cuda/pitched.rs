//! 2D pitched device allocation (`cuMemAllocPitch_v2`) with deferred free and OOM reclaim retry.

use std::sync::Arc;

use super::{CUDA_ERROR_INVALID_VALUE, CUDA_ERROR_OUT_OF_MEMORY, CuDevicePtr, CudaError, Device};
use crate::Place;
use crate::layout::PlaneLayout;

/// An owned 2D pitched CUDA device allocation created with `cuMemAllocPitch_v2`.
///
/// The driver chooses a row pitch `>= width_bytes` suitable for hardware alignment and 2D copies.
/// Dropping frees the device allocation via [`Device::defer_or_run`], so frees queue when a
/// [`DeferredCalls`](crate::DeferredCalls) deferral is attached to the device.
///
/// Thread safety: `PitchedAllocation` is `Send + Sync` for reading immutable metadata and device
/// pointers. Callers retire all device work referencing the allocation before dropping it.
#[derive(Debug)]
pub struct PitchedAllocation {
    device: Arc<Device>,
    ptr: CuDevicePtr,
    pitch: usize,
    width_bytes: usize,
    height: usize,
    bytes: usize,
}

impl PitchedAllocation {
    /// Allocates a 2D pitched buffer of `height` rows, each at least `width_bytes` wide, aligned
    /// for element accesses of `element_size_bytes` (`4`, `8`, or `16`).
    ///
    /// Invalid arguments (`width_bytes == 0`, `height == 0`, `element_size_bytes` not in
    /// `{4, 8, 16}`, or overflowing `width_bytes * height`) are refused immediately with
    /// [`CUDA_ERROR_INVALID_VALUE`] without calling the driver. On [`CUDA_ERROR_OUT_OF_MEMORY`],
    /// runs [`Device::reclaim_deferred`] and retries once if any deferred frees were waiting.
    pub fn alloc(
        device: Arc<Device>,
        width_bytes: usize,
        height: usize,
        element_size_bytes: u32,
    ) -> Result<Self, CudaError> {
        if width_bytes == 0 {
            return Err(invalid_value(format!(
                "CUDA_ERROR_INVALID_VALUE: width_bytes must be > 0, got {width_bytes}"
            )));
        }
        if height == 0 {
            return Err(invalid_value(format!(
                "CUDA_ERROR_INVALID_VALUE: height must be > 0, got {height}"
            )));
        }
        if !matches!(element_size_bytes, 4 | 8 | 16) {
            return Err(invalid_value(format!(
                "CUDA_ERROR_INVALID_VALUE: element_size_bytes must be 4, 8, or 16, got {element_size_bytes}"
            )));
        }
        if width_bytes.checked_mul(height).is_none() {
            return Err(invalid_value(format!(
                "CUDA_ERROR_INVALID_VALUE: width_bytes ({width_bytes}) * height ({height}) overflowed usize"
            )));
        }

        let _c = device.enter()?;
        let mut ptr: CuDevicePtr = 0;
        let mut pitch: usize = 0;
        let make = |ptr: &mut CuDevicePtr, pitch: &mut usize| {
            // SAFETY: out pointers, validated dimensions, and the primary context is current.
            device.check("cuMemAllocPitch_v2", unsafe {
                (device.driver.fns.mem_alloc_pitch)(
                    ptr,
                    pitch,
                    width_bytes,
                    height,
                    element_size_bytes,
                )
            })
        };

        let mut made = make(&mut ptr, &mut pitch);
        if made
            .as_ref()
            .is_err_and(|e| e.code == CUDA_ERROR_OUT_OF_MEMORY)
            && device.reclaim_deferred()
        {
            made = make(&mut ptr, &mut pitch);
        }
        made?;

        let Some(bytes) = (pitch >= width_bytes)
            .then(|| pitch.checked_mul(height))
            .flatten()
        else {
            // SAFETY: `ptr` was just returned by `cuMemAllocPitch_v2` and is unused.
            unsafe { (device.driver.fns.mem_free)(ptr) };
            return Err(invalid_value(format!(
                "CUDA_ERROR_INVALID_VALUE: driver returned invalid pitch {pitch} for width_bytes {width_bytes} and height {height}"
            )));
        };

        drop(_c);
        Ok(Self {
            device,
            ptr,
            pitch,
            width_bytes,
            height,
            bytes,
        })
    }

    /// Base device pointer of the allocation.
    pub fn ptr(&self) -> CuDevicePtr {
        self.ptr
    }

    /// Row stride in bytes chosen by the driver (guaranteed `>= width_bytes()`).
    pub fn pitch(&self) -> usize {
        self.pitch
    }

    /// Requested active width of each row in bytes.
    pub fn width_bytes(&self) -> usize {
        self.width_bytes
    }

    /// Number of rows allocated.
    pub fn height(&self) -> usize {
        self.height
    }

    /// Total allocated byte span (`pitch() * height()`).
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Returns the single-plane [`PlaneLayout`] starting at offset 0 for this allocation.
    pub fn plane_layout(&self) -> PlaneLayout {
        PlaneLayout::new(
            0,
            self.pitch as u64,
            self.width_bytes as u64,
            self.height as u64,
        )
        .expect(
            "PitchedAllocation validated pitch, width_bytes, height, and overflow at construction",
        )
    }

    /// Owning CUDA [`Device`].
    pub fn device(&self) -> &Arc<Device> {
        &self.device
    }
}

impl Drop for PitchedAllocation {
    fn drop(&mut self) {
        let ptr = self.ptr;
        self.device
            .defer_or_run(Place::Device, self.bytes as u64, move |d| {
                if let Ok(_c) = d.enter() {
                    // SAFETY: `ptr` was allocated by `cuMemAllocPitch_v2` on `d`, freed once, and unused.
                    unsafe { (d.driver.fns.mem_free)(ptr) };
                }
            });
    }
}

fn invalid_value(name: String) -> CudaError {
    CudaError {
        call: "cuMemAllocPitch_v2",
        code: CUDA_ERROR_INVALID_VALUE,
        name,
    }
}
