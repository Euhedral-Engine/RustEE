//! Runtime-loaded module and kernel traits.

#[cfg(any(feature = "fake", feature = "cuda"))]
use std::ffi::c_int;
use std::fmt;
use std::sync::Arc;

use crate::{CompileOptions, Gpu, GpuError, KernelOptions};

/// A kernel entry point from a loaded [`Module`].
///
/// Thread safe (`Send + Sync + Clone`).
pub trait Kernel: Clone + Send + Sync + fmt::Debug {
    fn name(&self) -> &str;

    /// Stable kernel identifier included in shape fingerprints.
    fn id(&self) -> u64;

    /// Static per-thread local memory in bytes (`CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES`). Makes no
    /// driver call.
    fn local_bytes_per_thread(&self) -> u64 {
        0
    }

    /// Maximum active blocks of `block_threads` threads and `dynamic_shared_bytes` bytes of
    /// dynamic shared memory resident concurrently on one multiprocessor.
    ///
    /// Returns `Ok(0)` when the configuration cannot reside on a multiprocessor. Refuses
    /// `block_threads == 0` or `block_threads > i32::MAX as u32` with `Err(GpuError::Invalid)`.
    /// Query during setup or planning rather than on hot submission paths.
    fn occupancy(&self, block_threads: u32, dynamic_shared_bytes: usize) -> Result<u32, GpuError> {
        let _ = (block_threads, dynamic_shared_bytes);
        Err(GpuError::Invalid(format!(
            "{}: occupancy query is not supported by this backend",
            self.name()
        )))
    }
}

/// Runtime-loaded GPU code module (`Send + Sync`).
///
/// Loading blocks (compilation, file I/O, driver load); run it off hot per-item paths.
pub trait Module: Send + Sync + fmt::Debug + Sized {
    type Gpu: Gpu<Module = Self>;

    /// Compiles `source` for the device (using `options.cache_dir` when set) and loads it.
    fn from_source(
        gpu: &Arc<Self::Gpu>,
        source: &str,
        options: &CompileOptions,
    ) -> Result<Self, GpuError>;

    /// Loads a prebuilt image (PTX, cubin, or fatbin on CUDA).
    fn from_image(gpu: &Arc<Self::Gpu>, image: &[u8]) -> Result<Self, GpuError>;

    /// Byte length of the loaded image.
    fn image_bytes(&self) -> u64 {
        0
    }

    /// Looks up the unmangled kernel symbol `name` with default [`KernelOptions`].
    fn kernel(&self, name: &str) -> Result<<Self::Gpu as Gpu>::Kernel, GpuError>;

    /// Looks up `name` and applies `options` once at lookup time.
    fn kernel_with(
        &self,
        name: &str,
        options: KernelOptions,
    ) -> Result<<Self::Gpu as Gpu>::Kernel, GpuError> {
        if options == KernelOptions::default() {
            self.kernel(name)
        } else {
            Err(GpuError::Invalid(format!(
                "{name}: kernel options are not supported by this backend"
            )))
        }
    }
}

/// Formats the error for a launch exceeding a kernel's dynamic shared memory opt-in limit.
#[cfg(any(feature = "fake", feature = "cuda"))]
pub(crate) fn over_shared_limit(kernel: &str, asked: u32, limit: u32) -> GpuError {
    GpuError::Invalid(format!(
        "{kernel}: a launch asks for {asked} bytes of dynamic shared memory, the kernel allows {limit} \
         (look it up with `Module::kernel_with` to raise the limit)"
    ))
}

/// Validates `block_threads` at entry to [`Kernel::occupancy`], refusing `0` and values above
/// `i32::MAX`.
#[cfg(any(feature = "fake", feature = "cuda"))]
pub(crate) fn validate_occupancy_block_threads(
    kernel: &str,
    block_threads: u32,
) -> Result<c_int, GpuError> {
    if block_threads == 0 {
        return Err(GpuError::Invalid(format!(
            "{kernel}: block_threads must be positive, got {block_threads}"
        )));
    }
    c_int::try_from(block_threads).map_err(|_| {
        GpuError::Invalid(format!(
            "{kernel}: block_threads {block_threads} exceeds maximum {}",
            c_int::MAX
        ))
    })
}
