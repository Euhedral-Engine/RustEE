//! NVIDIA hardware video encoding (`libnvidia-encode` / `nvEncodeAPI64.dll`).
//!
//! Enabled under feature `nvenc`. Reuses `euhedral-memory::cuda` for dynamic library loading,
//! primary CUDA contexts, pitched 2D staging allocations, pinned host buffers, and external
//! timeline semaphores, and reuses `euhedral-gpu`'s CUDA lanes, lent raw streams, and markers
//! with zero extra OS threads and zero hot-path locks.
//!
//! Thread safety:
//! - [`NvencBitstreamLocker`] is `Send + Sync`.
//! - [`NvencEncoder`] is `Send` and driven by one owner at a time via `&mut self`.

pub mod config;
pub mod encoder;
pub(crate) mod ffi;
pub mod session;

pub use config::{
    DEFAULT_HOST_STAGING_SLOTS, DEFAULT_PITCHED_ELEMENT_BYTES, NvencConfig,
    NvencSurfaceRegistration,
};
pub use encoder::NvencEncoder;
pub use ffi::{
    NVENCODE_LIBRARY, NvencGuid, codec_to_nvenc_guid, pixel_format_to_nvenc,
    validate_codec_pixel_format,
};
pub use session::NvencBitstreamLocker;
