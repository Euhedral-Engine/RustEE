//! NVIDIA hardware video decoding (`libnvcuvid`) and CUDA video surface pooling.
//!
//! Enabled under feature `nvdec`. Reuses `euhedral-memory::cuda` for dynamic library loading,
//! primary CUDA contexts, pitched 2D allocations, exportable VMM blocks, and deferred teardown,
//! and reuses `euhedral-gpu`'s CUDA lanes, lent raw streams, and markers with zero extra OS
//! threads and zero hot-path locks.
//!
//! Thread safety:
//! - [`CudaSurfacePool`] is `Send + Sync`.
//! - [`NvdecDecoder`] is `Send` and driven by one owner at a time via `&mut self`.

pub mod config;
pub mod decoder;
pub(crate) mod ffi;
pub mod surface_pool;

pub use config::{
    DEFAULT_EXTRA_DECODE_SURFACES, DEFAULT_MAX_QUEUED_DECODES, DEFAULT_OUTPUT_SURFACES,
    DEFAULT_PARSE_SLICE_BYTES, MAX_DECODE_SURFACES, NvdecConfig,
};
pub use decoder::{NvdecDecoder, choose_decode_surface_count, resolve_max_coded_size};
pub use ffi::{NVCUVID_LIBRARY, codec_to_cuda, pixel_format_to_cuda};
pub use surface_pool::{
    CudaSurfaceMemoryMode, CudaSurfacePool, CudaSurfacePoolConfig, DEFAULT_PITCHED_ELEMENT_BYTES,
    DEFAULT_VMM_PITCH_ALIGNMENT,
};
