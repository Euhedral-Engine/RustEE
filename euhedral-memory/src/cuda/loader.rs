//! The CUDA driver's library name, with the generic loader ([`crate::loader`]) re-exported so this module keeps the
//! API it always had.

pub use crate::loader::*;

/// The CUDA driver library's name for the loader: `libcuda.so.1` on Unix, `nvcuda.dll` on Windows.
pub const DRIVER_LIBRARY: &str = if cfg!(windows) {
    "nvcuda.dll"
} else {
    "libcuda.so.1"
};

#[cfg(test)]
#[path = "../../tests/unit/cuda/loader.rs"]
mod tests;
