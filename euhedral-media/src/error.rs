//! Error type shared by media codecs, bitstream parsers, surface pools, and sessions.

use std::error::Error;
use std::fmt;

use euhedral_gpu::GpuError;
use euhedral_memory::LayoutError;

/// Error returned by media parsing, configuration, surface allocation, and codec operations.
///
/// Thread safety: immutable value type (`Send + Sync`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MediaError {
    /// Caller supplied an invalid configuration, dimension, or argument.
    InvalidConfig(String),
    /// Requested codec, pixel format, sample format, or capability is unsupported.
    Unsupported(String),
    /// A bounded queue, buffer pool, or hardware engine is full; retry later.
    Busy,
    /// Input bitstream or sample framing is malformed or truncated.
    Corrupt(String),
    /// Operation attempted after end-of-stream.
    EndOfStream,
    /// Underlying hardware device or execution context was lost or cancelled.
    DeviceLost(String),
    /// Native media driver returned an error status.
    Driver {
        call: &'static str,
        code: i32,
        message: String,
    },
    /// Native media backend library or required symbols are unavailable on this system.
    BackendUnavailable(String),
    /// Underlying GPU operation failed.
    Gpu(GpuError),
    /// Backing memory allocation or registration failed.
    Memory(String),
    /// Pitched plane or multi-plane surface geometry was invalid.
    Layout(LayoutError),
}

impl fmt::Display for MediaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(msg) => write!(f, "invalid media configuration: {msg}"),
            Self::Unsupported(msg) => write!(f, "unsupported media feature: {msg}"),
            Self::Busy => f.write_str("media resource busy; retry later"),
            Self::Corrupt(msg) => write!(f, "corrupt media data: {msg}"),
            Self::EndOfStream => f.write_str("media stream reached end of stream"),
            Self::DeviceLost(msg) => write!(f, "media device lost: {msg}"),
            Self::Driver {
                call,
                code,
                message,
            } => write!(f, "media driver error in {call} ({code}): {message}"),
            Self::BackendUnavailable(msg) => write!(f, "media backend unavailable: {msg}"),
            Self::Gpu(err) => write!(f, "gpu error: {err}"),
            Self::Memory(msg) => write!(f, "media memory error: {msg}"),
            Self::Layout(err) => write!(f, "surface layout error: {err}"),
        }
    }
}

impl Error for MediaError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Gpu(err) => Some(err),
            Self::Layout(err) => Some(err),
            _ => None,
        }
    }
}

impl From<GpuError> for MediaError {
    fn from(err: GpuError) -> Self {
        Self::Gpu(err)
    }
}

impl From<LayoutError> for MediaError {
    fn from(err: LayoutError) -> Self {
        Self::Layout(err)
    }
}
