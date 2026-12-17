//! Backend-neutral video and audio media primitives on the Euhedral control plane.
//!
//! Provides media value types, lock-free pooled byte buffers, bitstream framing and SPS parsing,
//! open-GOP filtering, deterministic adaptive completion pacing, a surface pool seam, video and
//! audio codec traits, plain single-owner decode/encode sessions, and a pluggable bitstream lock
//! runner with a built-in ordered key-frame lattice source.
//!
//! Features:
//! - `fake`: deterministic, wall-clock-free fake surface pool and video/audio codecs for tests.
//! - `nvdec`, `nvenc`, `nvidia`, `cuda`: NVIDIA hardware backend feature gates.

#![cfg_attr(not(any(feature = "nvdec", feature = "nvenc")), forbid(unsafe_code))]
#![deny(unsafe_code)]

pub mod audio;
pub mod bitstream;
pub mod buf;
pub mod completion_clock;
pub mod decode;
pub mod encode;
pub mod error;
#[cfg(feature = "fake")]
pub mod fake;
pub mod lock_runner;
#[cfg(feature = "nvdec")]
pub mod nvdec;
#[cfg(feature = "nvenc")]
pub mod nvenc;
pub mod stats;
pub mod surface;
pub mod types;

pub use audio::{
    AudioDecoder, AudioEncoder, AudioFormat, AudioLayout, ChannelRole, PcmBlock, SampleFormat,
};
pub use bitstream::{BitstreamFraming, OpenGopFilter, coded_size};
pub use buf::{DEFAULT_MAX_RETAINED_CAPACITY, MediaBuf, MediaBufPool};
pub use completion_clock::{CompletionClock, CompletionClockConfig};
pub use decode::{
    DecodeOutput, DecodeProbe, DecodeSession, DecodeWaits, DecodedPicture, VideoDecoder,
};
pub use encode::{
    EncodeConfig, EncodeInput, EncodeMeta, EncodePreset, EncodeSession, EncodeStatus, EncodeTuning,
    IntraRefreshConfig, MultiPassMode, RateControl, SplitFrameMode, VideoEncoder,
};
pub use error::MediaError;
pub use lock_runner::{
    BitstreamLockRunner, BitstreamLocker, KeyFrameLockRunner, LockCallback, LockOutcome,
    LockRequest, LockedFrame,
};
pub use stats::{
    DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS, DriverCallStat, NvdecDriverStats, NvencDriverStats,
};
pub use surface::{
    SurfaceGuard, SurfaceLayout, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface,
    WakeDoorbell,
};
pub use types::{
    AccessUnit, ColorInfo, EncodedPacket, PixelFormat, Rational, Timestamp, VideoCodec, VideoFormat,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
