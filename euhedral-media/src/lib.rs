//! Backend-neutral video and audio media primitives on the Euhedral control plane.
//!
//! Provides media value types, lock-free pooled byte buffers, bitstream framing and SPS parsing,
//! open-GOP filtering, deterministic adaptive completion pacing, a surface pool seam, video and
//! audio codec traits, plain single-owner decode/encode sessions, and a pluggable bitstream lock
//! runner with a built-in ordered key-frame lattice source.
//!
//! Features:
//! - `fake`: deterministic, wall-clock-free fake surface pool and video/audio codecs for tests.
//! - `nvdec`, `nvenc`, `nvidia`: NVIDIA hardware backend feature gates.

#![forbid(unsafe_code)]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]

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
    MultiPassMode, RateControl, SplitFrameMode, VideoEncoder,
};
pub use error::MediaError;
pub use lock_runner::{
    BitstreamLockRunner, BitstreamLocker, KeyFrameLockRunner, LockOutcome, LockRequest,
};
pub use surface::{
    SurfaceGuard, SurfaceLayout, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface,
};
pub use types::{
    AccessUnit, ColorInfo, EncodedPacket, PixelFormat, Rational, Timestamp, VideoCodec, VideoFormat,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
