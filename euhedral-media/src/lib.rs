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

#![deny(unsafe_code)]

pub mod aac;
#[cfg(any(target_os = "android", all(test, target_os = "linux")))]
pub mod android;
pub mod audio;
mod audio_out;
pub mod bitstream;
pub mod buf;
mod codec_lib;
pub mod completion_clock;
pub mod decode;
pub mod downmix;
pub mod encode;
pub mod error;
#[cfg(feature = "fake")]
pub mod fake;
pub mod lock_runner;
#[cfg(feature = "nvdec")]
pub mod nvdec;
#[cfg(feature = "nvenc")]
pub mod nvenc;
pub mod opus;
mod pcm;
pub mod resample;
pub mod stats;
pub mod surface;
pub mod timebase;
pub mod types;

pub use aac::{AacConfig, AacDecoder, AacStream, AdtsHeader, AudioSpecificConfig};
pub use audio::{
    AudioDecoder, AudioEncoder, AudioFormat, AudioLayout, ChannelRole, PcmBlock, SampleFormat,
};
pub use bitstream::{
    BitstreamFraming, OpenGopFilter, Vp9FrameSlots, coded_size, vp9_frame_slots,
    vp9_superframe_frames, vp9_superframe_sizes,
};
pub use buf::{DEFAULT_MAX_RETAINED_CAPACITY, MediaBuf, MediaBufPool};
pub use completion_clock::{CompletionClock, CompletionClockConfig};
pub use decode::{
    DecodeOutput, DecodeProbe, DecodeSession, DecodeWaits, DecodedPicture, VideoDecoder,
};
pub use downmix::{Downmix, DownmixSettings};
pub use encode::{
    EncodeConfig, EncodeInput, EncodeMeta, EncodePreset, EncodeSession, EncodeStatus, EncodeTuning,
    IntraRefreshConfig, MultiPassMode, RateControl, SplitFrameMode, VideoEncoder,
};
pub use error::MediaError;
pub use lock_runner::{
    BitstreamLockRunner, BitstreamLocker, KeyFrameLockRunner, LockCallback, LockOutcome,
    LockRequest, LockedFrame,
};
pub use opus::{OpusConfig, OpusDecoder, OpusHead};
pub use resample::{Resampler, ResamplerSettings};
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
