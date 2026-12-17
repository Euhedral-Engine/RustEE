//! Deterministic, wall-clock-free fake codecs and surface pool for tests (feature `fake`).

pub mod audio;
pub mod decode;
pub mod encode;
pub mod surface;

pub use audio::{FakeAudioDecoder, FakeAudioEncoder};
pub use decode::{FakeVideoDecoder, FakeVideoDecoderConfig};
pub use encode::{FakeBitstreamLocker, FakeVideoEncoder, FakeVideoEncoderConfig};
pub use surface::FakeSurfacePool;
