# euhedral-media

Backend-neutral video and audio media primitives for RustEE.

## What is in this crate

| Type / Trait | Role | Thread safety |
|---|---|---|
| `VideoCodec`, `PixelFormat`, `ColorInfo`, `Rational`, `Timestamp`, `VideoFormat`, `EncodedPacket`, `AccessUnit` | Video stream descriptors, timestamps, and compressed packet types. | `Send + Sync` |
| `ChannelRole`, `AudioLayout`, `SampleFormat`, `AudioFormat`, `PcmBlock` | Audio layouts, PCM sample descriptors, and PCM blocks. | `Send + Sync` |
| `MediaBufPool`, `MediaBuf` | Reusable byte buffer pool and owned buffer that returns capacity on drop. | `Send + Sync` |
| `BitstreamFraming`, `coded_size`, `OpenGopFilter` | Codec configuration record parsing (`avcC`, `hvcC`, `av1C`, Annex-B), H.264/HEVC SPS coded-size parsing, and open-GOP leading-picture filtering. | `BitstreamFraming`: `Send + Sync`; `OpenGopFilter`: `Send + Sync` (`&mut self`) |
| `CompletionClock`, `CompletionClockConfig` | Deterministic predictor for hardware encode/decode completion deadlines using caller-supplied instants. | `Send + Sync` (`&mut self`) |
| `SurfacePool`, `SurfacePoolSpec`, `SurfaceLayout`, `SurfaceMemory`, `SurfaceGuard`, `VideoSurface` | Fixed-capacity video surface pool seam built on `euhedral-memory`'s `PitchedLayout`. | `Send + Sync` |
| `VideoDecoder`, `DecodeSession`, `DecodedPicture`, `AudioDecoder`, `AudioEncoder` | Single-owner decoder and audio codec traits, flush-generation tracking, and session driver. | `Send` (`&mut self`) |
| `VideoEncoder`, `EncodeSession`, `EncodeConfig`, `IntraRefreshConfig`, `RateControl` | Single-owner video encoder trait, gradual intra-refresh config, and session coordinating submission and bitstream locks independently. | `Send` (`&mut self`) |
| `DriverCallStat`, `NvdecDriverStats`, `NvencDriverStats` | Plain per-owner hardware driver call timing counters with configurable slow-call threshold. | `Send + Sync` (`Copy`) |
| `BitstreamLocker`, `BitstreamLockRunner`, `KeyFrameLockRunner` | Pluggable bitstream lock execution seam and built-in `euhedral_core::generics::LatticeSource` runner. | `Send + Sync` |
| `fake::*` (feature `fake`) | Deterministic, wall-clock-free fake surface pool, video decoder/encoder, and audio decoder/encoder for tests. | `FakeSurfacePool`, `FakeBitstreamLocker`: `Send + Sync`; fake codecs: `Send` (`&mut self`) |
| `nvdec::*` (feature `nvdec`) | Runtime-loaded NVIDIA hardware video decoder (`NvdecDecoder`, `NvdecConfig`) and CUDA video surface pool (`CudaSurfacePool`, `CudaSurfacePoolConfig`, `CudaSurfaceMemoryMode`). | `CudaSurfacePool`: `Send + Sync`; `NvdecDecoder`: `Send` (`&mut self`) |
| `nvenc::*` (feature `nvenc`) | Runtime-loaded NVIDIA hardware video encoder (`NvencEncoder`, `NvencConfig`, `NvencSurfaceRegistration`) and thread-safe bitstream locker (`NvencBitstreamLocker`). | `NvencBitstreamLocker`: `Send + Sync`; `NvencEncoder`: `Send` (`&mut self`) |

## Features

- `default = []`: core types, bitstream utilities, completion clock, surface seam, codec traits, sessions, and lock runners with no GPU driver dependency.
- `fake`: deterministic fake surface pool and video/audio codecs for testing.
- `nvdec`: runtime-loaded `libnvcuvid` hardware video decoder (`NvdecDecoder`, 8-, 10- and 12-bit 4:2:0 and 4:4:4 into `Nv12`/`P010`/`P012` and `Yuv444P8`/`Yuv444P10`/`Yuv444P12`, plus 8- and 10-bit 4:2:2 into `Nv16`/`P210`) and `CudaSurfacePool` (`Pitched` and `VmmExportable` backing); depends on `euhedral-memory/cuda` and `euhedral-gpu/cuda`.
- `nvenc`: runtime-loaded `libnvidia-encode` / `nvEncodeAPI64.dll` hardware video encoder (`NvencEncoder`) and `NvencBitstreamLocker`, built for NVENC API 13.0 (driver 570.0 or newer on Linux and Windows; older drivers are refused with `MediaError::Unsupported`); depends on `euhedral-memory/cuda` and `euhedral-gpu/cuda`.
- `nvidia`: enables both `nvdec` and `nvenc`.
- `cuda`: alias for `nvidia` used by workspace CUDA device builds and GPU tests.

For architecture, decode/encode lifecycles, and teardown diagrams, see [`docs/euhedral-media/`](../docs/euhedral-media/README.md).

## Example

```rust
use std::time::Duration;
use euhedral_media::{
    BitstreamFraming, CompletionClock, CompletionClockConfig, OpenGopFilter, Timestamp, VideoCodec,
};

// Parse an H.264 Annex-B header pass-through framing.
let framing = BitstreamFraming::new(VideoCodec::H264, &[0, 0, 0, 1, 0x67, 0x42, 0x00, 0x1E])
    .expect("valid Annex-B header");
assert_eq!(framing.length_size(), None);

// Filter open-GOP leading pictures before the first key picture's PTS.
let mut gop = OpenGopFilter::new();
assert!(!gop.should_drop(true, Timestamp(100)));
assert!(gop.should_drop(false, Timestamp(90)));
assert!(!gop.should_drop(false, Timestamp(110)));

// Predict completion deadlines from caller-supplied instants.
let mut clock = CompletionClock::new(CompletionClockConfig {
    seed: Duration::from_millis(4),
    margin: Duration::from_micros(500),
    ..CompletionClockConfig::default()
})
.expect("valid clock config");
assert_eq!(clock.estimate(), Duration::from_millis(4));
```
