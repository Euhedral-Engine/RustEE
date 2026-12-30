# euhedral-media

Backend-neutral video and audio media primitives for RustEE.

## What is in this crate

| Type / Trait | Role | Thread safety |
|---|---|---|
| `VideoCodec`, `PixelFormat`, `ColorInfo`, `Rational`, `Timestamp`, `VideoFormat`, `EncodedPacket`, `AccessUnit` | Video stream descriptors, timestamps, and compressed packet types. | `Send + Sync` |
| `ChannelRole`, `AudioLayout`, `SampleFormat`, `AudioFormat`, `PcmBlock` | Audio layouts, PCM sample descriptors, and PCM blocks. | `Send + Sync` |
| `MediaBufPool`, `MediaBuf` | Reusable byte buffer pool and owned buffer that returns capacity on drop. | `Send + Sync` |
| `BitstreamFraming`, `coded_size`, `OpenGopFilter` | Codec configuration record parsing (`avcC`, `hvcC`, `av1C`, Annex-B), H.264/HEVC SPS coded-size parsing, and open-GOP leading-picture filtering. | `BitstreamFraming`: `Send + Sync`; `OpenGopFilter`: `Send + Sync` (`&mut self`) |
| `Vp9FrameSlots`, `vp9_frame_slots` | Reads which reference slots a VP9 frame header refreshes, or which slot it shows again. | `Vp9FrameSlots`: `Send + Sync` (`Copy`); `vp9_frame_slots`: free function |
| `vp9_superframe_sizes` | Reads the sizes of the frames in a VP9 superframe from its index. | free function |
| `vp9_superframe_frames` | Splits a VP9 superframe into its frames. | free function |
| `BitReader`, `unescape_rbsp` (`bitstream`) | `unescape_rbsp` removes the emulation prevention bytes of an H.264 or HEVC NAL unit payload; `BitReader` reads its bits most significant first, with Exp-Golomb codes, and `bit_position()` gives the bits read so far. | `BitReader`: plain value, one owner through `&mut self`; `unescape_rbsp`: free function |
| `CompletionClock`, `CompletionClockConfig` | Deterministic predictor for hardware encode/decode completion deadlines using caller-supplied instants. | `Send + Sync` (`&mut self`) |
| `SurfacePool`, `SurfacePoolSpec`, `SurfaceLayout`, `SurfaceMemory`, `SurfaceGuard`, `VideoSurface` | Fixed-capacity video surface pool seam built on `euhedral-memory`'s `PitchedLayout`. | `Send + Sync` |
| `VideoDecoder`, `DecodeSession`, `DecodedPicture`, `AudioDecoder`, `AudioEncoder` | Single-owner decoder and audio codec traits, flush-generation tracking, and session driver. | `Send` (`&mut self`) |
| `VideoEncoder`, `EncodeSession`, `EncodeConfig`, `IntraRefreshConfig`, `RateControl` | Single-owner video encoder trait, gradual intra-refresh config, and session coordinating submission and bitstream locks independently. | `Send` (`&mut self`) |
| `DriverCallStat`, `NvdecDriverStats`, `NvencDriverStats` | Plain per-owner hardware driver call timing counters with configurable slow-call threshold. | `Send + Sync` (`Copy`) |
| `AacDecoder`, `AacConfig`, `AacStream`, `AudioSpecificConfig`, `AdtsHeader` | AAC-LC decoder (mono, stereo, 5.1; raw access units or ADTS) over the system libfdk-aac, loaded at run time. Emits 16-bit interleaved blocks. | `AacDecoder`: `Send` (`&mut self`, not `Sync`); config and header types: `Send + Sync` |
| `OpusDecoder`, `OpusConfig`, `OpusHead` | Opus decoder (mono and stereo, Vorbis-order surround, ambisonic family 2) over the system libopus, loaded at run time. Emits 48 kHz `f32` or 16-bit blocks. | `OpusDecoder`: `Send` (`&mut self`, not `Sync`); config and head types: `Send + Sync` |
| `Resampler`, `ResamplerSettings` | Stateful windowed-sinc sample-rate converter over `PcmBlock`s, keeping timestamps consistent at the new rate. | `Send + Sync` (`&mut self`) |
| `Downmix`, `DownmixSettings` | Channel downmix matrix: ITU 5.1 to stereo or mono by default, or a caller matrix (required for ambisonic input). | `Send + Sync` |
| `rescale`, `frames_to_ticks` (`timebase`) | Rounded time-base conversion helpers. | free functions |
| `BitstreamLocker`, `BitstreamLockRunner`, `KeyFrameLockRunner` | Pluggable bitstream lock execution seam and built-in `euhedral_core::generics::LatticeSource` runner. | `Send + Sync` |
| `fake::*` (feature `fake`) | Deterministic, wall-clock-free fake surface pool, video decoder/encoder, and audio decoder/encoder for tests. | `FakeSurfacePool`, `FakeBitstreamLocker`: `Send + Sync`; fake codecs: `Send` (`&mut self`) |
| `nvdec::*` (feature `nvdec`) | Runtime-loaded NVIDIA hardware video decoder (`NvdecDecoder`, `NvdecConfig`) and CUDA video surface pool (`CudaSurfacePool`, `CudaSurfacePoolConfig`, `CudaSurfaceMemoryMode`). | `CudaSurfacePool`: `Send + Sync`; `NvdecDecoder`: `Send` (`&mut self`) |
| `nvenc::*` (feature `nvenc`) | Runtime-loaded NVIDIA hardware video encoder (`NvencEncoder`, `NvencConfig`, `NvencSurfaceRegistration`) and thread-safe bitstream locker (`NvencBitstreamLocker`). | `NvencBitstreamLocker`: `Send + Sync`; `NvencEncoder`: `Send` (`&mut self`) |

## Audio decoders (AAC and Opus)

`AacDecoder` and `OpusDecoder` implement `AudioDecoder` over system libraries that are loaded at run time: libfdk-aac for AAC-LC and libopus for Opus. Nothing is linked at build time, bundled, or added as a Cargo dependency. When a library cannot be loaded, the decoder's constructor returns `MediaError::Unsupported` naming the library, and the rest of the crate keeps working.

Library lookup, per decoder: the file in `library_path` when set (only that file is tried); otherwise the file named by the environment variable `EUHEDRAL_FDK_AAC` or `EUHEDRAL_OPUS`, then the default name (`libfdk-aac.so.2` / `libopus.so.0` on Linux, `fdk-aac.dll` / `opus.dll` on Windows).

- Linux: install the distribution packages that provide `libopus.so.0` (package `libopus0` on Debian and Ubuntu, `opus` on Fedora and Arch) and `libfdk-aac.so.2` (package `libfdk-aac2` on Debian and Ubuntu, from the `multiverse` or `non-free` component on some releases; `fdk-aac-free` on Fedora; `libfdk-aac` on Arch).
- Windows: ship `fdk-aac.dll` and `opus.dll` with the application and pass their absolute paths in `library_path`. A bare name loads from the Windows system directory only.

Output and timestamps:

- Layout comes from the stream: AAC channel configurations 1, 2 and 6 (5.1: front left and right, centre, LFE, back left and right); Opus mapping families 0, 1 (Vorbis order) and 2 (ACN ambisonic roles, then an optional front left and right pair). `layout()` returns it.
- `set_output_layout` chooses mono or stereo and downmixes with the ITU coefficients of `DownmixSettings` (defaults: centre and surround `1/sqrt(2)`, LFE dropped). Ambisonic input is refused until the caller passes a matrix with `set_downmix(Downmix::with_matrix(..))`.
- Each packet's `pts` is converted once from `input_time_base` to `output_time_base` at the decoder; blocks of one packet continue from it by frame count, and later stages (`Resampler`, `Downmix`) only carry timestamps.
- AAC emits 16-bit interleaved samples, runs with the library's output limiter off so samples are not delayed, does not trim encoder delay, and on `flush` emits the one block the library still holds. Opus emits 48 kHz `f32` (default) or 16-bit interleaved samples, applies the header's output gain and trims the pre-skip: the first block's `pts` advances by the trimmed duration. Opus has nothing to drain on `flush`.
- A refused packet comes back untouched with its error and nothing is appended to the output. A packet that passes those checks and that libfdk-aac then rejects is consumed as damaged: no audio comes out for it, `AacDecoder::damaged_packets` counts it, the library restarts so the next packet decodes as the start of a new stream, and `decode` returns `Ok`. An ADTS packet is checked frame by frame before the library sees it (whole frames only, at most `MAX_FRAMES_PER_PACKET`). `flush` leaves the decoder as a new one.

Thread safety: both decoders are `Send` and driven by one owner through `&mut self`; neither is `Sync`, and neither takes locks, spawns threads or waits. `Resampler` and `Downmix` are plain values with the same single-owner rule for the stateful `Resampler`.

```rust
use euhedral_media::{
    AacConfig, AacDecoder, AacStream, AudioDecoder, MediaError, Rational, Resampler,
    ResamplerSettings,
};

// Without the libraries installed the constructor reports which one is missing.
let mut config = AacConfig::new(AacStream::Adts, Rational::new(1, 48_000));
config.library_path = Some("/nonexistent/libfdk-aac.so.2".into());
match AacDecoder::new(config) {
    Err(MediaError::Unsupported(reason)) => assert!(reason.contains("fdk-aac")),
    other => panic!("unexpected {other:?}"),
}

// Settings are checked when the stage is built.
assert!(Resampler::new(ResamplerSettings::new(48_000), Rational::new(1, 1000)).is_ok());
assert!(Resampler::new(ResamplerSettings::new(5), Rational::new(1, 1000)).is_err());
```

The live tests (`tests/audio_decoders.rs`) skip with a message when a library is missing, and fail instead when `EUHEDRAL_AUDIO_REQUIRED=1`. Their fixtures are described in `tests/fixtures/audio/README.md`.

## Video encode with B-frames

`NvencEncoder` encodes with B-frames (`EncodeConfig::b_frames`) and rate-control lookahead (`lookahead_depth`) where the card allows; a larger `extra_output_delay` is the knob to raise if locks come back stale on a given driver or card. Frames come out in decode order, each once, with their real `pts`. Call `EncodeSession::drain` at end of stream to output every held frame, then keep pumping locks. Keep input storage until `NvencEncoder::try_poll_input_consumed` reports its tag. Drive bitstream locks and poll consumed inputs when host submission reports `Busy`. Enabled host staging needs at least one slot plus the configured B-frames, lookahead depth, and extra output delay. Budget one additional NVENC session on the GPU that opens the first encoder. A failed flush or a lost reordered frame requires a successful flush or reconfiguration. A retryable lock error keeps its frame reserved. Call `EncodeSession::retry_lock` with the outcome's buffer index and pump the lock again, or flush to discard the frame. A failed NVENC unlock disables its index until reconfiguration. When too few indices remain for the output delay, submissions return the terminal error and drain can finish residual output. `EncodeSession::configure` returns `Busy` while a dispatched lock outcome still needs to be processed by `on_lock_done`. Flush or reconfiguration can discard a request whose runner dropped its callback.

## Video decode: pending pictures

`VideoDecoder::waits()` (and `DecodeSession::waits()`) reports `pending_decodes`: the accepted packets whose picture, or `Corrupt`, has not yet come out of `feed`, `advance`, `try_feed_held` or `end_of_stream`. On a stream with B-frames it counts the pictures the decoder still holds for reordering. `feed` refuses with `Busy` only while `pending_decodes` is above 0, and after `end_of_stream` it stays above 0 until `EndOfStream` comes out, so a caller that keeps calling `advance` while it is above 0, and releases the output surfaces it is given, gets every output. After a flush it counts only the decode jobs still running from before it and reaches 0 once `advance` retires them; it is 0 after `EndOfStream`. Packets that open-GOP filtering drops are never accepted and never count. A packet that carries no picture (for example only parameter sets) does not count once parsed. A picture the stream never shows may count for a short while, and the count reads 0 once the device is lost.

For one packet, `Picture(pts)` comes out before the `Corrupt(pts)` of each further picture that decoded whole, on every codec; a further picture that was itself damaged can come out first, and when the picture that comes out first is damaged the packet gives no `Picture`. A packet that holds several pictures gives the first picture to come out as the `Picture` and each further one as `Corrupt`, all under the packet's pts. The outputs of different packets can interleave in display order, and a packet whose only picture is damaged gives `Corrupt(pts)` with no `Picture`. `FakeVideoDecoder` takes one picture per packet and does not model a packet with several.

## Android surface video decode

On Android API 28 and later, `android::AndroidVideoDecoder` decodes H.264, HEVC, and AV1 to an acquired `NativeWindow`. The decoder is `Send` and driven by one owner. Select a known hardware component with `with_codec_name`, or let Android choose with `new` and check `codec_name` after configuration.

Set an event doorbell, configure the stream, and call `advance` when notified. Configuration, flush, and native failures are asynchronous. Use `probe().room` for packet admission. The decoder reports its available presentation lease credits through `available_surface_slots`.

Use NV12 for 8-bit or P010 for 10-bit logical output. Native-window storage is opaque and cannot be accessed using the picture's plane descriptors or pitches.

Outputs preserve the caller's timestamp and optional packet tag. Set `identity_history` for the number of recent native submissions to retain. Inputs may produce no picture. An expired identity ends its pending wait without reporting corrupt data. If a picture later arrives for that identity, the decoder reports a failure without presenting it. Consume a presentation buffer with `present_at` using CLOCK_MONOTONIC nanoseconds, or drop it to discard. Flush and reconfiguration invalidate earlier presentation buffers. Keep the external window consumer alive until `shutdown` completes on a thread outside the lattice.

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
