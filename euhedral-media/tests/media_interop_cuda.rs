//! End-to-end live GPU integration tests combining `NvencEncoder`, `EncodeSession`,
//! `KeyFrameLockRunner`, `NvdecDecoder`, `DecodeSession`, `CudaSurfacePool`, and `CudaGpu` NVRTC
//! kernels (`all(feature = "nvdec", feature = "nvenc")`).
//!
//! When CUDA, NVRTC, `libnvcuvid`, or `libnvidia-encode` / `nvEncodeAPI64.dll` is unavailable and
//! none of `EUHEDRAL_DEVICE_REQUIRED`, `EUHEDRAL_NVDEC_REQUIRED`, or `EUHEDRAL_NVENC_REQUIRED` is
//! set, tests print a skip line and return cleanly. When any of those environment variables is set
//! (as under `bazel test --config=gpu`), any skip panics so GPU CI fails closed.

#![cfg(all(feature = "nvdec", feature = "nvenc"))]
#![allow(
    clippy::disallowed_methods,
    reason = "GPU hardware tests poll asynchronous device and lattice completion with a hang guard"
)]
#![allow(
    clippy::disallowed_types,
    reason = "test harness collects lock outcomes delivered from lattice worker callbacks"
)]

use std::collections::VecDeque;
use std::fmt::Display;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::generics::LatticeSource;
use euhedral_core::impls::DefaultExecutor;
use euhedral_gpu::cuda::{CudaGpu, CudaModule, CudaQueue, Nvrtc};
use euhedral_gpu::{
    Args, CompileOptions, Dim3, Lane, LaneEnqueue, Launch, Module, StreamOptions, open_shared_lanes,
};
use euhedral_graph::{Clock, LaneId, LanePool, Marker};
use euhedral_media::nvdec::{CudaSurfaceMemoryMode, CudaSurfacePool, NvdecConfig, NvdecDecoder};
use euhedral_media::nvenc::{NvencConfig, NvencEncoder};
use euhedral_media::{
    AccessUnit, ColorInfo, CompletionClock, CompletionClockConfig, DecodeOutput, DecodeSession,
    EncodeConfig, EncodeInput, EncodeMeta, EncodePreset, EncodeSession, EncodeStatus, EncodeTuning,
    EncodedPacket, IntraRefreshConfig, KeyFrameLockRunner, LockOutcome, MediaBuf, MediaBufPool,
    MediaError, MultiPassMode, PixelFormat, RateControl, Rational, SplitFrameMode, SurfaceMemory,
    SurfacePool, SurfacePoolSpec, Timestamp, VideoCodec, VideoFormat, VideoSurface,
};
use euhedral_memory::cuda::DeviceMemory;
use euhedral_memory::{Backend, LocationId};

const HANG_GUARD: Duration = Duration::from_secs(10);
const TEST_WIDTH: u32 = 256;
const TEST_HEIGHT: u32 = 128;
/// HEVC NVDEC hardware requires at least 144x144; 160 is a 16-aligned height above that floor.
const HEVC_TEST_HEIGHT: u32 = 160;

/// NVRTC CUDA kernels that fill an NV12 surface with two horizontal luma bands plus solid chroma,
/// and summarize decoded NV12 top/bottom luma and U/V chroma averages on the GPU.
const NV12_INTEROP_CUDA_SRC: &str = r#"
extern "C" __global__ void fill_nv12_bands(
    unsigned char* surface,
    unsigned int y_pitch,
    unsigned long long uv_offset,
    unsigned int uv_pitch,
    unsigned int width,
    unsigned int height,
    unsigned int y_top,
    unsigned int y_bot,
    unsigned int u_val,
    unsigned int v_val
) {
    unsigned int x = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned int y = blockIdx.y * blockDim.y + threadIdx.y;
    if (x < width && y < height) {
        unsigned char luma = (y < (height / 2u))
            ? static_cast<unsigned char>(y_top)
            : static_cast<unsigned char>(y_bot);
        surface[static_cast<unsigned long long>(y) * y_pitch + x] = luma;
    }
    unsigned int uv_w = (width + 1u) / 2u;
    unsigned int uv_h = (height + 1u) / 2u;
    if (x < uv_w && y < uv_h) {
        unsigned char* uv = surface + uv_offset + static_cast<unsigned long long>(y) * uv_pitch;
        uv[x * 2u] = static_cast<unsigned char>(u_val);
        uv[x * 2u + 1u] = static_cast<unsigned char>(v_val);
    }
}

extern "C" __global__ void summarize_nv12_halves(
    const unsigned char* surface,
    unsigned int y_pitch,
    unsigned long long uv_offset,
    unsigned int uv_pitch,
    unsigned int width,
    unsigned int height,
    unsigned long long* out_stats
) {
    // Single-thread deterministic reduction over 256x128 (32768 pixels).
    if (blockIdx.x != 0 || blockIdx.y != 0 || threadIdx.x != 0 || threadIdx.y != 0) {
        return;
    }
    unsigned long long top_sum = 0;
    unsigned long long top_cnt = 0;
    unsigned long long bot_sum = 0;
    unsigned long long bot_cnt = 0;
    unsigned int half = height / 2u;
    unsigned int margin = 4u;
    for (unsigned int y = 0; y < height; ++y) {
        const unsigned char* row = surface + static_cast<unsigned long long>(y) * y_pitch;
        if (y + margin < half) {
            for (unsigned int x = 0; x < width; ++x) {
                top_sum += row[x];
                top_cnt += 1;
            }
        } else if (y >= half + margin) {
            for (unsigned int x = 0; x < width; ++x) {
                bot_sum += row[x];
                bot_cnt += 1;
            }
        }
    }
    unsigned long long u_sum = 0;
    unsigned long long v_sum = 0;
    unsigned int uv_w = (width + 1u) / 2u;
    unsigned int uv_h = (height + 1u) / 2u;
    for (unsigned int y = 0; y < uv_h; ++y) {
        const unsigned char* row = surface + uv_offset + static_cast<unsigned long long>(y) * uv_pitch;
        for (unsigned int x = 0; x < uv_w; ++x) {
            u_sum += row[x * 2u];
            v_sum += row[x * 2u + 1u];
        }
    }
    out_stats[0] = top_sum;
    out_stats[1] = top_cnt;
    out_stats[2] = bot_sum;
    out_stats[3] = bot_cnt;
    out_stats[4] = u_sum;
    out_stats[5] = v_sum;
}
"#;

fn skip(reason: impl Display) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none()
            && std::env::var_os("EUHEDRAL_NVDEC_REQUIRED").is_none()
            && std::env::var_os("EUHEDRAL_NVENC_REQUIRED").is_none(),
        "EUHEDRAL_DEVICE_REQUIRED, EUHEDRAL_NVDEC_REQUIRED, or EUHEDRAL_NVENC_REQUIRED is set and the test would have skipped: {reason}"
    );
}

fn open_gpu() -> Option<Arc<CudaGpu>> {
    match CudaGpu::open(0) {
        Ok(gpu) => Some(gpu),
        Err(err) => {
            skip(format_args!("no CUDA device: {err}"));
            None
        }
    }
}

fn wait_for(what: &str, mut cond: impl FnMut() -> bool) {
    let start = Instant::now();
    while !cond() {
        assert!(
            start.elapsed() < HANG_GUARD,
            "timed out after {HANG_GUARD:?} waiting for {what}"
        );
        std::thread::yield_now();
    }
}

fn fast_clock() -> CompletionClock {
    CompletionClock::new(CompletionClockConfig {
        seed: Duration::ZERO,
        margin: Duration::ZERO,
        ..CompletionClockConfig::default()
    })
    .expect("valid test completion clock")
}

fn start_lock_lattice(
    name: &str,
    key_id: u64,
) -> (Arc<ControlPlaneLattice>, Arc<KeyFrameLockRunner>) {
    let mut cfg = LatticeConfig::with_executor(DefaultExecutor::new());
    cfg.name = name.into();
    let lattice = ControlPlaneLattice::new(cfg).expect("create control plane lattice");
    let runner = KeyFrameLockRunner::new(key_id);
    let source: Arc<dyn LatticeSource> = runner.clone();
    lattice
        .add_upstream(source)
        .expect("attach KeyFrameLockRunner to lattice");
    (lattice, runner)
}

fn has_annex_b_start_code(bytes: &[u8]) -> bool {
    bytes.windows(4).any(|w| w == [0x00, 0x00, 0x00, 0x01])
        || bytes.windows(3).any(|w| w == [0x00, 0x00, 0x01])
}

fn encode_config(codec: VideoCodec, pixel_format: PixelFormat, buffers: usize) -> EncodeConfig {
    encode_config_dims(codec, TEST_WIDTH, TEST_HEIGHT, pixel_format, buffers)
}

fn encode_config_dims(
    codec: VideoCodec,
    width: u32,
    height: u32,
    pixel_format: PixelFormat,
    buffers: usize,
) -> EncodeConfig {
    EncodeConfig {
        codec,
        width,
        height,
        pixel_format,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::Cbr {
            bitrate_kbps: 2_500,
        },
        vbv_seconds: 0.25,
        gop_length: 30,
        b_frames: 0,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: buffers,
        lookahead_depth: 0,
        extra_output_delay: 0,
        intra_refresh: None,
    }
}

fn solid_nv12(width: u32, height: u32, y_val: u8, u_val: u8, v_val: u8) -> Vec<u8> {
    let y_bytes = (width * height) as usize;
    let uv_bytes = (width * height / 2) as usize;
    let mut buf = vec![y_val; y_bytes + uv_bytes];
    for chunk in buf[y_bytes..].as_chunks_mut::<2>().0 {
        chunk[0] = u_val;
        chunk[1] = v_val;
    }
    buf
}

fn solid_p010(width: u32, height: u32, y10: u16, u10: u16, v10: u16) -> Vec<u8> {
    let y_samples = (width * height) as usize;
    let uv_pairs = (width * height / 4) as usize;
    let mut buf = Vec::with_capacity((y_samples + uv_pairs * 2) * 2);
    let y_msb = (y10 & 0x03FF) << 6;
    let u_msb = (u10 & 0x03FF) << 6;
    let v_msb = (v10 & 0x03FF) << 6;
    for _ in 0..y_samples {
        buf.extend_from_slice(&y_msb.to_le_bytes());
    }
    for _ in 0..uv_pairs {
        buf.extend_from_slice(&u_msb.to_le_bytes());
        buf.extend_from_slice(&v_msb.to_le_bytes());
    }
    buf
}

fn solid_packed4(width: u32, height: u32, c0: u8, c1: u8, c2: u8, c3: u8) -> Vec<u8> {
    let pixels = (width * height) as usize;
    let mut buf = Vec::with_capacity(pixels * 4);
    for _ in 0..pixels {
        buf.extend_from_slice(&[c0, c1, c2, c3]);
    }
    buf
}

/// Pumps pending locks through `runner` and collects `expected` finished `AccessUnit`s.
fn drain_locks(
    session: &mut EncodeSession<NvencEncoder>,
    runner: &Arc<KeyFrameLockRunner>,
    inbox: &Arc<Mutex<VecDeque<LockOutcome>>>,
    expected: usize,
) -> Vec<AccessUnit> {
    let mut consumed = Vec::new();
    let mut units = Vec::with_capacity(expected);
    wait_for("NVENC bitstreams and inputs retire", || {
        while let Some(outcome) = inbox.lock().expect("lock").pop_front() {
            let done = session.on_lock_done(outcome);
            let au = done.result.expect("bitstream lock must succeed");
            units.push(au);
        }

        consumed.clear();
        session
            .encoder_mut()
            .try_poll_input_consumed(&mut consumed)
            .expect("retire encoded inputs");
        for &(tag, ts) in &consumed {
            session.mark_input_consumed(tag, ts);
        }

        let now = Instant::now();
        let sink = Arc::clone(inbox);
        let _ = session.pump_locks(now, runner.as_ref(), move |outcome| {
            sink.lock().expect("lock").push_back(outcome);
        });

        units.len() >= expected && session.encoder_mut().pending_input_count() == 0
    });
    units
}

/// Reads back a decoded NV12 surface behind `ready` and returns `(avg_y, avg_u, avg_v)`.
fn read_nv12_averages(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
) -> (f64, f64, f64) {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let uv_plane = surface.layout.pitched.plane(1).expect("UV plane");
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue NV12 readback");
    wait_for("NV12 readback marker", || lanes.reached(copied));

    let y_pitch = y_plane.pitch() as usize;
    let y_row = y_plane.row_bytes() as usize;
    let y_rows = y_plane.rows() as usize;
    let mut y_sum: u64 = 0;
    let mut y_cnt: u64 = 0;
    for r in 0..y_rows {
        let start = y_plane.offset() as usize + r * y_pitch;
        for &px in &host[start..start + y_row] {
            y_sum += u64::from(px);
            y_cnt += 1;
        }
    }

    let uv_pitch = uv_plane.pitch() as usize;
    let uv_row = uv_plane.row_bytes() as usize;
    let uv_rows = uv_plane.rows() as usize;
    let mut u_sum: u64 = 0;
    let mut v_sum: u64 = 0;
    let mut uv_cnt: u64 = 0;
    for r in 0..uv_rows {
        let start = uv_plane.offset() as usize + r * uv_pitch;
        for pair in host[start..start + uv_row].as_chunks::<2>().0 {
            u_sum += u64::from(pair[0]);
            v_sum += u64::from(pair[1]);
            uv_cnt += 1;
        }
    }

    (
        y_sum as f64 / y_cnt as f64,
        u_sum as f64 / uv_cnt as f64,
        v_sum as f64 / uv_cnt as f64,
    )
}

/// Reads back a decoded P010 surface behind `ready` and returns 10-bit `(avg_y, avg_u, avg_v)`.
fn read_p010_averages(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
) -> (f64, f64, f64) {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let uv_plane = surface.layout.pitched.plane(1).expect("UV plane");
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue P010 readback");
    wait_for("P010 readback marker", || lanes.reached(copied));

    let y_pitch = y_plane.pitch() as usize;
    let y_row = y_plane.row_bytes() as usize;
    let y_rows = y_plane.rows() as usize;
    let mut y_sum: u64 = 0;
    let mut y_cnt: u64 = 0;
    for r in 0..y_rows {
        let start = y_plane.offset() as usize + r * y_pitch;
        for sample in host[start..start + y_row].as_chunks::<2>().0 {
            let val16 = u16::from_le_bytes([sample[0], sample[1]]);
            y_sum += u64::from(val16 >> 6);
            y_cnt += 1;
        }
    }

    let uv_pitch = uv_plane.pitch() as usize;
    let uv_row = uv_plane.row_bytes() as usize;
    let uv_rows = uv_plane.rows() as usize;
    let mut u_sum: u64 = 0;
    let mut v_sum: u64 = 0;
    let mut uv_cnt: u64 = 0;
    for r in 0..uv_rows {
        let start = uv_plane.offset() as usize + r * uv_pitch;
        for pair in host[start..start + uv_row].as_chunks::<4>().0 {
            let u16_val = u16::from_le_bytes([pair[0], pair[1]]);
            let v16_val = u16::from_le_bytes([pair[2], pair[3]]);
            u_sum += u64::from(u16_val >> 6);
            v_sum += u64::from(v16_val >> 6);
            uv_cnt += 1;
        }
    }

    (
        y_sum as f64 / y_cnt as f64,
        u_sum as f64 / uv_cnt as f64,
        v_sum as f64 / uv_cnt as f64,
    )
}

fn decode_all_with_eos<F>(
    dec_session: &mut DecodeSession<NvdecDecoder>,
    units: Vec<AccessUnit>,
    mut on_picture: F,
) where
    F: FnMut(euhedral_media::DecodedPicture),
{
    let mut dec_out = Vec::new();
    for au in units {
        let pkt = EncodedPacket {
            pts: au.pts,
            dts: au.pts,
            key: au.key,
            data: au.data,
        };
        let mut pending = Some(pkt);
        wait_for("NVDEC feed accepted", || {
            dec_session.advance(&mut dec_out).expect("advance NVDEC");
            for item in dec_out.drain(..) {
                match item {
                    DecodeOutput::Picture(pic) => on_picture(pic),
                    DecodeOutput::Failed(err) => panic!("unexpected decode failure: {err}"),
                    DecodeOutput::Corrupt(ts) => panic!("unexpected corrupt picture at {ts:?}"),
                    DecodeOutput::EndOfStream => panic!("premature EOS before end_of_stream"),
                }
            }
            let Some(pkt) = pending.take() else {
                return true;
            };
            match dec_session.feed(pkt, &mut dec_out) {
                Ok(()) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    false
                }
                Err((_, err)) => panic!("NVDEC feed error: {err}"),
            }
        });
    }

    wait_for("NVDEC end_of_stream accepted", || {
        dec_session.advance(&mut dec_out).expect("advance NVDEC");
        for item in dec_out.drain(..) {
            match item {
                DecodeOutput::Picture(pic) => on_picture(pic),
                DecodeOutput::Failed(err) => panic!("unexpected decode failure: {err}"),
                DecodeOutput::Corrupt(ts) => panic!("unexpected corrupt picture at {ts:?}"),
                DecodeOutput::EndOfStream => {}
            }
        }
        match dec_session.end_of_stream(&mut dec_out) {
            Ok(()) => true,
            Err(MediaError::Busy) => false,
            Err(err) => panic!("NVDEC end_of_stream error: {err}"),
        }
    });

    let mut saw_eos = false;
    wait_for("NVDEC EndOfStream emitted", || {
        dec_session.advance(&mut dec_out).expect("advance NVDEC");
        for item in dec_out.drain(..) {
            match item {
                DecodeOutput::Picture(pic) => on_picture(pic),
                DecodeOutput::EndOfStream => saw_eos = true,
                DecodeOutput::Failed(err) => panic!("unexpected decode failure: {err}"),
                DecodeOutput::Corrupt(ts) => panic!("unexpected corrupt picture at {ts:?}"),
            }
        }
        saw_eos
    });
    assert!(saw_eos, "expected DecodeOutput::EndOfStream");
}

fn open_encoder(
    gpu: &Arc<CudaGpu>,
    lanes: &Arc<LanePool<CudaQueue>>,
    lane_id: LaneId,
    cfg: NvencConfig,
) -> Option<NvencEncoder> {
    match NvencEncoder::new(Arc::clone(gpu), Arc::clone(lanes), lane_id, cfg) {
        Ok(enc) => Some(enc),
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            None
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    }
}

fn open_decoder(
    gpu: &Arc<CudaGpu>,
    lanes: &Arc<LanePool<CudaQueue>>,
    lane_id: LaneId,
    pool: Arc<CudaSurfacePool>,
) -> Option<NvdecDecoder> {
    match NvdecDecoder::new(
        Arc::clone(gpu),
        Arc::clone(lanes),
        lane_id,
        pool,
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => Some(dec),
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("NVDEC unavailable: {reason}"));
            None
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    }
}

fn run_nv12_codec_round_trip(codec: VideoCodec, lattice_name: &str, key_id: u64) {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-enc", StreamOptions::default()),
            ("interop-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate decode CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config(codec, PixelFormat::Nv12, buffers);
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure NVENC")
        .to_vec();

    let (lattice, runner) = start_lock_lattice(lattice_name, key_id);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    let samples: [(u8, u8, u8); 4] = [
        (48, 100, 160),
        (128, 128, 128),
        (204, 152, 104),
        (164, 112, 144),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(y, u, v)) in samples.iter().enumerate() {
        if idx == 2 {
            enc_session
                .reconfigure_bitrate(RateControl::Cbr {
                    bitrate_kbps: 5_000,
                })
                .expect("dynamic reconfigure_bitrate");
        }
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height: TEST_HEIGHT,
                    stride: TEST_WIDTH,
                    pixel_format: PixelFormat::Nv12,
                    data: MediaBuf::from_vec(solid_nv12(TEST_WIDTH, TEST_HEIGHT, y, u, v)),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit NV12 host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }

    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);
    if codec != VideoCodec::Av1 {
        for (idx, au) in units.iter().enumerate() {
            assert!(
                has_annex_b_start_code(au.data.as_slice()),
                "{codec:?} frame {idx} missing Annex-B start code"
            );
        }
    }

    // AV1 repeats Sequence Header OBU in-band on IDR; `codec_config` is MP4 av1C only.
    let codec_config = if codec == VideoCodec::Av1 {
        Vec::new()
    } else {
        headers
    };
    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec,
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config,
        })
        .expect("configure NVDEC");

    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, TEST_HEIGHT);
        assert_eq!(pic.surface.layout.pixel_format, PixelFormat::Nv12);
        let ready = pic.ready.expect("decode ready marker");
        let avgs = read_nv12_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded.push((pic.pts, avgs));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(exp_y, exp_u, exp_v), &(pts, (got_y, got_u, got_v)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 6.0,
            "{codec:?} frame {idx}: expected Y ~= {exp_y}, got {got_y:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 6.0,
            "{codec:?} frame {idx}: expected U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 6.0,
            "{codec:?} frame {idx}: expected V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);

    wait_for("decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(dec_pool.available(), dec_pool.capacity());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[test]
fn h264_nv12_round_trip_reconfigure_eos_and_zero_leaks() {
    run_nv12_codec_round_trip(VideoCodec::H264, "interop-h264", 101);
}

#[test]
fn av1_nv12_round_trip_reconfigure_eos_and_zero_leaks() {
    run_nv12_codec_round_trip(VideoCodec::Av1, "interop-av1", 102);
}

#[test]
fn hevc_p010_10bit_round_trip_reconfigure_eos_and_zero_leaks() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-p010-enc", StreamOptions::default()),
            ("interop-p010-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            pixel_format: PixelFormat::P010,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate P010 CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config_dims(
        VideoCodec::Hevc,
        TEST_WIDTH,
        HEVC_TEST_HEIGHT,
        PixelFormat::P010,
        buffers,
    );
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure HEVC P010 NVENC")
        .to_vec();

    let (lattice, runner) = start_lock_lattice("interop-hevc-p010", 103);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    let samples: [(u16, u16, u16); 4] = [
        (192, 400, 620),
        (512, 512, 512),
        (820, 608, 416),
        (656, 448, 576),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(y10, u10, v10)) in samples.iter().enumerate() {
        if idx == 2 {
            enc_session
                .reconfigure_bitrate(RateControl::Cbr {
                    bitrate_kbps: 5_000,
                })
                .expect("dynamic reconfigure_bitrate HEVC P010");
        }
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height: HEVC_TEST_HEIGHT,
                    stride: TEST_WIDTH * 2,
                    pixel_format: PixelFormat::P010,
                    data: MediaBuf::from_vec(solid_p010(
                        TEST_WIDTH,
                        HEVC_TEST_HEIGHT,
                        y10,
                        u10,
                        v10,
                    )),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit P010 host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }

    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);
    for (idx, au) in units.iter().enumerate() {
        assert!(
            has_annex_b_start_code(au.data.as_slice()),
            "HEVC P010 frame {idx} missing Annex-B start code"
        );
    }

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::Hevc,
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::P010,
            codec_config: headers,
        })
        .expect("configure HEVC P010 NVDEC");

    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, HEVC_TEST_HEIGHT);
        assert_eq!(pic.surface.layout.pixel_format, PixelFormat::P010);
        let ready = pic.ready.expect("decode ready marker");
        let avgs = read_p010_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded.push((pic.pts, avgs));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(exp_y, exp_u, exp_v), &(pts, (got_y, got_u, got_v)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 20.0,
            "HEVC P010 frame {idx}: expected 10-bit Y ~= {exp_y}, got {got_y:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 20.0,
            "HEVC P010 frame {idx}: expected 10-bit U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 20.0,
            "HEVC P010 frame {idx}: expected 10-bit V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);

    wait_for("P010 decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(dec_pool.available(), dec_pool.capacity());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[test]
fn host_rgba8_and_bgra8_to_h264_nv12_round_trip_preserves_luma_and_chroma_order() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-rgb-enc", StreamOptions::default()),
            ("interop-rgb-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate decode CudaSurfacePool");

    let (lattice, runner) = start_lock_lattice("interop-rgb-h264", 104);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));
    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;

    for (fmt_idx, pixel_format) in [PixelFormat::Rgba8, PixelFormat::Bgra8]
        .into_iter()
        .enumerate()
    {
        let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default())
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };
        let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool))
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };

        let mut enc_session =
            EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
        let enc_cfg = encode_config(VideoCodec::H264, pixel_format, buffers);
        let headers = enc_session
            .configure(&enc_cfg)
            .expect("configure RGB H.264 NVENC")
            .to_vec();

        // Logical RGB tuples: dark gray, bright gray, solid red, solid blue.
        let rgb_colors: [(u8, u8, u8); 4] =
            [(32, 32, 32), (224, 224, 224), (220, 20, 20), (20, 20, 220)];

        let mut units = Vec::with_capacity(rgb_colors.len());
        for (idx, &(r, g, b)) in rgb_colors.iter().enumerate() {
            if idx == 2 {
                enc_session
                    .reconfigure_bitrate(RateControl::Cbr {
                        bitrate_kbps: 4_000,
                    })
                    .expect("dynamic reconfigure_bitrate RGB H.264");
            }
            let raw = match pixel_format {
                PixelFormat::Rgba8 => solid_packed4(TEST_WIDTH, TEST_HEIGHT, r, g, b, 255),
                PixelFormat::Bgra8 => solid_packed4(TEST_WIDTH, TEST_HEIGHT, b, g, r, 255),
                _ => unreachable!(),
            };
            let status = enc_session
                .submit(
                    EncodeInput::Host {
                        width: TEST_WIDTH,
                        height: TEST_HEIGHT,
                        stride: TEST_WIDTH * 4,
                        pixel_format,
                        data: MediaBuf::from_vec(raw),
                    },
                    EncodeMeta {
                        tag: (fmt_idx as u64) * 10 + idx as u64 + 1,
                        pts: Timestamp((idx as i64 + 1) * 1000),
                        force_idr: idx == 0,
                    },
                    Instant::now(),
                )
                .expect("submit RGB host frame");
            assert_eq!(status, EncodeStatus::Queued);
            units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
        }

        assert_eq!(enc_session.free_buffer_count(), buffers);

        let mut dec_session = DecodeSession::new(decoder, Clock::wall());
        dec_session
            .configure(&VideoFormat {
                codec: VideoCodec::H264,
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                rate: Rational::new(30, 1),
                color: ColorInfo::BT709,
                pixel_format: PixelFormat::Nv12,
                codec_config: headers,
            })
            .expect("configure NVDEC for RGB round-trip");

        let mut decoded = Vec::new();
        decode_all_with_eos(&mut dec_session, units, |pic| {
            assert_eq!(pic.surface.layout.width, TEST_WIDTH);
            assert_eq!(pic.surface.layout.height, TEST_HEIGHT);
            let ready = pic.ready.expect("decode ready marker");
            let avgs = read_nv12_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
            decoded.push(avgs);
            drop(pic);
        });

        assert_eq!(decoded.len(), 4);
        let (dark_y, _, _) = decoded[0];
        let (bright_y, _, _) = decoded[1];
        let (red_y, red_u, red_v) = decoded[2];
        let (blue_y, blue_u, blue_v) = decoded[3];

        assert!(
            dark_y < 70.0 && bright_y > 180.0,
            "{pixel_format:?}: expected dark Y < 70 and bright Y > 180, got dark={dark_y:.2}, bright={bright_y:.2}"
        );
        // Red must map to high V / low U, and blue must map to high U / low V (verifying channel order).
        assert!(
            red_v > red_u + 40.0,
            "{pixel_format:?}: solid red must have V >> U, got Y={red_y:.2} U={red_u:.2} V={red_v:.2}"
        );
        assert!(
            blue_u > blue_v + 40.0,
            "{pixel_format:?}: solid blue must have U >> V, got Y={blue_y:.2} U={blue_u:.2} V={blue_v:.2}"
        );
        assert!(
            red_y > blue_y + 10.0,
            "{pixel_format:?}: BT.709 red luma ({red_y:.2}) must exceed blue luma ({blue_y:.2})"
        );

        dec_session.flush();
        enc_session.flush().expect("flush");
        wait_for("RGB decode surface pool fully reclaimed", || {
            dec_pool.reap();
            dec_pool.available() == dec_pool.capacity()
        });
        assert_eq!(dec_pool.available(), dec_pool.capacity());
    }

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
}

#[test]
fn zero_copy_nvrtc_kernel_surface_pool_nvenc_nvdec_gpu_readback_round_trip() {
    let Some(gpu) = open_gpu() else { return };
    if let Err(err) = Nvrtc::shared(None) {
        skip(format_args!("NVRTC unavailable: {err}"));
        return;
    }

    let module = CudaModule::from_source(&gpu, NV12_INTEROP_CUDA_SRC, &CompileOptions::default())
        .expect("compile NV12 interop CUDA kernels via NVRTC");
    let fill_kernel = module
        .kernel("fill_nv12_bands")
        .expect("lookup fill_nv12_bands kernel");
    let stats_kernel = module
        .kernel("summarize_nv12_halves")
        .expect("lookup summarize_nv12_halves kernel");

    // Lane 0: NVRTC produce + verify kernels; Lane 1: NVENC; Lane 2: NVDEC.
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-nvrtc", StreamOptions::default()),
            ("interop-nvenc", StreamOptions::default()),
            ("interop-nvdec", StreamOptions::default()),
        ],
    )
    .expect("open 3 shared CUDA lanes");
    let kernel_lane = lanes.pool.lane(LaneId(0)).expect("kernel lane").clone();

    let enc_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 4,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate encode CudaSurfacePool");
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate decode CudaSurfacePool");

    // Disable host staging completely to prove 100% zero-copy registered GPU surface path.
    let Some(encoder) = open_encoder(
        &gpu,
        &lanes.pool,
        LaneId(1),
        NvencConfig {
            host_staging_slots: 0,
            ..NvencConfig::default()
        },
    ) else {
        return;
    };
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(2), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config(VideoCodec::H264, PixelFormat::Nv12, buffers);
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure zero-copy H.264 NVENC")
        .to_vec();
    enc_session
        .encoder_mut()
        .register_cuda_surface_pool(&enc_pool)
        .expect("register encode CudaSurfacePool with NVENC");

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::H264,
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config: headers,
        })
        .expect("configure zero-copy H.264 NVDEC");

    let dev_mem = DeviceMemory {
        device: Arc::clone(gpu.device()),
        location: LocationId(0),
    };
    let stats_bytes = 6 * std::mem::size_of::<u64>();
    let stats_dev = dev_mem
        .alloc(stats_bytes as u64)
        .expect("allocate GPU stats output buffer");

    let (lattice, runner) = start_lock_lattice("interop-zero-copy", 105);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    // (y_top, y_bot, u_val, v_val)
    let patterns: [(u32, u32, u32, u32); 3] = [
        (208, 48, 100, 164),
        (72, 196, 156, 108),
        (168, 96, 128, 128),
    ];

    let mut encoded_units = Vec::with_capacity(patterns.len());
    for (idx, &(y_top, y_bot, u_val, v_val)) in patterns.iter().enumerate() {
        let enc_surface = enc_pool.try_acquire().expect("acquire encode surface slot");
        let SurfaceMemory::DevicePtr(enc_ptr) = enc_surface.memory else {
            panic!("expected DevicePtr");
        };
        let y_plane = enc_surface.layout.pitched.plane(0).expect("Y plane");
        let uv_plane = enc_surface.layout.pitched.plane(1).expect("UV plane");
        let y_pitch = u32::try_from(y_plane.pitch()).expect("Y pitch fits u32");
        let uv_pitch = u32::try_from(uv_plane.pitch()).expect("UV pitch fits u32");
        let uv_offset = uv_plane.offset();

        let grid = Dim3::new(TEST_WIDTH.div_ceil(16), TEST_HEIGHT.div_ceil(16), 1);
        let block = Dim3::new(16, 16, 1);
        let fill_args = Args::new()
            .device(enc_ptr)
            .arg(y_pitch)
            .arg(uv_offset)
            .arg(uv_pitch)
            .arg(TEST_WIDTH)
            .arg(TEST_HEIGHT)
            .arg(y_top)
            .arg(y_bot)
            .arg(u_val)
            .arg(v_val);

        // Launch NVRTC fill kernel on Lane 0 and capture Marker without waiting on host.
        let ((), fill_marker) = kernel_lane
            .submit_marked(|q| {
                #[allow(unsafe_code)]
                // SAFETY: `fill_args` matches `fill_nv12_bands` signature and `enc_ptr` stays live
                // until NVENC input consumption retires behind `fill_marker`.
                unsafe {
                    q.launch(
                        &fill_kernel,
                        Launch {
                            grid,
                            block,
                            shared_bytes: 0,
                            programmatic: false,
                        },
                        &fill_args,
                    )
                }
            })
            .expect("launch fill_nv12_bands on lane 0");

        // Submit zero-copy surface to NVENC on Lane 1 ordered directly behind `fill_marker`.
        let tag = idx as u64 + 1;
        let status = enc_session
            .submit(
                EncodeInput::RegisteredSurface {
                    slot: enc_surface.slot,
                    wait_marker: Some(fill_marker),
                },
                EncodeMeta {
                    tag,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit zero-copy registered surface to NVENC");
        assert_eq!(status, EncodeStatus::Queued);

        // Drain bitstream lock and wait for NVENC input-consumed retirement before releasing slot.
        let mut consumed = Vec::new();
        let mut input_done = false;
        let mut au_got = None;
        wait_for("zero-copy encode lock + input consumption", || {
            consumed.clear();
            enc_session.encoder_mut().poll_input_consumed(&mut consumed);
            for &(c_tag, ts) in &consumed {
                enc_session.mark_input_consumed(c_tag, ts);
                if c_tag == tag {
                    input_done = true;
                }
            }

            while let Some(outcome) = inbox.lock().expect("lock").pop_front() {
                let done = enc_session.on_lock_done(outcome);
                au_got = Some(done.result.expect("bitstream lock must succeed"));
            }

            let sink = Arc::clone(&inbox);
            let _ = enc_session.pump_locks(Instant::now(), runner.as_ref(), move |outcome| {
                sink.lock().expect("lock").push_back(outcome);
            });

            input_done && au_got.is_some()
        });

        drop(enc_surface);
        encoded_units.push(au_got.expect("locked access unit"));
    }

    assert_eq!(enc_pool.available(), enc_pool.capacity());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    let mut verified = Vec::with_capacity(patterns.len());
    decode_all_with_eos(&mut dec_session, encoded_units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, TEST_HEIGHT);
        let ready = pic.ready.expect("decode ready marker");
        let SurfaceMemory::DevicePtr(dec_ptr) = pic.surface.memory else {
            panic!("expected DevicePtr");
        };
        let y_plane = pic.surface.layout.pitched.plane(0).expect("Y plane");
        let uv_plane = pic.surface.layout.pitched.plane(1).expect("UV plane");
        let y_pitch = u32::try_from(y_plane.pitch()).expect("Y pitch fits u32");
        let uv_pitch = u32::try_from(uv_plane.pitch()).expect("UV pitch fits u32");
        let uv_offset = uv_plane.offset();

        let stats_args = Args::new()
            .device(dec_ptr)
            .arg(y_pitch)
            .arg(uv_offset)
            .arg(uv_pitch)
            .arg(TEST_WIDTH)
            .arg(TEST_HEIGHT)
            .device(stats_dev.addr);

        let mut host_stats = [0u64; 6];
        let ((), readback_marker) = kernel_lane
            .submit_marked_after(&[ready], |q| {
                #[allow(unsafe_code)]
                // SAFETY: `stats_args` matches `summarize_nv12_halves`, `dec_ptr` stays live while
                // `pic` is alive (and via `attach_retirement`), and `host_stats` stays live until
                // `readback_marker` retires.
                unsafe {
                    q.launch(
                        &stats_kernel,
                        Launch {
                            grid: Dim3::new(1, 1, 1),
                            block: Dim3::new(1, 1, 1),
                            shared_bytes: 0,
                            programmatic: false,
                        },
                        &stats_args,
                    )?;
                    q.copy_to_host(
                        host_stats.as_mut_ptr().cast::<u8>(),
                        stats_dev.addr,
                        stats_bytes,
                    )
                }
            })
            .expect("launch GPU verification kernel behind decode marker");

        dec_pool
            .attach_retirement(pic.surface.slot, Arc::clone(&lanes.queues), readback_marker)
            .expect("attach readback retirement marker");
        // Drop `pic` before `readback_marker` completes to also exercise deferred slot retirement!
        drop(pic);

        wait_for("GPU verification readback marker", || {
            lanes.queues.reached(readback_marker)
        });
        let top_avg = host_stats[0] as f64 / host_stats[1] as f64;
        let bot_avg = host_stats[2] as f64 / host_stats[3] as f64;
        let uv_pairs = f64::from((TEST_WIDTH / 2) * (TEST_HEIGHT / 2));
        let u_avg = host_stats[4] as f64 / uv_pairs;
        let v_avg = host_stats[5] as f64 / uv_pairs;
        verified.push((top_avg, bot_avg, u_avg, v_avg));
    });

    assert_eq!(verified.len(), patterns.len());
    for (idx, (&(exp_top, exp_bot, exp_u, exp_v), &(got_top, got_bot, got_u, got_v))) in
        patterns.iter().zip(verified.iter()).enumerate()
    {
        assert!(
            (got_top - f64::from(exp_top)).abs() <= 6.0,
            "zero-copy frame {idx}: expected top Y ~= {exp_top}, got {got_top:.2}"
        );
        assert!(
            (got_bot - f64::from(exp_bot)).abs() <= 6.0,
            "zero-copy frame {idx}: expected bot Y ~= {exp_bot}, got {got_bot:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 6.0,
            "zero-copy frame {idx}: expected U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 6.0,
            "zero-copy frame {idx}: expected V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");

    wait_for("encode and decode pools fully reclaimed", || {
        enc_pool.reap();
        dec_pool.reap();
        enc_pool.available() == enc_pool.capacity() && dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(enc_pool.available(), enc_pool.capacity());
    assert_eq!(dec_pool.available(), dec_pool.capacity());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
    #[allow(unsafe_code)]
    // SAFETY: all GPU work using `stats_dev` retired above.
    unsafe {
        dev_mem.free(stats_dev);
    }
}

fn solid_yuv444p8(width: u32, height: u32, y_val: u8, u_val: u8, v_val: u8) -> Vec<u8> {
    let plane = (width * height) as usize;
    let mut buf = Vec::with_capacity(plane * 3);
    buf.resize(plane, y_val);
    buf.resize(plane * 2, u_val);
    buf.resize(plane * 3, v_val);
    buf
}

fn solid_yuv444p10(width: u32, height: u32, y10: u16, u10: u16, v10: u16) -> Vec<u8> {
    let samples = (width * height) as usize;
    let mut buf = Vec::with_capacity(samples * 3 * 2);
    for val in [y10, u10, v10] {
        let msb = ((val & 0x03FF) << 6).to_le_bytes();
        for _ in 0..samples {
            buf.extend_from_slice(&msb);
        }
    }
    buf
}

fn solid_packed_rgb10(
    width: u32,
    height: u32,
    r10: u16,
    g10: u16,
    b10: u16,
    bgra: bool,
) -> Vec<u8> {
    let r = u32::from(r10 & 0x03FF);
    let g = u32::from(g10 & 0x03FF);
    let b = u32::from(b10 & 0x03FF);
    let word = if bgra {
        (3u32 << 30) | (r << 20) | (g << 10) | b
    } else {
        (3u32 << 30) | (b << 20) | (g << 10) | r
    };
    let bytes = word.to_le_bytes();
    let pixels = (width * height) as usize;
    let mut buf = Vec::with_capacity(pixels * 4);
    for _ in 0..pixels {
        buf.extend_from_slice(&bytes);
    }
    buf
}

fn solid_iyuv_pitched(
    width: u32,
    height: u32,
    y_stride: u32,
    y_val: u8,
    u_val: u8,
    v_val: u8,
) -> Vec<u8> {
    let y_pitch = y_stride as usize;
    let uv_pitch = y_pitch / 2;
    let h = height as usize;
    let uv_h = h / 2;
    let y_bytes = y_pitch * h;
    let uv_bytes = uv_pitch * uv_h;
    let mut buf = vec![0u8; y_bytes + uv_bytes * 2];
    for row in 0..h {
        let start = row * y_pitch;
        buf[start..start + width as usize].fill(y_val);
    }
    let u_base = y_bytes;
    let v_base = y_bytes + uv_bytes;
    let uv_w = (width / 2) as usize;
    for row in 0..uv_h {
        let u_start = u_base + row * uv_pitch;
        buf[u_start..u_start + uv_w].fill(u_val);
        let v_start = v_base + row * uv_pitch;
        buf[v_start..v_start + uv_w].fill(v_val);
    }
    buf
}

/// Reads back a decoded Yuv444P8 surface behind `ready` and returns `(avg_y, avg_u, avg_v)`.
fn read_yuv444p8_averages(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
) -> (f64, f64, f64) {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue Yuv444P8 readback");
    wait_for("Yuv444P8 readback marker", || lanes.reached(copied));

    let mut avgs = [0.0f64; 3];
    for (idx, avg) in avgs.iter_mut().enumerate() {
        let plane = surface.layout.pitched.plane(idx).expect("4:4:4 plane");
        let pitch = plane.pitch() as usize;
        let row_bytes = plane.row_bytes() as usize;
        let rows = plane.rows() as usize;
        let mut sum: u64 = 0;
        let mut cnt: u64 = 0;
        for r in 0..rows {
            let start = plane.offset() as usize + r * pitch;
            for &px in &host[start..start + row_bytes] {
                sum += u64::from(px);
                cnt += 1;
            }
        }
        *avg = sum as f64 / cnt as f64;
    }
    (avgs[0], avgs[1], avgs[2])
}

/// Reads back a decoded Yuv444P10 surface behind `ready` and returns 10-bit `(avg_y, avg_u, avg_v)`.
fn read_yuv444p10_averages(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
) -> (f64, f64, f64) {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue Yuv444P10 readback");
    wait_for("Yuv444P10 readback marker", || lanes.reached(copied));

    let mut avgs = [0.0f64; 3];
    for (idx, avg) in avgs.iter_mut().enumerate() {
        let plane = surface
            .layout
            .pitched
            .plane(idx)
            .expect("4:4:4 10-bit plane");
        let pitch = plane.pitch() as usize;
        let row_bytes = plane.row_bytes() as usize;
        let rows = plane.rows() as usize;
        let mut sum: u64 = 0;
        let mut cnt: u64 = 0;
        for r in 0..rows {
            let start = plane.offset() as usize + r * pitch;
            for sample in host[start..start + row_bytes].as_chunks::<2>().0 {
                let val16 = u16::from_le_bytes([sample[0], sample[1]]);
                sum += u64::from(val16 >> 6);
                cnt += 1;
            }
        }
        *avg = sum as f64 / cnt as f64;
    }
    (avgs[0], avgs[1], avgs[2])
}

#[test]
fn hevc_yuv444p8_round_trip_reconfigure_eos_and_zero_leaks() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-444p8-enc", StreamOptions::default()),
            ("interop-444p8-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            pixel_format: PixelFormat::Yuv444P8,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate Yuv444P8 CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config_dims(
        VideoCodec::Hevc,
        TEST_WIDTH,
        HEVC_TEST_HEIGHT,
        PixelFormat::Yuv444P8,
        buffers,
    );
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure HEVC Yuv444P8 NVENC")
        .to_vec();

    let (lattice, runner) = start_lock_lattice("interop-hevc-444p8", 106);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    let samples: [(u8, u8, u8); 4] = [
        (48, 100, 160),
        (128, 128, 128),
        (204, 152, 104),
        (164, 112, 144),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(y, u, v)) in samples.iter().enumerate() {
        if idx == 2 {
            enc_session
                .reconfigure_bitrate(RateControl::Cbr {
                    bitrate_kbps: 5_000,
                })
                .expect("dynamic reconfigure_bitrate HEVC Yuv444P8");
        }
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height: HEVC_TEST_HEIGHT,
                    stride: TEST_WIDTH,
                    pixel_format: PixelFormat::Yuv444P8,
                    data: MediaBuf::from_vec(solid_yuv444p8(TEST_WIDTH, HEVC_TEST_HEIGHT, y, u, v)),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit Yuv444P8 host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }

    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::Hevc,
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Yuv444P8,
            codec_config: headers,
        })
        .expect("configure HEVC Yuv444P8 NVDEC");

    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, HEVC_TEST_HEIGHT);
        assert_eq!(pic.surface.layout.pixel_format, PixelFormat::Yuv444P8);
        let ready = pic.ready.expect("decode ready marker");
        let avgs = read_yuv444p8_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded.push((pic.pts, avgs));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(exp_y, exp_u, exp_v), &(pts, (got_y, got_u, got_v)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 6.0,
            "HEVC Yuv444P8 frame {idx}: expected Y ~= {exp_y}, got {got_y:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 6.0,
            "HEVC Yuv444P8 frame {idx}: expected U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 6.0,
            "HEVC Yuv444P8 frame {idx}: expected V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);

    wait_for("Yuv444P8 decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(dec_pool.available(), dec_pool.capacity());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[test]
fn hevc_yuv444p10_round_trip_reconfigure_eos_and_zero_leaks() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-444p10-enc", StreamOptions::default()),
            ("interop-444p10-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            pixel_format: PixelFormat::Yuv444P10,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate Yuv444P10 CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config_dims(
        VideoCodec::Hevc,
        TEST_WIDTH,
        HEVC_TEST_HEIGHT,
        PixelFormat::Yuv444P10,
        buffers,
    );
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure HEVC Yuv444P10 NVENC")
        .to_vec();

    let (lattice, runner) = start_lock_lattice("interop-hevc-444p10", 107);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    let samples: [(u16, u16, u16); 4] = [
        (192, 400, 620),
        (512, 512, 512),
        (820, 608, 416),
        (656, 448, 576),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(y10, u10, v10)) in samples.iter().enumerate() {
        if idx == 2 {
            enc_session
                .reconfigure_bitrate(RateControl::Cbr {
                    bitrate_kbps: 5_000,
                })
                .expect("dynamic reconfigure_bitrate HEVC Yuv444P10");
        }
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height: HEVC_TEST_HEIGHT,
                    stride: TEST_WIDTH * 2,
                    pixel_format: PixelFormat::Yuv444P10,
                    data: MediaBuf::from_vec(solid_yuv444p10(
                        TEST_WIDTH,
                        HEVC_TEST_HEIGHT,
                        y10,
                        u10,
                        v10,
                    )),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit Yuv444P10 host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }

    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::Hevc,
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo {
                bit_depth: 10,
                ..ColorInfo::BT709
            },
            pixel_format: PixelFormat::Yuv444P10,
            codec_config: headers,
        })
        .expect("configure HEVC Yuv444P10 NVDEC");

    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, HEVC_TEST_HEIGHT);
        assert_eq!(pic.surface.layout.pixel_format, PixelFormat::Yuv444P10);
        let ready = pic.ready.expect("decode ready marker");
        let avgs = read_yuv444p10_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded.push((pic.pts, avgs));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(exp_y, exp_u, exp_v), &(pts, (got_y, got_u, got_v)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 20.0,
            "HEVC Yuv444P10 frame {idx}: expected 10-bit Y ~= {exp_y}, got {got_y:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 20.0,
            "HEVC Yuv444P10 frame {idx}: expected 10-bit U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 20.0,
            "HEVC Yuv444P10 frame {idx}: expected 10-bit V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);

    wait_for("Yuv444P10 decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(dec_pool.available(), dec_pool.capacity());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[test]
fn host_rgba10_and_bgra10_to_hevc_p010_round_trip_preserves_luma_and_chroma_order() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-rgb10-enc", StreamOptions::default()),
            ("interop-rgb10-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: HEVC_TEST_HEIGHT,
            pixel_format: PixelFormat::P010,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate P010 CudaSurfacePool");

    let (lattice, runner) = start_lock_lattice("interop-rgb10-hevc", 108);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));
    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;

    for (fmt_idx, pixel_format) in [PixelFormat::Rgba10, PixelFormat::Bgra10]
        .into_iter()
        .enumerate()
    {
        let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default())
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };
        let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool))
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };

        let mut enc_session =
            EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
        let mut enc_cfg = encode_config_dims(
            VideoCodec::Hevc,
            TEST_WIDTH,
            HEVC_TEST_HEIGHT,
            pixel_format,
            buffers,
        );
        enc_cfg.color = ColorInfo {
            bit_depth: 10,
            ..ColorInfo::BT709
        };
        let headers = enc_session
            .configure(&enc_cfg)
            .expect("configure 10-bit RGB HEVC NVENC")
            .to_vec();

        // Logical 10-bit RGB tuples: dark gray, bright gray, solid red, solid blue.
        let rgb_colors: [(u16, u16, u16); 4] = [
            (128, 128, 128),
            (896, 896, 896),
            (880, 80, 80),
            (80, 80, 880),
        ];

        let mut units = Vec::with_capacity(rgb_colors.len());
        let is_bgra = pixel_format == PixelFormat::Bgra10;
        for (idx, &(r, g, b)) in rgb_colors.iter().enumerate() {
            let raw = solid_packed_rgb10(TEST_WIDTH, HEVC_TEST_HEIGHT, r, g, b, is_bgra);
            let status = enc_session
                .submit(
                    EncodeInput::Host {
                        width: TEST_WIDTH,
                        height: HEVC_TEST_HEIGHT,
                        stride: TEST_WIDTH * 4,
                        pixel_format,
                        data: MediaBuf::from_vec(raw),
                    },
                    EncodeMeta {
                        tag: (fmt_idx as u64) * 10 + idx as u64 + 1,
                        pts: Timestamp((idx as i64 + 1) * 1000),
                        force_idr: idx == 0,
                    },
                    Instant::now(),
                )
                .expect("submit 10-bit RGB host frame");
            assert_eq!(status, EncodeStatus::Queued);
            units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
        }

        assert_eq!(enc_session.free_buffer_count(), buffers);

        let mut dec_session = DecodeSession::new(decoder, Clock::wall());
        dec_session
            .configure(&VideoFormat {
                codec: VideoCodec::Hevc,
                width: TEST_WIDTH,
                height: HEVC_TEST_HEIGHT,
                rate: Rational::new(30, 1),
                color: ColorInfo {
                    bit_depth: 10,
                    ..ColorInfo::BT709
                },
                pixel_format: PixelFormat::P010,
                codec_config: headers,
            })
            .expect("configure HEVC P010 NVDEC for 10-bit RGB round-trip");

        let mut decoded = Vec::new();
        decode_all_with_eos(&mut dec_session, units, |pic| {
            assert_eq!(pic.surface.layout.width, TEST_WIDTH);
            assert_eq!(pic.surface.layout.height, HEVC_TEST_HEIGHT);
            assert_eq!(pic.surface.layout.pixel_format, PixelFormat::P010);
            let ready = pic.ready.expect("decode ready marker");
            let avgs = read_p010_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
            decoded.push(avgs);
            drop(pic);
        });

        assert_eq!(decoded.len(), 4);
        let (dark_y, _, _) = decoded[0];
        let (bright_y, _, _) = decoded[1];
        let (red_y, red_u, red_v) = decoded[2];
        let (blue_y, blue_u, blue_v) = decoded[3];

        assert!(
            dark_y < 280.0 && bright_y > 720.0,
            "{pixel_format:?}: expected 10-bit dark Y < 280 and bright Y > 720, got dark={dark_y:.2}, bright={bright_y:.2}"
        );
        // Red must map to high V / low U, and blue must map to high U / low V (verifying R/B order).
        assert!(
            red_v > red_u + 160.0,
            "{pixel_format:?}: solid red must have V >> U, got Y={red_y:.2} U={red_u:.2} V={red_v:.2}"
        );
        assert!(
            blue_u > blue_v + 160.0,
            "{pixel_format:?}: solid blue must have U >> V, got Y={blue_y:.2} U={blue_u:.2} V={blue_v:.2}"
        );
        assert!(
            red_y > blue_y + 40.0,
            "{pixel_format:?}: BT.709 red luma ({red_y:.2}) must exceed blue luma ({blue_y:.2})"
        );

        dec_session.flush();
        enc_session.flush().expect("flush");
        wait_for("10-bit RGB decode surface pool fully reclaimed", || {
            dec_pool.reap();
            dec_pool.available() == dec_pool.capacity()
        });
        assert_eq!(dec_pool.available(), dec_pool.capacity());
    }

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
}

#[test]
fn host_iyuv_to_h264_nv12_round_trip_eos_and_zero_leaks() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-iyuv-enc", StreamOptions::default()),
            ("interop-iyuv-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate NV12 CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config(VideoCodec::H264, PixelFormat::Iyuv, buffers);
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure H.264 Iyuv NVENC")
        .to_vec();

    let (lattice, runner) = start_lock_lattice("interop-iyuv-h264", 109);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    let samples: [(u8, u8, u8); 4] = [
        (48, 100, 160),
        (128, 128, 128),
        (204, 152, 104),
        (164, 112, 144),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(y, u, v)) in samples.iter().enumerate() {
        // Exercise both tightly packed (stride == width) and padded host strides for IYUV.
        let stride = if idx < 2 { TEST_WIDTH } else { TEST_WIDTH + 64 };
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height: TEST_HEIGHT,
                    stride,
                    pixel_format: PixelFormat::Iyuv,
                    data: MediaBuf::from_vec(solid_iyuv_pitched(
                        TEST_WIDTH,
                        TEST_HEIGHT,
                        stride,
                        y,
                        u,
                        v,
                    )),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit Iyuv host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }

    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::H264,
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config: headers,
        })
        .expect("configure H.264 NV12 NVDEC");

    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, TEST_HEIGHT);
        assert_eq!(pic.surface.layout.pixel_format, PixelFormat::Nv12);
        let ready = pic.ready.expect("decode ready marker");
        let avgs = read_nv12_averages(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded.push((pic.pts, avgs));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(exp_y, exp_u, exp_v), &(pts, (got_y, got_u, got_v)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 6.0,
            "IYUV->H264 frame {idx}: expected Y ~= {exp_y}, got {got_y:.2}"
        );
        assert!(
            (got_u - f64::from(exp_u)).abs() <= 6.0,
            "IYUV->H264 frame {idx}: expected U ~= {exp_u}, got {got_u:.2}"
        );
        assert!(
            (got_v - f64::from(exp_v)).abs() <= 6.0,
            "IYUV->H264 frame {idx}: expected V ~= {exp_v}, got {got_v:.2}"
        );
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);

    wait_for("IYUV decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });
    assert_eq!(dec_pool.available(), dec_pool.capacity());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

/// Extracts the first header byte of every Annex-B NAL unit in `bytes`.
fn annex_b_nal_headers(bytes: &[u8]) -> Vec<u8> {
    let mut headers = Vec::new();
    let mut i = 0usize;
    while i + 3 < bytes.len() {
        if bytes[i] == 0 && bytes[i + 1] == 0 {
            if bytes[i + 2] == 1 {
                headers.push(bytes[i + 3]);
                i += 4;
                continue;
            }
            if i + 4 < bytes.len() && bytes[i + 2] == 0 && bytes[i + 3] == 1 {
                headers.push(bytes[i + 4]);
                i += 5;
                continue;
            }
        }
        i += 1;
    }
    headers
}

/// Reads back the top-left `width x height` luma region of a decoded NV12 surface behind `ready`.
fn read_nv12_region_luma_average(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
    width: u32,
    height: u32,
) -> f64 {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue NV12 readback");
    wait_for("NV12 region readback marker", || lanes.reached(copied));

    let y_pitch = y_plane.pitch() as usize;
    let y_off = y_plane.offset() as usize;
    let mut sum: u64 = 0;
    let mut count: u64 = 0;
    for r in 0..height as usize {
        let start = y_off + r * y_pitch;
        for &px in &host[start..start + width as usize] {
            sum += u64::from(px);
            count += 1;
        }
    }
    sum as f64 / count as f64
}

fn encode_h264_nv12_sequence(
    gpu: &Arc<CudaGpu>,
    lanes: &Arc<LanePool<CudaQueue>>,
    lane_id: LaneId,
    dims: (u32, u32),
    lumas: &[u8],
    pts_base: i64,
    runner: &Arc<KeyFrameLockRunner>,
) -> Option<(Vec<u8>, Vec<AccessUnit>)> {
    let (width, height) = dims;
    let encoder = open_encoder(gpu, lanes, lane_id, NvencConfig::default())?;
    let buf_pool = Arc::new(MediaBufPool::new(8, 32 * 1024).expect("MediaBufPool"));
    let mut enc_session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());
    let mut cfg = encode_config_dims(VideoCodec::H264, width, height, PixelFormat::Nv12, 4);
    cfg.rate_control = RateControl::ConstQp {
        qp_i: 18,
        qp_p: 18,
        qp_b: 18,
    };
    cfg.vbv_seconds = 0.0;
    let headers = enc_session
        .configure(&cfg)
        .expect("configure H.264 encoder")
        .to_vec();

    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    let mut units = Vec::with_capacity(lumas.len());
    for (idx, &y) in lumas.iter().enumerate() {
        let input = EncodeInput::Host {
            width,
            height,
            stride: width,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(solid_nv12(width, height, y, 128, 128)),
        };
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: Timestamp(pts_base + (idx as i64 + 1) * 1000),
            force_idr: idx == 0,
        };
        let status = enc_session
            .submit(input, meta, Instant::now())
            .expect("submit frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, runner, &inbox, 1));
    }
    enc_session.flush().expect("flush");
    Some((headers, units))
}

#[test]
fn nvdec_in_place_reconfigure_across_resolution_switch_within_max_coded_size() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("reconf-enc", StreamOptions::default()),
            ("reconf-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();
    let (lattice, runner) = start_lock_lattice("reconf-lock-lattice", 0xA001_0001);

    let lumas_small = [200u8, 140, 80];
    let Some((headers_small, units_small)) = encode_h264_nv12_sequence(
        &gpu,
        &lanes.pool,
        LaneId(0),
        (256, 160),
        &lumas_small,
        0,
        &runner,
    ) else {
        runner.complete_gracefully();
        lattice.close_gracefully(Duration::from_secs(5)).wait();
        return;
    };

    let lumas_large = [60u8, 120, 180];
    let Some((_headers_large, units_large)) = encode_h264_nv12_sequence(
        &gpu,
        &lanes.pool,
        LaneId(0),
        (384, 224),
        &lumas_large,
        10_000,
        &runner,
    ) else {
        runner.complete_gracefully();
        lattice.close_gracefully(Duration::from_secs(5)).wait();
        return;
    };

    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 512,
            height: 320,
            pixel_format: PixelFormat::Nv12,
            slots: 4,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate 512x320 decode pool");

    let dec_cfg = NvdecConfig::default().with_max_coded_size(512, 320);
    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(1),
        Arc::clone(&dec_pool),
        Clock::wall(),
        dec_cfg,
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::H264,
            width: 256,
            height: 160,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config: headers_small,
        })
        .expect("configure 256x160 NVDEC with 512x320 max_coded_size");

    // 1. Decode all 256x160 frames and release every surface/mapping so `!has_active_refs`.
    let mut dec_out = Vec::new();
    let mut small_decoded = Vec::new();
    for au in units_small {
        dec_session
            .feed(
                EncodedPacket {
                    pts: au.pts,
                    dts: au.pts,
                    key: au.key,
                    data: au.data,
                },
                &mut dec_out,
            )
            .expect("feed 256x160 packet");
        let mut got = None;
        wait_for("256x160 decoded picture", || {
            dec_session.advance(&mut dec_out).expect("advance 256x160");
            for item in dec_out.drain(..) {
                if let DecodeOutput::Picture(pic) = item {
                    got = Some(pic);
                    return true;
                }
            }
            false
        });
        let pic = got.expect("256x160 picture");
        let ready = pic.ready.expect("marker");
        let avg_y =
            read_nv12_region_luma_average(&lanes.queues, &dec_lane, &pic.surface, ready, 256, 160);
        small_decoded.push((pic.pts, avg_y));
        drop(pic);
    }
    wait_for("256x160 mapped frames unmapped before reconfigure", || {
        dec_session
            .advance(&mut dec_out)
            .expect("advance to unmap 256x160");
        dec_session.decoder().mapped_in_flight() == 0
    });
    assert_eq!(small_decoded.len(), lumas_small.len());
    for (idx, (&exp_y, &(pts, got_y))) in lumas_small.iter().zip(small_decoded.iter()).enumerate() {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 4.0,
            "256x160 frame {idx}: expected Y ~= {exp_y}, got {got_y:.2}"
        );
    }
    assert_eq!(
        dec_session.decoder().active_max_coded_size(),
        Some((512, 320))
    );

    // 2. Feed 384x224 stream into the SAME NvdecDecoder without calling configure() again.
    let mut large_decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units_large, |pic| {
        let ready = pic.ready.expect("marker");
        let avg_y =
            read_nv12_region_luma_average(&lanes.queues, &dec_lane, &pic.surface, ready, 384, 224);
        large_decoded.push((pic.pts, avg_y));
        drop(pic);
    });
    wait_for("384x224 mapped frames unmapped", || {
        dec_session
            .advance(&mut dec_out)
            .expect("advance to unmap 384x224");
        dec_session.decoder().mapped_in_flight() == 0
    });

    assert_eq!(large_decoded.len(), lumas_large.len());
    for (idx, (&exp_y, &(pts, got_y))) in lumas_large.iter().zip(large_decoded.iter()).enumerate() {
        assert_eq!(pts, Timestamp(10_000 + (idx as i64 + 1) * 1000));
        assert!(
            (got_y - f64::from(exp_y)).abs() <= 4.0,
            "384x224 frame {idx}: expected Y ~= {exp_y}, got {got_y:.2}"
        );
    }
    assert_eq!(
        dec_session.decoder().active_max_coded_size(),
        Some((512, 320))
    );

    let stats = *dec_session.decoder().driver_stats();
    assert_eq!(
        stats.create.count, 1,
        "resolution switch within max_coded_size must reuse the single decoder handle"
    );
    assert!(
        stats.reconfigure.count >= 1,
        "resolution switch within max_coded_size must invoke cuvidReconfigureDecoder, got {}",
        stats.reconfigure.count
    );
    assert!(stats.parse.count > 0);
    assert!(stats.decode_submit.count >= 6);
    assert!(stats.map.count >= 6);
    assert!(stats.unmap.count >= 6);

    let taken = dec_session.decoder_mut().take_driver_stats();
    assert_eq!(taken, stats);
    assert!(dec_session.decoder().driver_stats().is_empty());

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
}

#[test]
fn nvenc_gradual_intra_refresh_h264_and_hevc_emit_recovery_sei_and_decode_cleanly() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("ir-enc", StreamOptions::default()),
            ("ir-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let (lattice, runner) = start_lock_lattice("intra-refresh-lattice", 0xA002_0001);

    let width = 256u32;
    let height = HEVC_TEST_HEIGHT;
    let frame_count = 25usize;

    for codec in [VideoCodec::H264, VideoCodec::Hevc] {
        let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default())
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };
        let dec_pool = CudaSurfacePool::new(
            Arc::clone(&gpu),
            SurfacePoolSpec {
                width,
                height,
                pixel_format: PixelFormat::Nv12,
                slots: 4,
            },
            CudaSurfaceMemoryMode::Pitched,
        )
        .expect("allocate decode pool");
        let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool))
        else {
            runner.complete_gracefully();
            lattice.close_gracefully(Duration::from_secs(5)).wait();
            return;
        };

        let buf_pool = Arc::new(MediaBufPool::new(8, 32 * 1024).expect("MediaBufPool"));
        let mut enc_session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());
        let mut enc_cfg = encode_config_dims(codec, width, height, PixelFormat::Nv12, 4)
            .with_intra_refresh(IntraRefreshConfig::new(20, 4));
        // Infinite GOP is required by NVENC for periodic intra refresh.
        enc_cfg.gop_length = 0;
        let headers = enc_session
            .configure(&enc_cfg)
            .unwrap_or_else(|e| panic!("configure {codec:?} intra refresh: {e}"))
            .to_vec();

        let inbox = Arc::new(Mutex::new(VecDeque::new()));
        let mut all_units = Vec::with_capacity(frame_count);
        for idx in 0..frame_count {
            let y_val = 40u8.saturating_add(((idx * 7) % 180) as u8);
            let input = EncodeInput::Host {
                width,
                height,
                stride: width,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(solid_nv12(width, height, y_val, 128, 128)),
            };
            let meta = EncodeMeta {
                tag: idx as u64 + 1,
                pts: Timestamp((idx as i64 + 1) * 1000),
                force_idr: idx == 0,
            };
            let status = enc_session
                .submit(input, meta, Instant::now())
                .unwrap_or_else(|(_, e)| panic!("submit {codec:?} frame {idx}: {e}"));
            assert_eq!(status, EncodeStatus::Queued);
            let mut batch = drain_locks(&mut enc_session, &runner, &inbox, 1);
            all_units.append(&mut batch);
        }
        assert_eq!(all_units.len(), frame_count);

        let saw_sei = all_units.iter().any(|au| {
            let nals = annex_b_nal_headers(au.data.as_slice());
            match codec {
                VideoCodec::H264 => nals.iter().any(|&h| (h & 0x1F) == 6),
                VideoCodec::Hevc => nals.iter().any(|&h| ((h >> 1) & 0x3F) == 39),
                _ => false,
            }
        });
        assert!(
            saw_sei,
            "{codec:?} intra refresh with recovery_point_sei=true must emit SEI NAL units (H.264 type 6 / HEVC PREFIX_SEI type 39)"
        );

        let enc_stats = *enc_session.encoder_mut().driver_stats();
        assert!(enc_stats.encode.count >= frame_count as u64);
        assert!(enc_stats.map_input.count >= frame_count as u64);
        assert!(enc_stats.unmap_input.count >= frame_count as u64);
        assert!(enc_stats.lock_bitstream.count >= frame_count as u64);
        assert!(enc_stats.unlock_bitstream.count >= frame_count as u64);
        let taken = enc_session.encoder_mut().take_driver_stats();
        assert_eq!(taken, enc_stats);
        assert!(enc_session.encoder_mut().driver_stats().is_empty());

        let mut dec_session = DecodeSession::new(decoder, Clock::wall());
        dec_session
            .configure(&VideoFormat {
                codec,
                width,
                height,
                rate: Rational::new(30, 1),
                color: ColorInfo::BT709,
                pixel_format: PixelFormat::Nv12,
                codec_config: headers,
            })
            .unwrap_or_else(|e| panic!("configure {codec:?} NVDEC: {e}"));

        let mut decoded_pts = Vec::with_capacity(frame_count);
        decode_all_with_eos(&mut dec_session, all_units, |pic| {
            decoded_pts.push(pic.pts);
            drop(pic);
        });
        assert_eq!(decoded_pts.len(), frame_count);
        for (idx, &pts) in decoded_pts.iter().enumerate() {
            assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        }

        dec_session.flush();
        enc_session.flush().expect("flush");
        drop(dec_session);
        drop(enc_session);
    }

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
}

#[test]
fn nvenc_av1_intra_refresh_refuses_recovery_sei_and_accepts_without_sei() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("ir-av1-enc", StreamOptions::default()),
            ("ir-av1-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };

    let width = 256u32;
    let height = HEVC_TEST_HEIGHT;
    let buf_pool = Arc::new(MediaBufPool::new(8, 32 * 1024).expect("MediaBufPool"));
    let mut enc_session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());

    // AV1 has no SEI recovery point and must refuse `recovery_point_sei == true` with Unsupported.
    let mut bad_av1 = encode_config_dims(VideoCodec::Av1, width, height, PixelFormat::Nv12, 4)
        .with_intra_refresh(IntraRefreshConfig::new(20, 4));
    bad_av1.gop_length = 0;
    assert!(
        matches!(
            enc_session.configure(&bad_av1),
            Err(MediaError::Unsupported(_))
        ),
        "AV1 intra refresh with recovery_point_sei=true must return MediaError::Unsupported"
    );

    // AV1 intra refresh with `recovery_point_sei == false` encodes and decodes cleanly.
    let mut good_av1 = encode_config_dims(VideoCodec::Av1, width, height, PixelFormat::Nv12, 4)
        .with_intra_refresh(IntraRefreshConfig::new(20, 4).with_recovery_point_sei(false));
    good_av1.gop_length = 0;
    let headers = enc_session
        .configure(&good_av1)
        .expect("configure AV1 intra refresh without recovery SEI")
        .to_vec();
    assert!(!headers.is_empty(), "AV1 sequence header must be non-empty");

    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width,
            height,
            pixel_format: PixelFormat::Nv12,
            slots: 4,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate AV1 decode pool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let (lattice, runner) = start_lock_lattice("av1-ir-lattice", 0xA002_0002);
    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    let frame_count = 10usize;
    let mut units = Vec::with_capacity(frame_count);
    for idx in 0..frame_count {
        let input = EncodeInput::Host {
            width,
            height,
            stride: width,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(solid_nv12(width, height, 100 + (idx as u8) * 8, 128, 128)),
        };
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: Timestamp((idx as i64 + 1) * 1000),
            force_idr: idx == 0,
        };
        let status = enc_session
            .submit(input, meta, Instant::now())
            .expect("submit AV1 intra-refresh frame");
        assert_eq!(status, EncodeStatus::Queued);
        let mut batch = drain_locks(&mut enc_session, &runner, &inbox, 1);
        units.append(&mut batch);
    }
    assert_eq!(units.len(), frame_count);

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    dec_session
        .configure(&VideoFormat {
            codec: VideoCodec::Av1,
            width,
            height,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            // Raw OBU stream carries sequence headers in-band; pass empty codec_config.
            codec_config: Vec::new(),
        })
        .expect("configure AV1 NVDEC");

    let mut decoded_count = 0usize;
    decode_all_with_eos(&mut dec_session, units, |pic| {
        decoded_count += 1;
        drop(pic);
    });
    assert_eq!(decoded_count, frame_count);

    dec_session.flush();
    enc_session.flush().expect("flush");
    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

/// Host 4:2:2 semi-planar frame: solid luma, and chroma that differs between the top and bottom
/// halves so a decoder that keeps only half the chroma rows fails the vertical check.
fn split_chroma_422(
    width: u32,
    height: u32,
    ten_bit: bool,
    luma: u16,
    top: (u16, u16),
    bottom: (u16, u16),
) -> Vec<u8> {
    let put = |buf: &mut Vec<u8>, value: u16| {
        if ten_bit {
            buf.extend_from_slice(&((value & 0x03FF) << 6).to_le_bytes());
        } else {
            buf.push(value as u8);
        }
    };
    let mut buf = Vec::new();
    for _ in 0..width * height {
        put(&mut buf, luma);
    }
    for row in 0..height {
        let (u, v) = if row < height / 2 { top } else { bottom };
        for _ in 0..width / 2 {
            put(&mut buf, u);
            put(&mut buf, v);
        }
    }
    buf
}

/// Reads back a decoded 4:2:2 surface behind `ready`. Returns the mean luma and the mean `(U, V)`
/// of the top quarter and of the bottom quarter of the chroma rows, in the sample's own bit depth.
fn read_422_averages(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &VideoSurface,
    ready: Marker,
) -> (f64, (f64, f64), (f64, f64)) {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let ten_bit = surface.layout.pixel_format == PixelFormat::P210;
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let uv_plane = surface.layout.pitched.plane(1).expect("UV plane");
    assert_eq!(
        uv_plane.rows(),
        y_plane.rows(),
        "4:2:2 chroma keeps the full luma height"
    );
    let total_bytes = surface.layout.pitched.total_bytes() as usize;
    let mut host = vec![0u8; total_bytes];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base` covers `total_bytes`.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base, total_bytes)
            }
        })
        .expect("enqueue 4:2:2 readback");
    wait_for("4:2:2 readback marker", || lanes.reached(copied));

    let sample = |bytes: &[u8]| -> u64 {
        if ten_bit {
            u64::from(u16::from_le_bytes([bytes[0], bytes[1]]) >> 6)
        } else {
            u64::from(bytes[0])
        }
    };
    let width_bytes = if ten_bit { 2 } else { 1 };

    let y_pitch = y_plane.pitch() as usize;
    let (mut y_sum, mut y_cnt) = (0u64, 0u64);
    for r in 0..y_plane.rows() as usize {
        let start = y_plane.offset() as usize + r * y_pitch;
        let row_bytes = y_plane.row_bytes() as usize;
        for bytes in host[start..start + row_bytes].chunks_exact(width_bytes) {
            y_sum += sample(bytes);
            y_cnt += 1;
        }
    }

    let rows = uv_plane.rows() as usize;
    let uv_pitch = uv_plane.pitch() as usize;
    let uv_row = uv_plane.row_bytes() as usize;
    let band = |range: std::ops::Range<usize>| -> (f64, f64) {
        let (mut u_sum, mut v_sum, mut cnt) = (0u64, 0u64, 0u64);
        for r in range {
            let start = uv_plane.offset() as usize + r * uv_pitch;
            for pair in host[start..start + uv_row].chunks_exact(2 * width_bytes) {
                u_sum += sample(&pair[..width_bytes]);
                v_sum += sample(&pair[width_bytes..]);
                cnt += 1;
            }
        }
        (u_sum as f64 / cnt as f64, v_sum as f64 / cnt as f64)
    };
    let top = band(0..rows / 4);
    let bottom = band(rows - rows / 4..rows);
    (y_sum as f64 / y_cnt as f64, top, bottom)
}

/// Luma, top-half `(U, V)` and bottom-half `(U, V)` of one 4:2:2 test frame.
type Frame422 = (u16, (u16, u16), (u16, u16));

/// NVENC-encodes 4:2:2 host frames and NVDEC-decodes them back into a 4:2:2 surface pool.
/// Skips only when the device refuses 4:2:2 encode or decode.
fn run_422_round_trip(codec: VideoCodec, pixel_format: PixelFormat) {
    let ten_bit = pixel_format == PixelFormat::P210;
    let height = HEVC_TEST_HEIGHT;
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("interop-422-enc", StreamOptions::default()),
            ("interop-422-dec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let Some(encoder) = open_encoder(&gpu, &lanes.pool, LaneId(0), NvencConfig::default()) else {
        return;
    };
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height,
            pixel_format,
            slots: 6,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate 4:2:2 CudaSurfacePool");
    let Some(decoder) = open_decoder(&gpu, &lanes.pool, LaneId(1), Arc::clone(&dec_pool)) else {
        return;
    };

    let buf_pool = Arc::new(MediaBufPool::new(8, 4096).expect("create MediaBufPool"));
    let buffers = 4;
    let mut enc_session =
        EncodeSession::new(encoder, Arc::clone(&buf_pool), fast_clock(), fast_clock());
    let enc_cfg = encode_config_dims(codec, TEST_WIDTH, height, pixel_format, buffers);
    let headers = match enc_session.configure(&enc_cfg) {
        Ok(headers) => headers.to_vec(),
        Err(MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC 4:2:2 unsupported: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected 4:2:2 encode configure error: {err}"),
    };

    let (lattice, runner) = start_lock_lattice("interop-422", 111);
    let inbox: Arc<Mutex<VecDeque<LockOutcome>>> = Arc::new(Mutex::new(VecDeque::new()));

    // 10-bit samples use the full 0..1023 range; 8-bit frames use the same values scaled by 4.
    let scale = |v: u16| if ten_bit { v } else { v / 4 };
    let samples: [Frame422; 3] = [
        (
            scale(192),
            (scale(400), scale(620)),
            (scale(800), scale(300)),
        ),
        (
            scale(512),
            (scale(256), scale(768)),
            (scale(700), scale(380)),
        ),
        (
            scale(820),
            (scale(608), scale(416)),
            (scale(240), scale(720)),
        ),
    ];

    let mut units = Vec::with_capacity(samples.len());
    for (idx, &(luma, top, bottom)) in samples.iter().enumerate() {
        let status = enc_session
            .submit(
                EncodeInput::Host {
                    width: TEST_WIDTH,
                    height,
                    stride: TEST_WIDTH * if ten_bit { 2 } else { 1 },
                    pixel_format,
                    data: MediaBuf::from_vec(split_chroma_422(
                        TEST_WIDTH, height, ten_bit, luma, top, bottom,
                    )),
                },
                EncodeMeta {
                    tag: idx as u64 + 1,
                    pts: Timestamp((idx as i64 + 1) * 1000),
                    force_idr: idx == 0,
                },
                Instant::now(),
            )
            .expect("submit 4:2:2 host frame");
        assert_eq!(status, EncodeStatus::Queued);
        units.extend(drain_locks(&mut enc_session, &runner, &inbox, 1));
    }
    assert_eq!(units.len(), samples.len());
    assert_eq!(enc_session.free_buffer_count(), buffers);

    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    match dec_session.configure(&VideoFormat {
        codec,
        width: TEST_WIDTH,
        height,
        rate: Rational::new(30, 1),
        color: ColorInfo {
            bit_depth: if ten_bit { 10 } else { 8 },
            ..ColorInfo::BT709
        },
        pixel_format,
        codec_config: headers,
    }) {
        Ok(_) => {}
        Err(MediaError::Unsupported(reason)) => {
            skip(format_args!("NVDEC 4:2:2 unsupported: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected 4:2:2 decode configure error: {err}"),
    }

    let tolerance = if ten_bit { 24.0 } else { 6.0 };
    let mut decoded = Vec::new();
    decode_all_with_eos(&mut dec_session, units, |pic| {
        assert_eq!(pic.surface.layout.pixel_format, pixel_format);
        assert_eq!(pic.surface.layout.width, TEST_WIDTH);
        assert_eq!(pic.surface.layout.height, height);
        let ready = pic.ready.expect("decode ready marker");
        decoded.push((
            pic.pts,
            read_422_averages(&lanes.queues, &dec_lane, &pic.surface, ready),
        ));
        drop(pic);
    });

    assert_eq!(decoded.len(), samples.len());
    for (idx, (&(luma, top, bottom), &(pts, (got_y, got_top, got_bottom)))) in
        samples.iter().zip(decoded.iter()).enumerate()
    {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        let checks = [
            ("Y", f64::from(luma), got_y),
            ("U top", f64::from(top.0), got_top.0),
            ("V top", f64::from(top.1), got_top.1),
            ("U bottom", f64::from(bottom.0), got_bottom.0),
            ("V bottom", f64::from(bottom.1), got_bottom.1),
        ];
        for (name, expected, got) in checks {
            assert!(
                (got - expected).abs() <= tolerance,
                "{codec:?} {pixel_format:?} frame {idx}: expected {name} ~= {expected}, got {got:.2}"
            );
        }
    }

    dec_session.flush();
    enc_session.flush().expect("flush");
    assert_eq!(enc_session.free_buffer_count(), buffers);
    wait_for("4:2:2 decode surface pool fully reclaimed", || {
        dec_pool.reap();
        dec_pool.available() == dec_pool.capacity()
    });

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[test]
fn h264_nv16_round_trip_preserves_full_height_chroma() {
    run_422_round_trip(VideoCodec::H264, PixelFormat::Nv16);
}

#[test]
fn h264_p210_round_trip_preserves_full_height_chroma() {
    run_422_round_trip(VideoCodec::H264, PixelFormat::P210);
}

#[test]
fn hevc_nv16_round_trip_preserves_full_height_chroma() {
    run_422_round_trip(VideoCodec::Hevc, PixelFormat::Nv16);
}

#[test]
fn hevc_p210_round_trip_preserves_full_height_chroma() {
    run_422_round_trip(VideoCodec::Hevc, PixelFormat::P210);
}
