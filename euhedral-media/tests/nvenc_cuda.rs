//! Live GPU integration tests for `NvencEncoder` and `NvencBitstreamLocker` (`feature = "nvenc"`).
//!
//! When CUDA or `libnvidia-encode` / `nvEncodeAPI64.dll` is unavailable and neither
//! `EUHEDRAL_DEVICE_REQUIRED` nor `EUHEDRAL_NVENC_REQUIRED` is set, tests print a skip line and
//! return cleanly. When either variable is set (as under `bazel test --config=gpu`), any skip
//! panics so GPU CI fails closed.

#![cfg(feature = "nvenc")]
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
#[cfg(feature = "nvdec")]
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::generics::LatticeSource;
use euhedral_core::impls::DefaultExecutor;
use euhedral_gpu::cuda::{CudaGpu, CudaQueue};
use euhedral_gpu::{StreamOptions, open_shared_lanes};
use euhedral_graph::{LaneId, LanePool, Timeline};
use euhedral_media::nvenc::{NvencConfig, NvencEncoder, NvencSurfaceRegistration};
use euhedral_media::{
    AccessUnit, ColorInfo, CompletionClock, CompletionClockConfig, EncodeConfig, EncodeInput,
    EncodeMeta, EncodePreset, EncodeSession, EncodeStatus, EncodeTuning, KeyFrameLockRunner,
    LockOutcome, MediaBuf, MediaBufPool, MediaError, MultiPassMode, PixelFormat, RateControl,
    Rational, SplitFrameMode, SurfaceLayout, Timestamp, VideoCodec, VideoEncoder,
};

#[cfg(feature = "nvdec")]
use euhedral_gpu::{Lane, LaneEnqueue};
#[cfg(feature = "nvdec")]
use euhedral_graph::{Clock, Marker};
#[cfg(feature = "nvdec")]
use euhedral_media::bitstream::{BitReader, unescape_rbsp};
#[cfg(feature = "nvdec")]
use euhedral_media::nvdec::{CudaSurfaceMemoryMode, CudaSurfacePool, NvdecConfig, NvdecDecoder};
#[cfg(feature = "nvdec")]
use euhedral_media::{
    DecodeOutput, DecodeSession, EncodedPacket, SurfaceMemory, SurfacePool, SurfacePoolSpec,
    VideoFormat,
};

const HANG_GUARD: Duration = Duration::from_secs(10);

fn skip(reason: impl Display) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none()
            && std::env::var_os("EUHEDRAL_NVENC_REQUIRED").is_none(),
        "EUHEDRAL_DEVICE_REQUIRED or EUHEDRAL_NVENC_REQUIRED is set and the test would have skipped: {reason}"
    );
}

#[cfg(feature = "nvdec")]
fn skip_nvdec(reason: impl Display) {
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

fn solid_nv12_frame(width: u32, height: u32, y_val: u8, u_val: u8, v_val: u8) -> Vec<u8> {
    let y_bytes = (width * height) as usize;
    let uv_bytes = (width * height / 2) as usize;
    let mut buf = vec![y_val; y_bytes + uv_bytes];
    for chunk in buf[y_bytes..].as_chunks_mut::<2>().0 {
        chunk[0] = u_val;
        chunk[1] = v_val;
    }
    buf
}

const TEST_WIDTH: u32 = 256;
const TEST_HEIGHT: u32 = 128;

fn encode_config_test(codec: VideoCodec, buffers: usize) -> EncodeConfig {
    EncodeConfig {
        codec,
        width: TEST_WIDTH,
        height: TEST_HEIGHT,
        pixel_format: PixelFormat::Nv12,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::Cbr {
            bitrate_kbps: 2_000,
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

/// Pumps pending locks through `runner` and collects finished `AccessUnit`s via `on_lock_done`.
fn drain_session_locks(
    session: &mut EncodeSession<NvencEncoder>,
    runner: &Arc<KeyFrameLockRunner>,
    inbox: &Arc<Mutex<VecDeque<LockOutcome>>>,
    units: &mut Vec<AccessUnit>,
    expected: usize,
) {
    wait_for("NVENC bitstreams and inputs retire", || {
        pump_step(session, runner, inbox, units);
        units.len() >= expected && session.encoder_mut().pending_input_count() == 0
    });
}

#[test]
fn nvenc_h264_host_input_session_key_frame_runner_reconfigure_and_flush() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-h264", StreamOptions::default())])
        .expect("open shared CUDA lane");

    let encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let (lattice, runner) = start_lock_lattice("nvenc-h264-test", 0xA1B2_C3D4);
    let buf_pool = Arc::new(MediaBufPool::new(8, 16 * 1024).expect("buf pool"));
    let mut session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());

    let cfg = encode_config_test(VideoCodec::H264, 4);
    let headers = session
        .configure(&cfg)
        .expect("configure H.264 256x128 NV12")
        .to_vec();
    assert!(
        !headers.is_empty(),
        "H.264 sequence headers must be non-empty"
    );
    assert!(
        has_annex_b_start_code(&headers),
        "H.264 sequence headers must contain Annex-B start codes"
    );

    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    let y_values = [200u8, 160u8, 100u8];
    let mut units = Vec::with_capacity(y_values.len());
    for (idx, &y) in y_values.iter().enumerate() {
        let input = EncodeInput::Host {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            stride: TEST_WIDTH,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, y, 128, 128)),
        };
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: Timestamp((idx as i64 + 1) * 1000),
            force_idr: idx == 0,
        };
        let mut pending = Some(input);
        wait_for("submit H.264 host frame", || {
            let inp = pending.take().expect("pending host input");
            match session.submit(inp, meta, Instant::now()) {
                Ok(status) => {
                    assert_eq!(status, EncodeStatus::Queued);
                    true
                }
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    pump_step(&mut session, &runner, &inbox, &mut units);
                    false
                }
                Err((_, err)) => panic!("submit H.264 host frame: {err}"),
            }
        });
    }

    drain_session_locks(&mut session, &runner, &inbox, &mut units, 3);
    assert_eq!(units.len(), 3);
    assert!(units[0].key, "first frame must be marked key/IDR");
    assert!(!units[1].key, "second frame must be P frame");
    assert!(!units[2].key, "third frame must be P frame");
    for (idx, au) in units.iter().enumerate() {
        assert_eq!(au.pts, Timestamp((idx as i64 + 1) * 1000));
        assert!(
            !au.data.is_empty(),
            "encoded frame {idx} must have non-empty payload"
        );
        assert!(
            has_annex_b_start_code(au.data.as_slice()),
            "encoded H.264 frame {idx} must carry Annex-B start code"
        );
    }
    assert_eq!(session.free_buffer_count(), 4);

    // Dynamic bitrate reconfiguration.
    session
        .reconfigure_bitrate(RateControl::Cbr {
            bitrate_kbps: 4_000,
        })
        .expect("reconfigure CBR bitrate");

    // Flush and encode another IDR cleanly.
    session.flush().expect("flush");
    let post_flush_input = EncodeInput::Host {
        width: TEST_WIDTH,
        height: TEST_HEIGHT,
        stride: TEST_WIDTH,
        pixel_format: PixelFormat::Nv12,
        data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, 80, 128, 128)),
    };
    let status = session
        .submit(
            post_flush_input,
            EncodeMeta {
                tag: 99,
                pts: Timestamp(99_000),
                force_idr: true,
            },
            Instant::now(),
        )
        .expect("submit after reconfigure and flush");
    assert_eq!(status, EncodeStatus::Queued);

    let mut post_units = Vec::with_capacity(1);
    drain_session_locks(&mut session, &runner, &inbox, &mut post_units, 1);
    assert_eq!(post_units.len(), 1);
    assert!(post_units[0].key);
    assert!(has_annex_b_start_code(post_units[0].data.as_slice()));

    // Verify NVENC driver call counters (counts and reset only; never wall-clock latency bounds).
    let stats = *session.encoder_mut().driver_stats();
    assert!(
        stats.encode.count >= 4,
        "expected encode calls recorded, got {}",
        stats.encode.count
    );
    assert!(
        stats.map_input.count >= 4,
        "expected map_input calls recorded, got {}",
        stats.map_input.count
    );
    assert!(
        stats.unmap_input.count >= 4,
        "expected unmap_input calls recorded, got {}",
        stats.unmap_input.count
    );
    assert!(
        stats.lock_bitstream.count >= 4,
        "expected lock_bitstream calls recorded, got {}",
        stats.lock_bitstream.count
    );
    assert!(
        stats.unlock_bitstream.count >= 4,
        "expected unlock_bitstream calls recorded, got {}",
        stats.unlock_bitstream.count
    );
    assert_eq!(
        stats.reconfigure.count, 1,
        "expected exactly 1 reconfigure call recorded"
    );
    let taken = session.encoder_mut().take_driver_stats();
    assert_eq!(taken, stats);
    assert!(
        session.encoder_mut().driver_stats().is_empty(),
        "take_driver_stats must zero all counters"
    );

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(session);
}

#[test]
fn nvenc_refusal_contract_and_staged_configure_preserve_working_session() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-refusal", StreamOptions::default())])
        .expect("open shared CUDA lane");

    let mut encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    // Unconfigured submit returns input untouched.
    let sentinel = vec![0x5Au8; 64];
    let (returned, err) = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(sentinel.clone()),
            },
            EncodeMeta {
                tag: 1,
                pts: Timestamp(1),
                force_idr: true,
            },
            0,
        )
        .expect_err("unconfigured submit must fail");
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    match returned {
        EncodeInput::Host { data, .. } => assert_eq!(data.as_slice(), sentinel.as_slice()),
        other => panic!("expected Host input untouched, got {other:?}"),
    }

    // Configure a working H.264 256x128 NV12 session.
    let good_cfg = encode_config_test(VideoCodec::H264, 2);
    let headers = encoder.configure(&good_cfg).expect("initial configure");
    assert!(!headers.is_empty());

    // Invalid host stride (< width) returns input untouched.
    let short_payload = vec![0xA5u8; 32];
    let (returned, err) = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: 32,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(short_payload.clone()),
            },
            EncodeMeta {
                tag: 2,
                pts: Timestamp(2),
                force_idr: false,
            },
            0,
        )
        .expect_err("stride < width must fail");
    assert!(matches!(err, MediaError::Layout(_)));
    match returned {
        EncodeInput::Host { stride, data, .. } => {
            assert_eq!(stride, 32);
            assert_eq!(data.as_slice(), short_payload.as_slice());
        }
        other => panic!("expected Host input untouched, got {other:?}"),
    }

    // Truncated host buffer returns input untouched.
    let truncated = vec![0x3Cu8; 100];
    let (returned, err) = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(truncated.clone()),
            },
            EncodeMeta {
                tag: 3,
                pts: Timestamp(3),
                force_idr: false,
            },
            0,
        )
        .expect_err("truncated buffer must fail");
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    match returned {
        EncodeInput::Host { data, .. } => assert_eq!(data.as_slice(), truncated.as_slice()),
        other => panic!("expected Host input untouched, got {other:?}"),
    }

    // Unregistered surface slot returns input untouched.
    let (returned, err) = encoder
        .submit(
            EncodeInput::RegisteredSurface {
                slot: 7,
                wait_marker: None,
            },
            EncodeMeta {
                tag: 4,
                pts: Timestamp(4),
                force_idr: false,
            },
            0,
        )
        .expect_err("unregistered slot must fail");
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    assert!(matches!(
        returned,
        EncodeInput::RegisteredSurface { slot: 7, .. }
    ));

    // Failed configure (VP9, 10-bit H.264, B-frames over the cap, odd NV12 dimensions) preserves prior session.
    let bad_vp9 = encode_config_test(VideoCodec::Vp9, 2);
    assert!(matches!(
        encoder.configure(&bad_vp9),
        Err(MediaError::Unsupported(_))
    ));

    let bad_10bit_h264 = EncodeConfig {
        pixel_format: PixelFormat::P010,
        ..good_cfg.clone()
    };
    assert!(matches!(
        encoder.configure(&bad_10bit_h264),
        Err(MediaError::Unsupported(_))
    ));

    let bad_bframes = EncodeConfig {
        b_frames: 31,
        bitstream_buffers: 40,
        ..good_cfg.clone()
    };
    assert!(matches!(
        encoder.configure(&bad_bframes),
        Err(MediaError::Unsupported(_))
    ));

    let bad_odd = EncodeConfig {
        width: 255,
        height: 127,
        ..good_cfg.clone()
    };
    assert!(matches!(
        encoder.configure(&bad_odd),
        Err(MediaError::InvalidConfig(_))
    ));

    // Duplicate registration slot or duplicate device_ptr refuses without disturbing existing state.
    let layout =
        SurfaceLayout::with_pitch(TEST_WIDTH, TEST_HEIGHT, PixelFormat::Nv12, 512).expect("layout");
    assert!(matches!(
        encoder.register_surfaces(&[
            NvencSurfaceRegistration {
                slot: 0,
                device_ptr: 0x1000,
                layout,
            },
            NvencSurfaceRegistration {
                slot: 0,
                device_ptr: 0x2000,
                layout,
            },
        ]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        encoder.register_surfaces(&[
            NvencSurfaceRegistration {
                slot: 0,
                device_ptr: 0x1000,
                layout,
            },
            NvencSurfaceRegistration {
                slot: 1,
                device_ptr: 0x1000,
                layout,
            },
        ]),
        Err(MediaError::InvalidConfig(_))
    ));

    assert_eq!(encoder.configured(), Some(&good_cfg));
    assert_eq!(encoder.bitstream_buffer_count(), 2);

    // Prior working session must still encode and lock cleanly.
    let status = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, 180, 128, 128)),
            },
            EncodeMeta {
                tag: 5,
                pts: Timestamp(5000),
                force_idr: true,
            },
            0,
        )
        .expect("prior working session must still submit");
    assert_eq!(status, EncodeStatus::Queued);

    let mut out = Vec::new();
    let _wait = encoder
        .locker()
        .lock_bitstream(0, &mut out)
        .expect("prior working session must still lock bitstream");
    assert!(has_annex_b_start_code(&out));

    // HighQuality tuning clears preset lookahead/B-frame reorder so 1:1 submit/lock produces
    // `EncodeStatus::Queued` immediately without `NV_ENC_ERR_NEED_MORE_INPUT`.
    let hq_cfg = EncodeConfig {
        tuning: EncodeTuning::HighQuality,
        preset: EncodePreset::P7,
        ..good_cfg
    };
    encoder
        .configure(&hq_cfg)
        .expect("configure HighQuality P7");
    let status = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, 140, 128, 128)),
            },
            EncodeMeta {
                tag: 6,
                pts: Timestamp(6000),
                force_idr: true,
            },
            0,
        )
        .expect("HighQuality P7 submit must succeed without lookahead stall");
    assert_eq!(status, EncodeStatus::Queued);
    let _wait = encoder
        .locker()
        .lock_bitstream(0, &mut out)
        .expect("HighQuality P7 lock must succeed");
    assert!(has_annex_b_start_code(&out));
}

fn open_test_nvenc(gpu: &Arc<CudaGpu>, lanes: &Arc<LanePool<CudaQueue>>) -> Option<NvencEncoder> {
    match NvencEncoder::new(
        Arc::clone(gpu),
        Arc::clone(lanes),
        LaneId(0),
        NvencConfig {
            host_staging_slots: 3,
            ..NvencConfig::default()
        },
    ) {
        Ok(encoder) => Some(encoder),
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            None
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    }
}

fn immediate_host_input() -> EncodeInput {
    EncodeInput::Host {
        width: TEST_WIDTH,
        height: TEST_HEIGHT,
        stride: TEST_WIDTH,
        pixel_format: PixelFormat::Nv12,
        data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, 150, 128, 128)),
    }
}

fn submit_immediate_input(encoder: &mut NvencEncoder, buffer: usize, tag: u64) {
    let status = encoder
        .submit(
            immediate_host_input(),
            EncodeMeta {
                tag,
                pts: Timestamp(42_000),
                force_idr: buffer == 0,
            },
            buffer,
        )
        .expect("submit immediate input");
    assert_eq!(status, EncodeStatus::Queued);
}

#[test]
fn immediate_inputs_retire_only_after_their_own_bitstream_is_locked() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-lock", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    for buffer in 0..2 {
        submit_immediate_input(&mut encoder, buffer, buffer as u64);
    }
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let marker = lane.issued();
    wait_for("CUDA markers retired before NVENC bitstream locks", || {
        lane.completed() == marker
    });
    let mut consumed = Vec::new();
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 0);

    let locker = encoder.locker();
    for buffer in 0..2 {
        locker
            .lock_bitstream(buffer, &mut Vec::new())
            .expect("lock immediate bitstream");
        assert_eq!(encoder.poll_input_consumed(&mut consumed), 1);
        assert_eq!(consumed[buffer].0, buffer as u64);
        assert_eq!(encoder.driver_stats().unmap_input.count, buffer as u64 + 1);
    }
}

#[test]
fn refused_picture_keeps_its_mapping_after_a_failed_unmap() {
    let Some(gpu) = open_gpu() else { return };
    let lanes =
        open_shared_lanes(&gpu, &[("nvenc-refused-map", StreamOptions::default())]).unwrap();
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    let meta = EncodeMeta {
        tag: 31,
        pts: Timestamp(123),
        force_idr: true,
    };
    NvencEncoder::fail_next_encode_for_tests();
    NvencEncoder::fail_unmap_after_for_tests(0);
    let (input, refusal) = encoder.submit(immediate_host_input(), meta, 0).unwrap_err();
    let message = refusal.to_string();
    assert!(message.contains("nvEncEncodePicture"), "{message}");
    assert!(message.contains("nvEncUnmapInputResource"), "{message}");
    assert_eq!(encoder.pending_input_count(), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 0);

    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    wait_for("refused picture's staging copy completes", || {
        lane.completed() == issued
    });
    let mut consumed = Vec::new();
    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 0);
    assert!(consumed.is_empty());
    assert_eq!(encoder.pending_input_count(), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);

    assert_eq!(
        encoder.submit(input, meta, 0).unwrap(),
        EncodeStatus::Queued
    );
    let mut bitstream = Vec::new();
    encoder.locker().lock_bitstream(0, &mut bitstream).unwrap();
    assert!(has_annex_b_start_code(&bitstream));
    let issued = lane.issued();
    wait_for("retried picture's staging marker completes", || {
        lane.completed() == issued
    });
    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 1);
    assert_eq!(consumed[0].0, 31);
    assert_eq!(encoder.driver_stats().unmap_input.count, 2);
}

#[test]
fn device_loss_reports_only_inputs_cleaned_before_the_failure() {
    let Some(gpu) = open_gpu() else { return };
    let lanes =
        open_shared_lanes(&gpu, &[("nvenc-device-loss", StreamOptions::default())]).unwrap();
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    for buffer in 0..2 {
        submit_immediate_input(&mut encoder, buffer, buffer as u64);
    }
    let locker = encoder.locker();
    for buffer in 0..2 {
        locker.lock_bitstream(buffer, &mut Vec::new()).unwrap();
    }
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    wait_for("input markers retire before simulated device loss", || {
        lane.completed() == issued
    });

    NvencEncoder::lose_device_on_unmap_after_for_tests(1);
    let mut consumed = Vec::new();
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::DeviceLost(_))
    ));
    assert_eq!(consumed.len(), 1);
    assert_eq!(consumed[0].0, 0);
    assert_eq!(encoder.pending_input_count(), 1);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::DeviceLost(_))
    ));
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 0);
    assert_eq!(consumed.len(), 1);
    assert_eq!(encoder.pending_input_count(), 1);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);

    NvencEncoder::clear_simulated_device_loss_for_tests();
    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 1);
    assert_eq!(consumed[1].0, 1);
}

#[test]
fn staging_marker_query_loss_stops_polling_and_host_submission() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-query-loss", StreamOptions::default())]).unwrap();
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    submit_immediate_input(&mut encoder, 0, 31);
    let meta = EncodeMeta {
        tag: 32,
        pts: Timestamp(200),
        force_idr: false,
    };
    NvencEncoder::fail_next_encode_for_tests();
    let (input, err) = encoder.submit(immediate_host_input(), meta, 1).unwrap_err();
    assert!(matches!(
        err,
        MediaError::Driver {
            call: "nvEncEncodePicture",
            ..
        }
    ));
    let maps = encoder.driver_stats().map_input.count;
    let unmaps = encoder.driver_stats().unmap_input.count;
    let mut consumed = Vec::new();

    NvencEncoder::lose_device_on_staging_query_after_for_tests(0);
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::DeviceLost(_))
    ));
    assert!(consumed.is_empty());
    assert_eq!(encoder.pending_input_count(), 1);
    NvencEncoder::clear_simulated_device_loss_for_tests();

    NvencEncoder::lose_device_on_staging_query_after_for_tests(0);
    assert!(matches!(
        encoder.submit(input, meta, 1),
        Err((_, MediaError::DeviceLost(_)))
    ));
    assert_eq!(encoder.driver_stats().map_input.count, maps);
    assert_eq!(encoder.driver_stats().unmap_input.count, unmaps);
    NvencEncoder::clear_simulated_device_loss_for_tests();

    encoder.locker().lock_bitstream(0, &mut Vec::new()).unwrap();
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    wait_for("both staging markers become ready", || {
        lane.completed() == issued
    });
    NvencEncoder::lose_device_on_staging_query_after_for_tests(1);
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::DeviceLost(_))
    ));
    assert_eq!(consumed.len(), 1);
    assert_eq!(consumed[0].0, 31);
    assert_eq!(encoder.pending_input_count(), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, unmaps + 1);
    NvencEncoder::clear_simulated_device_loss_for_tests();

    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 0);
    assert_eq!(consumed.len(), 1);
}

#[cfg(feature = "nvdec")]
#[test]
fn a_refused_registered_surface_stays_registered_until_failed_unmap_retries() {
    let Some(gpu) = open_gpu() else { return };
    let lanes =
        open_shared_lanes(&gpu, &[("nvenc-refused-surface", StreamOptions::default())]).unwrap();
    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 1,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .unwrap();
    let surface = pool.try_acquire().unwrap();
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    encoder.register_cuda_surface_pool(&pool).unwrap();
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let marker = upload_solid_nv12_to_surface(&lanes.queues, lane, &surface, 150, 128, 128);
    let meta = EncodeMeta {
        tag: 50,
        pts: Timestamp(123),
        force_idr: true,
    };

    NvencEncoder::fail_next_encode_for_tests();
    NvencEncoder::fail_unmap_after_for_tests(0);
    let (returned, err) = encoder
        .submit(
            EncodeInput::RegisteredSurface {
                slot: surface.slot,
                wait_marker: Some(marker),
            },
            meta,
            0,
        )
        .unwrap_err();
    assert!(err.to_string().contains("nvEncEncodePicture"));
    assert!(matches!(
        err,
        MediaError::Driver {
            call: "nvEncUnmapInputResource",
            ..
        }
    ));
    assert!(matches!(
        encoder.register_surfaces(&[]),
        Err(MediaError::Busy)
    ));
    assert_eq!(encoder.registered_surface_count(), 1);

    NvencEncoder::fail_unmap_after_for_tests(0);
    let (returned, retry_err) = encoder.submit(returned, meta, 0).unwrap_err();
    assert!(matches!(
        retry_err,
        MediaError::Driver {
            call: "nvEncUnmapInputResource",
            ..
        }
    ));
    assert_eq!(encoder.driver_stats().map_input.count, 1);
    let mut consumed = Vec::new();
    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 0);
    assert!(consumed.is_empty());

    assert_eq!(
        encoder.submit(returned, meta, 0).unwrap(),
        EncodeStatus::Queued
    );
    encoder.locker().lock_bitstream(0, &mut Vec::new()).unwrap();
    wait_for("retried registered surface is consumed", || {
        encoder.try_poll_input_consumed(&mut consumed).unwrap() == 1
    });
    assert_eq!(consumed[0].0, 50);
    encoder
        .register_surfaces(&[])
        .expect("unregister released surface");
    assert_eq!(encoder.registered_surface_count(), 0);
}

#[test]
fn host_copy_without_a_marker_requires_reset_before_reusing_staging() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-copy-error", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    let meta = EncodeMeta {
        tag: 21,
        pts: Timestamp(123),
        force_idr: true,
    };
    NvencEncoder::fail_next_encode_for_tests();
    CudaQueue::fail_next_marker_record_for_tests();
    let (returned, refusal) = encoder.submit(immediate_host_input(), meta, 0).unwrap_err();
    assert!(matches!(
        refusal,
        MediaError::Gpu(euhedral_gpu::GpuError::Call {
            call: "cuEventRecord",
            ..
        })
    ));
    assert_eq!(encoder.pending_input_count(), 0);
    let (_, repeated) = encoder.submit(returned, meta, 0).unwrap_err();
    assert_eq!(repeated, refusal);

    encoder
        .flush()
        .expect("synchronize the unmarked staging copy");
    submit_immediate_input(&mut encoder, 0, 22);
    let mut bitstream = Vec::new();
    encoder
        .locker()
        .lock_bitstream(0, &mut bitstream)
        .expect("encode after staging reset");
    assert!(has_annex_b_start_code(&bitstream));
}

#[test]
fn accepted_input_stays_mapped_until_lock_when_marker_recording_fails() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-marker", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    CudaQueue::fail_next_marker_record_for_tests();
    submit_immediate_input(&mut encoder, 0, 19);
    assert_eq!(lane.issued(), issued);
    let mut consumed = Vec::new();
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 0);

    let locker = encoder.locker();
    let mut bitstream = Vec::new();
    locker
        .lock_bitstream(0, &mut bitstream)
        .expect("lock the accepted picture");
    assert!(has_annex_b_start_code(&bitstream));
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 1);
    assert_eq!(consumed[0].0, 19);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);
}

fn verify_input_cleanup_retries(b_frames: u8) {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-cleanup", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    let config = EncodeConfig {
        b_frames,
        ..encode_config_test(VideoCodec::H264, 4)
    };
    match encoder.configure(&config) {
        Ok(_) => {}
        Err(MediaError::Unsupported(reason)) if b_frames > 0 => {
            skip(format_args!("B-frames unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("configure for cleanup test: {err}"),
    }
    let pts = Timestamp(123);
    encoder
        .submit(
            immediate_host_input(),
            EncodeMeta {
                tag: 23,
                pts,
                force_idr: true,
            },
            0,
        )
        .expect("accept input for cleanup test");
    encoder.drain().expect("drain before locking");
    let mut bitstream = Vec::new();
    encoder
        .locker()
        .lock_bitstream(0, &mut bitstream)
        .expect("lock completed input");
    if b_frames > 0 {
        encoder.frame_locked(pts);
    }
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    wait_for("cleanup input marker completes", || {
        lane.completed() == issued
    });

    let mut consumed = Vec::new();
    CudaQueue::fail_next_submit_entry_for_tests();
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::Gpu(euhedral_gpu::GpuError::Call {
            call: "cuCtxPushCurrent",
            ..
        }))
    ));
    assert!(consumed.is_empty());
    assert_eq!(encoder.pending_input_count(), 1);

    NvencEncoder::fail_unmap_after_for_tests(0);
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::Driver {
            call: "nvEncUnmapInputResource",
            ..
        })
    ));
    assert!(consumed.is_empty());
    assert_eq!(encoder.pending_input_count(), 1);
    assert_eq!(encoder.driver_stats().unmap_input.count, 0);

    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 1);
    assert_eq!(consumed[0].0, 23);
    assert_eq!(encoder.try_poll_input_consumed(&mut consumed).unwrap(), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);
}

#[test]
fn immediate_input_remains_owned_until_failed_cleanup_retries() {
    verify_input_cleanup_retries(0);
}

#[test]
fn reordered_input_remains_owned_until_failed_cleanup_retries() {
    verify_input_cleanup_retries(2);
}

#[test]
fn cleanup_error_preserves_consumption_reported_before_the_failure() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-partial", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    for buffer in 0..2 {
        submit_immediate_input(&mut encoder, buffer, buffer as u64);
    }
    let locker = encoder.locker();
    for buffer in 0..2 {
        locker
            .lock_bitstream(buffer, &mut Vec::new())
            .expect("lock accepted frame");
    }
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    let issued = lane.issued();
    wait_for("both input markers complete", || lane.completed() == issued);

    NvencEncoder::fail_unmap_after_for_tests(1);
    let mut consumed = Vec::new();
    assert!(matches!(
        encoder.try_poll_input_consumed(&mut consumed),
        Err(MediaError::Driver {
            call: "nvEncUnmapInputResource",
            ..
        })
    ));
    assert_eq!(consumed.len(), 1);
    assert_eq!(consumed[0].0, 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);

    assert_eq!(encoder.poll_input_consumed(&mut consumed), 1);
    assert_eq!(consumed.len(), 2);
    assert_eq!(consumed[1].0, 1);
    assert_eq!(encoder.driver_stats().unmap_input.count, 2);
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 0);
}

#[test]
fn failed_flush_cleanup_can_retry_without_releasing_its_input_twice() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-flush", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    submit_immediate_input(&mut encoder, 0, 28);

    NvencEncoder::fail_unmap_after_for_tests(0);
    assert!(matches!(
        encoder.flush(),
        Err(MediaError::Driver {
            call: "nvEncUnmapInputResource",
            ..
        })
    ));
    assert_eq!(encoder.pending_input_count(), 1);
    assert_eq!(encoder.driver_stats().unmap_input.count, 0);
    assert!(matches!(
        encoder.submit(
            immediate_host_input(),
            EncodeMeta {
                tag: 29,
                pts: Timestamp(42_000),
                force_idr: false
            },
            1,
        ),
        Err((_, MediaError::EndOfStream))
    ));

    encoder.flush().expect("retry cleanup after confirmed EOS");
    assert_eq!(encoder.pending_input_count(), 0);
    assert_eq!(encoder.driver_stats().unmap_input.count, 1);
}

#[test]
fn second_h264_encoder_stays_usable_after_the_first_is_destroyed() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-sessions", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut first) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    let mut second = open_test_nvenc(&gpu, &lanes.pool).expect("open second H.264 encoder");
    let config = encode_config_test(VideoCodec::H264, 2);
    first
        .configure(&config)
        .expect("configure first H.264 encoder");
    second
        .configure(&config)
        .expect("configure second H.264 encoder");
    drop(first);

    submit_immediate_input(&mut second, 0, 41);
    let mut bitstream = Vec::new();
    second
        .locker()
        .lock_bitstream(0, &mut bitstream)
        .expect("lock on second H.264 encoder");
    assert!(has_annex_b_start_code(&bitstream));
}

#[test]
fn nvenc_mid_flight_drop_and_worker_lifetime_safety() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-drop", StreamOptions::default())])
        .expect("open shared CUDA lane");

    let mut encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let cfg = encode_config_test(VideoCodec::H264, 2);
    encoder.configure(&cfg).expect("configure");
    let locker = encoder.locker();

    // Submit a frame and immediately drop `NvencEncoder` BEFORE locking the bitstream.
    // Because `NvencBitstreamLocker` holds `Arc<NvencSessionInner>`, the session and bitstream
    // buffer must remain valid until the locker finishes and drops!
    let status = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH,
                pixel_format: PixelFormat::Nv12,
                data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, 150, 128, 128)),
            },
            EncodeMeta {
                tag: 42,
                pts: Timestamp(42_000),
                force_idr: true,
            },
            0,
        )
        .expect("submit before drop");
    assert_eq!(status, EncodeStatus::Queued);

    drop(encoder);

    let mut bytes = Vec::new();
    let _wait = locker
        .lock_bitstream(0, &mut bytes)
        .expect("in-flight locker must still complete after NvencEncoder dropped");
    assert!(has_annex_b_start_code(&bytes));
    drop(locker);
}

#[cfg(feature = "nvdec")]
fn upload_solid_nv12_to_surface(
    lanes: &Arc<LanePool>,
    lane: &Arc<euhedral_gpu::cuda::CudaQueue>,
    surface: &euhedral_media::VideoSurface,
    y_val: u8,
    u_val: u8,
    v_val: u8,
) -> Marker {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let uv_plane = surface.layout.pitched.plane(1).expect("UV plane");
    let y_pitch = y_plane.pitch() as usize;
    let y_rows = y_plane.rows() as usize;
    let uv_pitch = uv_plane.pitch() as usize;
    let uv_rows = uv_plane.rows() as usize;

    let y_host = vec![y_val; y_pitch * y_rows];
    let mut uv_host = vec![0u8; uv_pitch * uv_rows];
    for row in 0..uv_rows {
        let row_slice =
            &mut uv_host[row * uv_pitch..row * uv_pitch + uv_plane.row_bytes() as usize];
        for pair in row_slice.as_chunks_mut::<2>().0 {
            pair[0] = u_val;
            pair[1] = v_val;
        }
    }

    let ((), marker) = lane
        .submit_marked_after(&[], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `y_host` and `uv_host` stay alive until `marker` retires below.
            unsafe {
                q.copy_to_device(base + y_plane.offset(), y_host.as_ptr(), y_host.len())?;
                q.copy_to_device(base + uv_plane.offset(), uv_host.as_ptr(), uv_host.len())?;
            }
            Ok(())
        })
        .expect("enqueue NV12 upload");

    wait_for("NV12 surface upload marker", || lanes.reached(marker));
    marker
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_hevc_and_av1_registered_cuda_surface_pool_with_cross_lane_marker() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("nvenc-upload", StreamOptions::default()),
            ("nvenc-encode", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let upload_lane = lanes.pool.lane(LaneId(0)).expect("upload lane").clone();

    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate CUDA surface pool");

    for codec in [VideoCodec::Hevc, VideoCodec::Av1] {
        let mut encoder = match NvencEncoder::new(
            Arc::clone(&gpu),
            Arc::clone(&lanes.pool),
            LaneId(1),
            NvencConfig {
                host_staging_slots: 0,
                ..NvencConfig::default()
            },
        ) {
            Ok(enc) => enc,
            Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
                skip(format_args!("NVENC unavailable: {reason}"));
                return;
            }
            Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
        };

        let cfg = EncodeConfig {
            codec,
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            preset: EncodePreset::P4,
            tuning: EncodeTuning::LowLatency,
            rate_control: RateControl::Vbr {
                average_kbps: 2_000,
                max_kbps: 4_000,
                target_quality: 24,
                max_qp: 40,
            },
            vbv_seconds: 0.25,
            gop_length: 30,
            b_frames: 0,
            repeat_headers_on_idr: true,
            split_frame: SplitFrameMode::Disabled,
            multipass: MultiPassMode::Disabled,
            bitstream_buffers: 2,
            lookahead_depth: 0,
            extra_output_delay: 0,
            intra_refresh: None,
        };
        let headers = encoder
            .configure(&cfg)
            .unwrap_or_else(|e| panic!("configure {codec:?}: {e}"));
        assert!(
            !headers.is_empty(),
            "{codec:?} sequence headers must be non-empty"
        );

        encoder
            .register_cuda_surface_pool(&pool)
            .expect("register CudaSurfacePool");
        assert_eq!(encoder.registered_surface_count(), 2);

        let surface = pool.try_acquire().expect("acquire surface");
        let upload_marker =
            upload_solid_nv12_to_surface(&lanes.queues, &upload_lane, &surface, 180, 128, 128);

        let status = encoder
            .submit(
                EncodeInput::RegisteredSurface {
                    slot: surface.slot,
                    wait_marker: Some(upload_marker),
                },
                EncodeMeta {
                    tag: 1,
                    pts: Timestamp(1000),
                    force_idr: true,
                },
                0,
            )
            .unwrap_or_else(|(_, e)| panic!("submit {codec:?} registered surface: {e}"));
        assert_eq!(status, EncodeStatus::Queued);

        let mut bitstream = Vec::new();
        let _wait = encoder
            .locker()
            .lock_bitstream(0, &mut bitstream)
            .unwrap_or_else(|e| panic!("lock {codec:?} bitstream: {e}"));
        assert!(
            !bitstream.is_empty(),
            "{codec:?} encoded bitstream must be non-empty"
        );
        if codec == VideoCodec::Hevc {
            assert!(
                has_annex_b_start_code(&bitstream),
                "HEVC bitstream must carry Annex-B start codes"
            );
        }

        let mut consumed = Vec::new();
        wait_for("input consumed marker", || {
            encoder.poll_input_consumed(&mut consumed);
            !consumed.is_empty()
        });
        assert_eq!(consumed[0].0, 1);

        drop(surface);
    }
}

#[cfg(feature = "nvdec")]
fn read_luma_average(
    lanes: &Arc<LanePool>,
    lane: &Arc<euhedral_gpu::cuda::CudaQueue>,
    surface: &euhedral_media::VideoSurface,
    ready: Marker,
) -> f64 {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let pitch = y_plane.pitch() as usize;
    let row_bytes = y_plane.row_bytes() as usize;
    let rows = y_plane.rows() as usize;
    let mut host = vec![0u8; pitch * rows];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base + offset` covers
            // `pitch * rows` bytes of the decoded surface.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base + y_plane.offset(), host.len())
            }
        })
        .expect("enqueue Y-plane readback");
    wait_for("Y-plane readback marker", || lanes.reached(copied));

    let mut sum: u64 = 0;
    let mut count: u64 = 0;
    for row in 0..rows {
        let slice = &host[row * pitch..row * pitch + row_bytes];
        for &px in slice {
            sum += u64::from(px);
            count += 1;
        }
    }
    sum as f64 / count as f64
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_to_nvdec_live_gpu_round_trip_preserves_luma_values() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("rt-nvenc", StreamOptions::default()),
            ("rt-nvdec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();

    let encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 4,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate decode surface pool");

    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(1),
        Arc::clone(&dec_pool),
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip_nvdec(format_args!("NVDEC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    let (lattice, runner) = start_lock_lattice("nvenc-nvdec-rt", 0xCAFE_BABE);
    let buf_pool = Arc::new(MediaBufPool::new(8, 32 * 1024).expect("buf pool"));
    let mut enc_session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());

    let enc_cfg = EncodeConfig {
        codec: VideoCodec::H264,
        width: TEST_WIDTH,
        height: TEST_HEIGHT,
        pixel_format: PixelFormat::Nv12,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::ConstQp {
            qp_i: 18,
            qp_p: 18,
            qp_b: 18,
        },
        vbv_seconds: 0.0,
        gop_length: 30,
        b_frames: 0,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: 4,
        lookahead_depth: 0,
        extra_output_delay: 0,
        intra_refresh: None,
    };
    let headers = enc_session
        .configure(&enc_cfg)
        .expect("configure H.264 ConstQp")
        .to_vec();
    assert!(has_annex_b_start_code(&headers));

    let expected_y = [200u8, 128u8, 60u8];
    let mut encoded_units = Vec::with_capacity(expected_y.len());
    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    for (idx, &y) in expected_y.iter().enumerate() {
        let input = EncodeInput::Host {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            stride: TEST_WIDTH,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(solid_nv12_frame(TEST_WIDTH, TEST_HEIGHT, y, 128, 128)),
        };
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: Timestamp((idx as i64 + 1) * 1000),
            force_idr: idx == 0,
        };
        let mut pending = Some(input);
        wait_for("submit frame for round-trip", || {
            let inp = pending.take().expect("pending host input");
            match enc_session.submit(inp, meta, Instant::now()) {
                Ok(status) => {
                    assert_eq!(status, EncodeStatus::Queued);
                    true
                }
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    pump_step(&mut enc_session, &runner, &inbox, &mut encoded_units);
                    false
                }
                Err((_, err)) => panic!("submit frame for round-trip: {err}"),
            }
        });
    }

    drain_session_locks(&mut enc_session, &runner, &inbox, &mut encoded_units, 3);
    assert_eq!(encoded_units.len(), 3);

    // Feed encoded Annex-B access units directly into NvdecDecoder + DecodeSession.
    let mut dec_session = DecodeSession::new(decoder, Clock::wall());
    let dec_fmt = VideoFormat {
        codec: VideoCodec::H264,
        width: TEST_WIDTH,
        height: TEST_HEIGHT,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: headers,
    };
    dec_session
        .configure(&dec_fmt)
        .expect("configure NVDEC 256x128 H.264");

    let mut dec_out = Vec::new();
    let mut decoded_avgs = Vec::new();
    for au in encoded_units {
        let pkt = EncodedPacket {
            pts: au.pts,
            dts: au.pts,
            key: au.key,
            data: au.data,
        };
        dec_session
            .feed(pkt, &mut dec_out)
            .expect("feed NVDEC packet");
        let mut got = None;
        wait_for("NVDEC decoded picture", || {
            dec_session.advance(&mut dec_out).expect("advance NVDEC");
            for item in dec_out.drain(..) {
                if let DecodeOutput::Picture(pic) = item {
                    got = Some(pic);
                    return true;
                }
            }
            false
        });
        let pic = got.expect("decoded picture");
        let ready = pic.ready.expect("decode ready marker");
        let avg_y = read_luma_average(&lanes.queues, &dec_lane, &pic.surface, ready);
        decoded_avgs.push((pic.pts, avg_y));
        drop(pic);
    }

    assert_eq!(decoded_avgs.len(), 3);
    for (idx, (&exp_y, &(pts, avg_y))) in expected_y.iter().zip(decoded_avgs.iter()).enumerate() {
        assert_eq!(pts, Timestamp((idx as i64 + 1) * 1000));
        let diff = (avg_y - f64::from(exp_y)).abs();
        assert!(
            diff <= 3.0,
            "round-trip frame {idx}: expected Y ~= {exp_y}, got average {avg_y:.2} (diff {diff:.2})"
        );
    }

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(enc_session);
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_register_overlap_failure_preserves_slots_and_incompatible_configure_clears_stale_descs() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("nvenc-overlap-up", StreamOptions::default()),
            ("nvenc-overlap-enc", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let upload_lane = lanes.pool.lane(LaneId(0)).expect("upload lane").clone();

    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate CUDA surface pool");

    let mut encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(1),
        NvencConfig {
            host_staging_slots: 0,
            ..NvencConfig::default()
        },
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let cfg_256 = encode_config_test(VideoCodec::H264, 2);
    encoder.configure(&cfg_256).expect("configure 256x128");
    encoder
        .register_cuda_surface_pool(&pool)
        .expect("register initial pool");
    assert_eq!(encoder.registered_surface_count(), 2);

    // Overlap slot 0's valid device_ptr with an invalid non-CUDA address so `nvEncRegisterResource`
    // fails mid-batch; prior registrations must remain intact and usable.
    let ptr0 = pool.slot_device_ptr(0).expect("slot 0 ptr");
    let layout0 = pool.slot_layout(0).expect("slot 0 layout");
    let overlap_err = encoder
        .register_surfaces(&[
            NvencSurfaceRegistration {
                slot: 0,
                device_ptr: ptr0,
                layout: layout0,
            },
            NvencSurfaceRegistration {
                slot: 1,
                device_ptr: 0x1000,
                layout: layout0,
            },
        ])
        .expect_err("registering invalid CUDA pointer must fail");
    assert!(
        matches!(
            overlap_err,
            MediaError::Driver { .. } | MediaError::InvalidConfig(_)
        ),
        "expected driver/config error on bogus pointer, got {overlap_err:?}"
    );
    assert_eq!(
        encoder.registered_surface_count(),
        2,
        "failed overlapping register_surfaces must preserve prior registrations"
    );

    let surface = pool.try_acquire().expect("acquire surface");
    let upload_marker =
        upload_solid_nv12_to_surface(&lanes.queues, &upload_lane, &surface, 175, 128, 128);
    let status = encoder
        .submit(
            EncodeInput::RegisteredSurface {
                slot: surface.slot,
                wait_marker: Some(upload_marker),
            },
            EncodeMeta {
                tag: 1,
                pts: Timestamp(1000),
                force_idr: true,
            },
            0,
        )
        .expect("preserved registration must still submit cleanly");
    assert_eq!(status, EncodeStatus::Queued);
    let mut bitstream = Vec::new();
    let _wait = encoder
        .locker()
        .lock_bitstream(0, &mut bitstream)
        .expect("preserved registration must still lock bitstream");
    assert!(has_annex_b_start_code(&bitstream));
    drop(surface);

    // Reconfiguring to an incompatible resolution must clear saved surface_descs so returning to
    // the original resolution later does NOT resurrect stale pointers.
    let cfg_320 = EncodeConfig {
        width: 320,
        height: 192,
        ..cfg_256.clone()
    };
    encoder
        .configure(&cfg_320)
        .expect("configure incompatible 320x192");
    assert_eq!(encoder.registered_surface_count(), 0);

    encoder
        .configure(&cfg_256)
        .expect("reconfigure back to 256x128");
    assert_eq!(
        encoder.registered_surface_count(),
        0,
        "stale surface_descs must not be resurrected after an incompatible configure"
    );
    let (returned, err) = encoder
        .submit(
            EncodeInput::RegisteredSurface {
                slot: 0,
                wait_marker: None,
            },
            EncodeMeta {
                tag: 2,
                pts: Timestamp(2000),
                force_idr: true,
            },
            0,
        )
        .expect_err("stale slot 0 must be refused until re-registered");
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    assert!(matches!(
        returned,
        EncodeInput::RegisteredSurface { slot: 0, .. }
    ));
}

#[test]
fn nvenc_av1_p010_host_input_encodes_one_10bit_frame() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-av1-10bit", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let mut encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let cfg = EncodeConfig {
        pixel_format: PixelFormat::P010,
        ..encode_config_test(VideoCodec::Av1, 2)
    };
    let headers = encoder
        .configure(&cfg)
        .unwrap_or_else(|e| panic!("configure AV1 P010: {e}"));
    assert!(
        !headers.is_empty(),
        "AV1 10-bit sequence headers must be non-empty"
    );

    // P010 stores 10-bit samples in the high bits of little-endian 16-bit words.
    let luma_words = (TEST_WIDTH * TEST_HEIGHT) as usize;
    let chroma_words = luma_words / 2;
    let mut frame = Vec::with_capacity((luma_words + chroma_words) * 2);
    for _ in 0..luma_words {
        frame.extend_from_slice(&(700u16 << 6).to_le_bytes());
    }
    for _ in 0..chroma_words {
        frame.extend_from_slice(&(512u16 << 6).to_le_bytes());
    }
    let status = encoder
        .submit(
            EncodeInput::Host {
                width: TEST_WIDTH,
                height: TEST_HEIGHT,
                stride: TEST_WIDTH * 2,
                pixel_format: PixelFormat::P010,
                data: MediaBuf::from_vec(frame),
            },
            EncodeMeta {
                tag: 1,
                pts: Timestamp(1000),
                force_idr: true,
            },
            0,
        )
        .unwrap_or_else(|(_, e)| panic!("submit AV1 P010 host frame: {e}"));
    assert_eq!(status, EncodeStatus::Queued);

    let mut bitstream = Vec::new();
    let _wait = encoder
        .locker()
        .lock_bitstream(0, &mut bitstream)
        .unwrap_or_else(|e| panic!("lock AV1 10-bit bitstream: {e}"));
    assert!(
        !bitstream.is_empty(),
        "AV1 10-bit bitstream must be non-empty"
    );
}

/// One round of encode-session housekeeping: retire inputs, finish locks, start due locks.
fn pump_step(
    session: &mut EncodeSession<NvencEncoder>,
    runner: &Arc<KeyFrameLockRunner>,
    inbox: &Arc<Mutex<VecDeque<LockOutcome>>>,
    units: &mut Vec<AccessUnit>,
) {
    while let Some(outcome) = inbox.lock().expect("lock").pop_front() {
        let done = session.on_lock_done(outcome);
        units.push(done.result.expect("bitstream lock must succeed"));
    }
    let mut consumed = Vec::new();
    session
        .encoder_mut()
        .try_poll_input_consumed(&mut consumed)
        .expect("retire encoded inputs");
    for &(tag, ts) in &consumed {
        session.mark_input_consumed(tag, ts);
    }
    let sink = Arc::clone(inbox);
    let _ = session.pump_locks(Instant::now(), runner.as_ref(), move |outcome| {
        sink.lock().expect("lock").push_back(outcome);
    });
}

/// Encodes `frames` solid frames (luma rises with the index) through a reordering session,
/// drains the stream, checks every frame came out once and that nothing leaked, then decodes the
/// access units in coded order and checks each decoded picture against the frame its pts names.
#[cfg(feature = "nvdec")]
fn reordering_round_trip(
    codec: VideoCodec,
    b_frames: u8,
    lookahead_depth: u8,
    bitstream_buffers: usize,
    host_staging_slots: usize,
    frames: usize,
) {
    // NVDEC's HEVC minimum frame size is larger than the H.264 test size.
    let (width, height) = if codec == VideoCodec::Hevc {
        (320, 192)
    } else {
        (TEST_WIDTH, TEST_HEIGHT)
    };
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("bf-nvenc", StreamOptions::default()),
            ("bf-nvdec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let dec_lane = lanes.pool.lane(LaneId(1)).expect("decode lane").clone();
    let encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig {
            host_staging_slots,
            ..NvencConfig::default()
        },
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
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
    .expect("allocate decode surface pool");
    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(1),
        Arc::clone(&dec_pool),
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip_nvdec(format_args!("NVDEC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    let (lattice, runner) = start_lock_lattice("nvenc-reorder-rt", 0xB0B0_F00D);
    let buf_pool = Arc::new(MediaBufPool::new(8, 32 * 1024).expect("buf pool"));
    let mut session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());
    let cfg = EncodeConfig {
        codec,
        width,
        height,
        pixel_format: PixelFormat::Nv12,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::HighQuality,
        rate_control: RateControl::ConstQp {
            qp_i: 18,
            qp_p: 18,
            qp_b: 18,
        },
        vbv_seconds: 0.0,
        gop_length: 30,
        b_frames,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers,
        lookahead_depth,
        extra_output_delay: 0,
        intra_refresh: None,
    };
    let headers = session
        .configure(&cfg)
        .expect("configure reordering")
        .to_vec();
    assert!(has_annex_b_start_code(&headers));

    let luma = |idx: usize| 40 + 10 * idx as u8;
    let pts_of = |idx: usize| Timestamp((idx as i64 + 1) * 1000);
    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    let mut units: Vec<AccessUnit> = Vec::with_capacity(frames);
    for idx in 0..frames {
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: pts_of(idx),
            force_idr: idx == 0,
        };
        let mut pending = Some(EncodeInput::Host {
            width,
            height,
            stride: width,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(solid_nv12_frame(width, height, luma(idx), 128, 128)),
        });
        wait_for("submit reordering frame", || {
            let inp = pending.take().expect("pending host input");
            match session.submit(inp, meta, Instant::now()) {
                Ok(_) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    pump_step(&mut session, &runner, &inbox, &mut units);
                    false
                }
                Err((_, err)) => panic!("submit reordering frame: {err}"),
            }
        });
    }

    session
        .drain(Instant::now())
        .expect("drain at end of stream");
    wait_for("every frame to come out after drain", || {
        pump_step(&mut session, &runner, &inbox, &mut units);
        units.len() >= frames
    });
    wait_for("inputs to retire", || {
        pump_step(&mut session, &runner, &inbox, &mut units);
        session.encoder_mut().pending_input_count() == 0
    });

    assert_eq!(units.len(), frames, "every frame exactly once");
    let mut pts: Vec<i64> = units.iter().map(|u| u.pts.0).collect();
    assert!(
        pts.windows(2).any(|w| w[0] > w[1]),
        "B-frames must reorder the output; coded order was {pts:?}"
    );
    pts.sort_unstable();
    let expected: Vec<i64> = (0..frames).map(|i| pts_of(i).0).collect();
    assert_eq!(pts, expected, "the pts set must equal the input set");
    assert!(units[0].key && units.iter().filter(|u| u.key).count() == 1);
    assert_eq!(
        session.free_buffer_count(),
        bitstream_buffers,
        "bitstream buffer leaked"
    );
    assert_eq!(session.retained_buffer_count(), 0);
    assert_eq!(session.pending_lock_count(), 0);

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
        .expect("configure NVDEC");
    let mut dec_out = Vec::new();
    let mut decoded: Vec<(Timestamp, f64)> = Vec::new();
    // These streams show every picture they decode (H.264 and HEVC B-frame streams have no hidden
    // or field pictures), so the count is exactly the accepted packets minus the pictures out.
    let collect = |dec_session: &mut DecodeSession<NvdecDecoder>,
                   dec_out: &mut Vec<DecodeOutput>,
                   decoded: &mut Vec<(Timestamp, f64)>,
                   accepted: usize| {
        dec_session.advance(dec_out).expect("advance NVDEC");
        for item in dec_out.drain(..) {
            if let DecodeOutput::Picture(pic) = item {
                let ready = pic.ready.expect("decode ready marker");
                let avg = read_luma_average(&lanes.queues, &dec_lane, &pic.surface, ready);
                decoded.push((pic.pts, avg));
            }
        }
        assert_eq!(
            dec_session.waits().pending_decodes,
            accepted - decoded.len(),
            "pending decodes after advance"
        );
    };
    let mut accepted = 0;
    // Every packet is fed before the first advance (advancing only when the decoder refuses a
    // packet), so a reordering stream has pictures waiting for their display.
    let mut peak_pending = 0;
    for (idx, au) in units.into_iter().enumerate() {
        let pkt = EncodedPacket {
            pts: au.pts,
            dts: Timestamp(idx as i64),
            key: au.key,
            data: au.data,
        };
        let mut pending = Some(pkt);
        wait_for("NVDEC to accept a packet", || {
            let pkt = pending.take().expect("pending packet");
            match dec_session.feed(pkt, &mut dec_out) {
                Ok(()) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    collect(&mut dec_session, &mut dec_out, &mut decoded, accepted);
                    false
                }
                Err((_, err)) => panic!("feed NVDEC packet: {err}"),
            }
        });
        accepted += 1;
        let emitted = decoded.len() + dec_out.len();
        let open = dec_session.waits().pending_decodes;
        assert_eq!(open, accepted - emitted, "pending decodes after feed");
        peak_pending = peak_pending.max(open);
    }
    assert!(
        peak_pending > 1,
        "a reordering stream must show several pending decodes, peak {peak_pending}"
    );
    dec_session
        .end_of_stream(&mut dec_out)
        .expect("end of decode stream");
    wait_for("every decoded picture", || {
        collect(&mut dec_session, &mut dec_out, &mut decoded, accepted);
        decoded.len() >= frames
    });
    assert_eq!(decoded.len(), frames, "every picture decoded once");
    assert_eq!(
        dec_session.waits().pending_decodes,
        0,
        "pending after end of stream"
    );
    for (pts, avg) in decoded {
        let idx = (pts.0 / 1000 - 1) as usize;
        let diff = (avg - f64::from(luma(idx))).abs();
        assert!(
            diff <= 3.0,
            "picture pts {} expected Y ~= {}, got {avg:.2}",
            pts.0,
            luma(idx)
        );
    }

    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(dec_session);
    drop(session);
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_h264_b_frames_round_trip_drains_every_frame_once() {
    // Two B-frames; the buffer and staging counts are the minimum the session accepts.
    reordering_round_trip(VideoCodec::H264, 2, 0, 3, 3, 9);
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_hevc_b_frames_with_lookahead_round_trip_drains_every_frame_once() {
    reordering_round_trip(VideoCodec::Hevc, 2, 4, 7, 7, 12);
}

/// An NVENC stream of textured frames, its pts are `1000 * (index + 1)`.
#[cfg(feature = "nvdec")]
struct TexturedStream {
    gpu: Arc<CudaGpu>,
    lanes: Arc<LanePool<CudaQueue>>,
    codec: VideoCodec,
    width: u32,
    height: u32,
    codec_config: Vec<u8>,
    units: Vec<AccessUnit>,
}

/// One decode output, by kind and pts.
#[cfg(feature = "nvdec")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shown {
    Picture(i64),
    Corrupt(i64),
}

#[cfg(feature = "nvdec")]
impl Shown {
    fn pts(self) -> i64 {
        match self {
            Self::Picture(pts) | Self::Corrupt(pts) => pts,
        }
    }
}

/// Encodes `frames` textured frames with `b_frames` B-frames and drains the stream; `None` when
/// the device has no NVENC.
#[cfg(feature = "nvdec")]
fn encode_textured_stream(
    codec: VideoCodec,
    frames: usize,
    b_frames: u8,
) -> Option<TexturedStream> {
    // NVDEC's HEVC and AV1 minimum frame sizes are larger than the H.264 test size.
    let (width, height) = if codec == VideoCodec::H264 {
        (TEST_WIDTH, TEST_HEIGHT)
    } else {
        (320, 192)
    };
    let gpu = open_gpu()?;
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("textured-nvenc", StreamOptions::default()),
            ("textured-nvdec", StreamOptions::default()),
        ],
    )
    .expect("open shared CUDA lanes");
    let encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig {
            host_staging_slots: 3,
            ..NvencConfig::default()
        },
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return None;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };

    let (lattice, runner) = start_lock_lattice("nvenc-textured", 0xB0B0_F00E);
    let buf_pool = Arc::new(MediaBufPool::new(8, 64 * 1024).expect("buf pool"));
    let mut session = EncodeSession::new(encoder, buf_pool, fast_clock(), fast_clock());
    let cfg = EncodeConfig {
        codec,
        width,
        height,
        pixel_format: PixelFormat::Nv12,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::HighQuality,
        rate_control: RateControl::ConstQp {
            qp_i: 18,
            qp_p: 18,
            qp_b: 18,
        },
        vbv_seconds: 0.0,
        gop_length: 30,
        b_frames,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: 3,
        lookahead_depth: 0,
        extra_output_delay: 0,
        intra_refresh: None,
    };
    let headers = session.configure(&cfg).expect("configure encoder").to_vec();
    // A texture that changes with the index keeps every packet well above a small slice size.
    let frame = |idx: usize| {
        let mut data = solid_nv12_frame(width, height, 0, 128, 128);
        let w = width as usize;
        for (pos, luma) in data[..w * height as usize].iter_mut().enumerate() {
            let (x, y) = (pos % w, pos / w);
            *luma = ((x * 7 + y * 13 + idx * 29) ^ (x * y + idx)) as u8;
        }
        data
    };
    let inbox = Arc::new(Mutex::new(VecDeque::new()));
    let mut units: Vec<AccessUnit> = Vec::with_capacity(frames);
    for idx in 0..frames {
        let meta = EncodeMeta {
            tag: idx as u64 + 1,
            pts: Timestamp((idx as i64 + 1) * 1000),
            force_idr: idx == 0,
        };
        let mut pending = Some(EncodeInput::Host {
            width,
            height,
            stride: width,
            pixel_format: PixelFormat::Nv12,
            data: MediaBuf::from_vec(frame(idx)),
        });
        wait_for("submit textured frame", || {
            let inp = pending.take().expect("pending host input");
            match session.submit(inp, meta, Instant::now()) {
                Ok(_) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    pump_step(&mut session, &runner, &inbox, &mut units);
                    false
                }
                Err((_, err)) => panic!("submit textured frame: {err}"),
            }
        });
    }
    session
        .drain(Instant::now())
        .expect("drain at end of stream");
    wait_for("every frame to come out after drain", || {
        pump_step(&mut session, &runner, &inbox, &mut units);
        units.len() >= frames
    });
    assert_eq!(units.len(), frames, "every frame exactly once");
    runner.complete_gracefully();
    lattice.close_gracefully(Duration::from_secs(5)).wait();
    drop(session);
    // The AV1 decoder takes its sequence header from the stream (its config is an `av1C` box).
    let codec_config = if codec == VideoCodec::Av1 {
        Vec::new()
    } else {
        headers
    };
    Some(TexturedStream {
        gpu,
        lanes: lanes.pool,
        codec,
        width,
        height,
        codec_config,
        units,
    })
}

/// Opens a configured NVDEC session for `stream`; `None` when the device has no NVDEC.
#[cfg(feature = "nvdec")]
fn open_stream_decoder(
    stream: &TexturedStream,
    parse_slice_bytes: usize,
) -> Option<DecodeSession<NvdecDecoder>> {
    let dec_pool = CudaSurfacePool::new(
        Arc::clone(&stream.gpu),
        SurfacePoolSpec {
            width: stream.width,
            height: stream.height,
            pixel_format: PixelFormat::Nv12,
            slots: 4,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate decode surface pool");
    let decoder = match NvdecDecoder::new(
        Arc::clone(&stream.gpu),
        Arc::clone(&stream.lanes),
        LaneId(1),
        dec_pool,
        Clock::wall(),
        NvdecConfig {
            parse_slice_bytes,
            ..NvdecConfig::default()
        },
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip_nvdec(format_args!("NVDEC unavailable: {reason}"));
            return None;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };
    let mut session = DecodeSession::new(decoder, Clock::wall());
    session
        .configure(&VideoFormat {
            codec: stream.codec,
            width: stream.width,
            height: stream.height,
            rate: Rational::new(30, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config: stream.codec_config.clone(),
        })
        .expect("configure NVDEC");
    Some(session)
}

#[cfg(feature = "nvdec")]
fn packet_of(pts: Timestamp, key: bool, data: &[u8]) -> EncodedPacket {
    EncodedPacket {
        pts,
        dts: pts,
        key,
        data: MediaBuf::from_vec(data.to_vec()),
    }
}

/// Feeds `packet`, advancing while the decoder is busy, and moves the outputs into `shown`.
/// Returns any other refusal.
#[cfg(feature = "nvdec")]
fn feed_when_room(
    session: &mut DecodeSession<NvdecDecoder>,
    packet: EncodedPacket,
    shown: &mut Vec<Shown>,
) -> Result<(), (EncodedPacket, MediaError)> {
    let mut out = Vec::new();
    let mut pending = Some(packet);
    let mut refused = None;
    wait_for("NVDEC to take or refuse a packet", || {
        let pkt = pending.take().expect("pending packet");
        match session.feed(pkt, &mut out) {
            Ok(()) => true,
            Err((returned, MediaError::Busy)) => {
                pending = Some(returned);
                session.advance(&mut out).expect("advance NVDEC");
                collect_shown(&mut out, shown);
                false
            }
            Err(refusal) => {
                refused = Some(refusal);
                true
            }
        }
    });
    collect_shown(&mut out, shown);
    refused.map_or(Ok(()), Err)
}

/// Ends the stream and moves every remaining output into `shown`.
#[cfg(feature = "nvdec")]
fn decode_to_end(session: &mut DecodeSession<NvdecDecoder>, shown: &mut Vec<Shown>) {
    let mut out = Vec::new();
    session
        .end_of_stream(&mut out)
        .expect("end of decode stream");
    let mut ended = collect_shown(&mut out, shown);
    wait_for("the decoder's end of stream", || {
        session.advance(&mut out).expect("advance NVDEC");
        ended |= collect_shown(&mut out, shown);
        ended
    });
}

/// Moves the decode outputs into `shown`, releasing their surfaces; returns whether the end of
/// stream came out.
#[cfg(feature = "nvdec")]
fn collect_shown(out: &mut Vec<DecodeOutput>, shown: &mut Vec<Shown>) -> bool {
    let mut ended = false;
    for item in out.drain(..) {
        match item {
            DecodeOutput::Picture(pic) => shown.push(Shown::Picture(pic.pts.0)),
            DecodeOutput::Corrupt(pts) => shown.push(Shown::Corrupt(pts.0)),
            DecodeOutput::EndOfStream => ended = true,
            other => panic!("unexpected decode output {other:?}"),
        }
    }
    ended
}

/// Decodes an NVENC stream of textured frames (two B-frames where the codec has them) once per
/// entry of `slice_sizes` with that `parse_slice_bytes`, and checks that every pts comes out
/// exactly once as a `Picture`, with no `Corrupt`, `Failed` or error.
#[cfg(feature = "nvdec")]
fn sliced_round_trip(codec: VideoCodec, frames: usize, slice_sizes: &[usize]) {
    let Some(stream) = encode_textured_stream(codec, frames, 2) else {
        return;
    };
    let mut expected: Vec<Shown> = stream
        .units
        .iter()
        .map(|u| Shown::Picture(u.pts.0))
        .collect();
    expected.sort_unstable_by_key(|s| s.pts());
    for &slice in slice_sizes {
        let Some(mut session) = open_stream_decoder(&stream, slice) else {
            return;
        };
        let mut shown = Vec::new();
        for (idx, au) in stream.units.iter().enumerate() {
            let pkt = packet_of(au.pts, au.key, au.data.as_slice());
            if let Err((_, err)) = feed_when_room(&mut session, pkt, &mut shown) {
                panic!("slice {slice}: feed packet {idx}: {err}");
            }
        }
        decode_to_end(&mut session, &mut shown);
        shown.sort_unstable_by_key(|s| s.pts());
        assert_eq!(
            shown, expected,
            "slice {slice}: every pts must come out once as a picture"
        );
    }
    assert!(
        stream.units.iter().any(|u| u.data.len() > slice_sizes[0]),
        "the stream must have packets larger than the small slice size"
    );
}

#[cfg(feature = "nvdec")]
#[test]
fn nvdec_h264_round_trip_decodes_every_frame_once_with_sliced_and_whole_packets() {
    sliced_round_trip(
        VideoCodec::H264,
        9,
        &[1024, NvdecConfig::default().parse_slice_bytes],
    );
}

#[cfg(feature = "nvdec")]
#[test]
fn nvdec_hevc_round_trip_decodes_every_frame_once_with_sliced_and_whole_packets() {
    sliced_round_trip(
        VideoCodec::Hevc,
        9,
        &[1024, NvdecConfig::default().parse_slice_bytes],
    );
}

#[cfg(feature = "nvdec")]
#[test]
fn nvdec_av1_round_trip_decodes_every_frame_once_at_any_slice_size() {
    sliced_round_trip(
        VideoCodec::Av1,
        9,
        &[1024, NvdecConfig::default().parse_slice_bytes],
    );
}

/// The type and byte range of each OBU of an AV1 temporal unit whose OBUs carry their size.
#[cfg(feature = "nvdec")]
fn av1_obus(data: &[u8]) -> Vec<(u8, Range<usize>)> {
    let mut obus = Vec::new();
    let mut pos = 0;
    while pos < data.len() {
        let header = data[pos];
        assert!(header & 0x02 != 0, "NVENC writes OBUs with their size");
        let mut cursor = pos + 1 + usize::from(header & 0x04 != 0);
        let mut size = 0;
        for shift in (0..8).map(|i| i * 7) {
            let byte = data[cursor];
            cursor += 1;
            size |= usize::from(byte & 0x7F) << shift;
            if byte & 0x80 == 0 {
                break;
            }
        }
        obus.push(((header >> 3) & 0x0F, pos..cursor + size));
        pos = cursor + size;
    }
    obus
}

/// A packet of one whole AV1 temporal unit and a truncated copy of the next: the first picture is
/// decoded before the parse fails, so the packet is accepted and its pts comes out once.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_accepts_an_av1_packet_whose_tail_fails_after_its_picture_decoded() {
    let Some(stream) = encode_textured_stream(VideoCodec::Av1, 3, 0) else {
        return;
    };
    let Some(mut session) = open_stream_decoder(&stream, NvdecConfig::default().parse_slice_bytes)
    else {
        return;
    };
    let (first, next) = (&stream.units[0], stream.units[1].data.as_slice());
    let mut data = first.data.as_slice().to_vec();
    data.extend_from_slice(&next[..next.len() / 2]);
    let mut shown = Vec::new();
    if let Err((_, err)) =
        feed_when_room(&mut session, packet_of(first.pts, true, &data), &mut shown)
    {
        panic!("a packet whose picture was decoded must be accepted, was refused: {err}");
    }
    decode_to_end(&mut session, &mut shown);
    assert_eq!(
        shown,
        [Shown::Picture(first.pts.0)],
        "the accepted packet's pts must come out exactly once"
    );
}

/// A truncated AV1 key temporal unit is refused with nothing decoded: the packet comes back
/// untouched, and the stream decodes after it as if it had never been fed.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_refuses_a_truncated_av1_key_unit_untouched_and_decodes_the_stream_after() {
    let Some(stream) = encode_textured_stream(VideoCodec::Av1, 3, 0) else {
        return;
    };
    let Some(mut session) = open_stream_decoder(&stream, NvdecConfig::default().parse_slice_bytes)
    else {
        return;
    };
    let key = &stream.units[0];
    let truncated = &key.data.as_slice()[..key.data.len() / 2];
    let mut shown = Vec::new();
    for attempt in 0..2 {
        match feed_when_room(
            &mut session,
            packet_of(key.pts, true, truncated),
            &mut shown,
        ) {
            Ok(()) => panic!("attempt {attempt}: a truncated key unit must be refused"),
            Err((returned, err)) => {
                assert!(
                    matches!(err, MediaError::Corrupt(_)),
                    "attempt {attempt}: refused as corrupt data, got {err}"
                );
                assert_eq!(
                    (returned.pts, returned.key, returned.data.as_slice()),
                    (key.pts, true, truncated),
                    "attempt {attempt}: the refused packet comes back untouched"
                );
            }
        }
    }
    assert_eq!(shown, [], "a refused packet produces no output");
    for (idx, au) in stream.units.iter().enumerate() {
        let pkt = packet_of(au.pts, au.key, au.data.as_slice());
        if let Err((_, err)) = feed_when_room(&mut session, pkt, &mut shown) {
            panic!("feed packet {idx} after the refusal: {err}");
        }
    }
    decode_to_end(&mut session, &mut shown);
    let expected: Vec<Shown> = stream
        .units
        .iter()
        .map(|u| Shown::Picture(u.pts.0))
        .collect();
    assert_eq!(
        shown, expected,
        "every pts comes out once as a picture after the refusal"
    );
}

/// Decodes a 9-frame AV1 stream with B-frames whose first unit with a hidden frame keeps only
/// `keep(shown_frame)` bytes, and checks that this unit comes out once as `Corrupt` while every
/// other pts comes out once as a picture.
#[cfg(feature = "nvdec")]
fn av1_unit_without_its_shown_frame_comes_out_once_as_corrupt(keep: fn(&Range<usize>) -> usize) {
    let Some(stream) = encode_textured_stream(VideoCodec::Av1, 9, 2) else {
        return;
    };
    let Some(mut session) = open_stream_decoder(&stream, NvdecConfig::default().parse_slice_bytes)
    else {
        return;
    };
    // OBU type 6 is a frame: a unit with two carries a hidden frame before its shown one.
    let two_frames = |au: &AccessUnit| {
        av1_obus(au.data.as_slice())
            .iter()
            .filter(|(kind, _)| *kind == 6)
            .count()
            == 2
    };
    let cut = stream
        .units
        .iter()
        .position(two_frames)
        .expect("an AV1 stream with B-frames has a unit with a hidden frame");
    let mut shown = Vec::new();
    for (idx, au) in stream.units.iter().enumerate() {
        let data = au.data.as_slice();
        let bytes = if idx == cut {
            let (_, shown_frame) = av1_obus(data).pop().expect("the unit's shown frame");
            &data[..keep(&shown_frame)]
        } else {
            data
        };
        if let Err((_, err)) =
            feed_when_room(&mut session, packet_of(au.pts, au.key, bytes), &mut shown)
        {
            panic!(
                "feed packet {idx}: a packet whose hidden frame decoded must be accepted: {err}"
            );
        }
    }
    decode_to_end(&mut session, &mut shown);
    shown.sort_unstable_by_key(|s| s.pts());
    let mut expected: Vec<Shown> = stream
        .units
        .iter()
        .enumerate()
        .map(|(idx, au)| {
            if idx == cut {
                Shown::Corrupt(au.pts.0)
            } else {
                Shown::Picture(au.pts.0)
            }
        })
        .collect();
    expected.sort_unstable_by_key(|s| s.pts());
    assert_eq!(shown, expected, "every pts comes out exactly once");
}

/// An AV1 temporal unit whose hidden frame decodes before its shown frame is cut short is
/// accepted and comes out once as `Corrupt`; every other pts still comes out once as a picture.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_reports_an_av1_unit_cut_after_its_hidden_frame_once_as_corrupt() {
    av1_unit_without_its_shown_frame_comes_out_once_as_corrupt(|shown_frame| {
        shown_frame.start + shown_frame.len() / 2
    });
}

/// An AV1 temporal unit that carries a hidden frame and no shown frame parses cleanly and comes
/// out once as `Corrupt`; its hidden frame still comes out under the unit that shows it.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_reports_an_av1_unit_with_no_shown_frame_once_as_corrupt() {
    av1_unit_without_its_shown_frame_comes_out_once_as_corrupt(|shown_frame| shown_frame.start);
}

#[test]
fn nvenc_refuses_reordering_settings_the_device_cannot_do() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("bf-refuse", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig::default(),
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };
    let mut session = EncodeSession::new(
        encoder,
        Arc::new(MediaBufPool::new(4, 1024).expect("buf pool")),
        fast_clock(),
        fast_clock(),
    );
    let base = encode_config_test(VideoCodec::H264, 40);
    // Above any device maximum.
    assert!(matches!(
        session.configure(&EncodeConfig {
            b_frames: 31,
            ..base.clone()
        }),
        Err(MediaError::Unsupported(_))
    ));
    // Beyond the SDK lookahead range.
    assert!(matches!(
        session.configure(&EncodeConfig {
            lookahead_depth: 32,
            ..base.clone()
        }),
        Err(MediaError::InvalidConfig(_))
    ));
    // Default host staging (2 slots) is below the 3 that 2 B-frames need.
    assert!(matches!(
        session.configure(&EncodeConfig {
            b_frames: 2,
            ..base
        }),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[cfg(feature = "nvdec")]
#[test]
fn nvenc_held_surface_inputs_block_slot_reuse_and_re_registration() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("bf-held", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: TEST_WIDTH,
            height: TEST_HEIGHT,
            pixel_format: PixelFormat::Nv12,
            slots: 3,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate CUDA surface pool");
    let mut encoder = match NvencEncoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        NvencConfig {
            host_staging_slots: 0,
            ..NvencConfig::default()
        },
    ) {
        Ok(enc) => enc,
        Err(MediaError::BackendUnavailable(reason) | MediaError::Unsupported(reason)) => {
            skip(format_args!("NVENC unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvencEncoder::new error: {err}"),
    };
    let cfg = EncodeConfig {
        b_frames: 2,
        ..encode_config_test(VideoCodec::H264, 4)
    };
    match encoder.configure(&cfg) {
        Ok(_) => {}
        Err(MediaError::Unsupported(reason)) => {
            skip(format_args!("B-frames unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("configure: {err}"),
    }
    encoder
        .register_cuda_surface_pool(&pool)
        .expect("register CudaSurfacePool");
    let submit = |encoder: &mut NvencEncoder, slot: u32, pts: i64, buffer: usize| {
        encoder.submit(
            EncodeInput::RegisteredSurface {
                slot,
                wait_marker: None,
            },
            EncodeMeta {
                tag: 0,
                pts: Timestamp(pts),
                force_idr: pts == 10,
            },
            buffer,
        )
    };
    submit(&mut encoder, 0, 10, 0).unwrap_or_else(|(_, e)| panic!("submit slot 0: {e}"));
    submit(&mut encoder, 1, 20, 1).unwrap_or_else(|(_, e)| panic!("submit slot 1: {e}"));

    // The encoder still reads both surfaces: neither may be reused or unregistered.
    assert!(matches!(
        submit(&mut encoder, 1, 30, 2),
        Err((_, MediaError::Busy))
    ));
    assert!(matches!(
        encoder.register_surfaces(&[]),
        Err(MediaError::Busy)
    ));
    assert_eq!(encoder.registered_surface_count(), 3);

    encoder.drain().expect("drain");
    let locker = encoder.locker();
    for buffer in 0..2 {
        let mut bitstream = Vec::new();
        locker
            .lock_bitstream(buffer, &mut bitstream)
            .expect("lock drained frame");
    }
    encoder.frame_locked(Timestamp(10));
    encoder.frame_locked(Timestamp(20));
    let mut consumed = Vec::new();
    wait_for("held inputs retire after their frames are output", || {
        encoder.poll_input_consumed(&mut consumed);
        consumed.len() == 2
    });
    submit(&mut encoder, 1, 40, 2).unwrap_or_else(|(_, e)| panic!("submit freed slot: {e}"));
}

/// The byte ranges of the NAL units of an Annex B stream, without their start codes.
#[cfg(feature = "nvdec")]
fn annex_b_nals(data: &[u8]) -> Vec<Range<usize>> {
    let starts: Vec<usize> = (0..data.len().saturating_sub(2))
        .filter(|&i| data[i..i + 3] == [0, 0, 1])
        .map(|i| i + 3)
        .collect();
    starts
        .iter()
        .enumerate()
        .map(|(idx, &start)| {
            let mut end = starts.get(idx + 1).map_or(data.len(), |next| next - 3);
            while end > start && data[end - 1] == 0 {
                end -= 1;
            }
            start..end
        })
        .collect()
}

/// Writes the bits of an RBSP, most significant first.
#[cfg(feature = "nvdec")]
#[derive(Default)]
struct RbspWriter {
    data: Vec<u8>,
    bits: usize,
}

#[cfg(feature = "nvdec")]
impl RbspWriter {
    fn bits(&mut self, count: u32, value: u32) {
        for shift in (0..count).rev() {
            if self.bits.is_multiple_of(8) {
                self.data.push(0);
            }
            let last = self.data.len() - 1;
            self.data[last] |= (((value >> shift) & 1) as u8) << (7 - self.bits % 8);
            self.bits += 1;
        }
    }

    fn ue(&mut self, value: u32) {
        let coded = value + 1;
        let len = 32 - coded.leading_zeros();
        self.bits(len - 1, 0);
        self.bits(len, coded);
    }
}

/// A NAL unit payload for `rbsp`, with emulation prevention bytes inserted.
#[cfg(feature = "nvdec")]
fn rbsp_to_nal(rbsp: &[u8]) -> Vec<u8> {
    let mut nal = Vec::with_capacity(rbsp.len() + 8);
    for &byte in rbsp {
        if byte <= 3 && nal.ends_with(&[0, 0]) {
            nal.push(3);
        }
        nal.push(byte);
    }
    nal
}

/// Rewrites an H.264 SPS NAL unit (header byte included) with a new picture width in macroblocks;
/// every other field is kept.
#[cfg(feature = "nvdec")]
fn rewrite_h264_sps_width(sps: &[u8], width_mbs: u32) -> Vec<u8> {
    let rbsp = unescape_rbsp(sps);
    let mut src = BitReader::new(&rbsp);
    let bit = |src: &mut BitReader<'_>| src.read_bit().expect("an SPS bit");
    let mut dst = RbspWriter::default();
    let header_and_profile = src.read_bits(32).expect("the SPS header and profile");
    dst.bits(32, header_and_profile);
    let profile = header_and_profile >> 16 & 0xFF;
    let ue = |src: &mut BitReader<'_>, dst: &mut RbspWriter| {
        let value = src.read_ue().expect("an SPS Exp-Golomb code");
        dst.ue(value);
        value
    };
    ue(&mut src, &mut dst); // seq_parameter_set_id
    if matches!(
        profile,
        100 | 110 | 122 | 244 | 44 | 83 | 86 | 118 | 128 | 138 | 139 | 134 | 135
    ) {
        let chroma = ue(&mut src, &mut dst);
        if chroma == 3 {
            dst.bits(1, bit(&mut src));
        }
        ue(&mut src, &mut dst); // bit_depth_luma_minus8
        ue(&mut src, &mut dst); // bit_depth_chroma_minus8
        dst.bits(1, bit(&mut src)); // qpprime_y_zero_transform_bypass_flag
        let scaling = bit(&mut src);
        assert_eq!(scaling, 0, "NVENC writes no SPS scaling matrix");
        dst.bits(1, scaling);
    }
    ue(&mut src, &mut dst); // log2_max_frame_num_minus4
    let poc_type = ue(&mut src, &mut dst);
    assert_ne!(poc_type, 1, "NVENC writes no picture order count type 1");
    if poc_type == 0 {
        ue(&mut src, &mut dst); // log2_max_pic_order_cnt_lsb_minus4
    }
    ue(&mut src, &mut dst); // max_num_ref_frames
    dst.bits(1, bit(&mut src)); // gaps_in_frame_num_value_allowed_flag
    src.read_ue().expect("the SPS width");
    dst.ue(width_mbs - 1);
    // Copy the rest up to the stop bit, then end with a new stop bit.
    let stop = (0..rbsp.len() * 8)
        .rev()
        .find(|&pos| (rbsp[pos / 8] >> (7 - pos % 8)) & 1 == 1)
        .expect("an RBSP stop bit");
    while src.bit_position() < stop {
        dst.bits(1, bit(&mut src));
    }
    dst.bits(1, 1);
    rbsp_to_nal(&dst.data)
}

/// A sliced H.264 packet whose picture is submitted for decode in an earlier slice and whose last
/// slice then fails on a stream change the decoder cannot take: the packet is accepted, its pts
/// comes out once as a picture, `advance` returns the error once, and the session decodes on.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_reports_a_later_slice_error_once_after_the_packet_picture_decoded_and_keeps_decoding() {
    let Some(stream) = encode_textured_stream(VideoCodec::H264, 4, 0) else {
        return;
    };
    let slice = 1024;
    let Some(mut session) = open_stream_decoder(&stream, slice) else {
        return;
    };
    // The key unit, then a sequence header twice as wide as the surface pool and a picture that
    // activates it: the key picture is submitted when the parser reaches the new header.
    let key = stream.units[0].data.as_slice();
    let nals = annex_b_nals(key);
    let nal = |kind: u8| {
        let range = nals
            .iter()
            .find(|range| key[range.start] & 0x1F == kind)
            .expect("NVENC's key unit carries its SPS, PPS and IDR slice");
        &key[range.clone()]
    };
    let mut data = key.to_vec();
    let wide_sps = rewrite_h264_sps_width(nal(7), TEST_WIDTH / 16 * 2);
    for unit in [wide_sps.as_slice(), nal(8), nal(5)] {
        data.extend_from_slice(&[0, 0, 0, 1]);
        data.extend_from_slice(unit);
    }
    assert!(
        key.len() > slice,
        "the key picture must span several slices"
    );
    let pts = Timestamp(500);
    let mut shown = Vec::new();
    if let Err((_, err)) = feed_when_room(&mut session, packet_of(pts, true, &data), &mut shown) {
        panic!("a sliced packet is taken before its slices are parsed, was refused: {err}");
    }
    let mut out = Vec::new();
    let mut failed = None;
    wait_for("advance to return the failed later slice's error", || {
        let res = session.advance(&mut out);
        collect_shown(&mut out, &mut shown);
        failed = res.err();
        failed.is_some()
    });
    assert!(
        matches!(failed, Some(MediaError::InvalidConfig(_))),
        "the stream change is reported as it is, got {failed:?}"
    );
    for (idx, au) in stream.units.iter().enumerate() {
        let pkt = packet_of(au.pts, au.key, au.data.as_slice());
        if let Err((_, err)) = feed_when_room(&mut session, pkt, &mut shown) {
            panic!("feed packet {idx} after the failed slice: {err}");
        }
    }
    decode_to_end(&mut session, &mut shown);
    let expected: Vec<Shown> = std::iter::once(pts)
        .chain(stream.units.iter().map(|u| u.pts))
        .map(|pts| Shown::Picture(pts.0))
        .collect();
    assert_eq!(
        shown, expected,
        "the failed packet's pts comes out once as its picture, and every pts after it once"
    );
}

/// A packet holding two H.264 or HEVC access units gives its first picture under its pts, then
/// one `Corrupt` for the second picture under the same pts; the stream after it decodes as before.
/// NVENC encodes whole frames only, so no field-coded input covers an H.264 field pair, which
/// counts as one picture.
#[cfg(feature = "nvdec")]
#[test]
fn nvdec_reports_a_further_picture_of_a_packet_once_as_corrupt_under_its_pts() {
    for codec in [VideoCodec::H264, VideoCodec::Hevc] {
        let Some(stream) = encode_textured_stream(codec, 5, 0) else {
            return;
        };
        let (first, second) = (&stream.units[1], &stream.units[2]);
        let mut doubled = first.data.as_slice().to_vec();
        doubled.extend_from_slice(second.data.as_slice());
        let mut expected: Vec<Shown> = stream
            .units
            .iter()
            .filter(|au| au.pts != second.pts)
            .map(|au| Shown::Picture(au.pts.0))
            .collect();
        expected.insert(2, Shown::Corrupt(first.pts.0));
        for slice in [1024, NvdecConfig::default().parse_slice_bytes] {
            let Some(mut session) = open_stream_decoder(&stream, slice) else {
                return;
            };
            let mut shown = Vec::new();
            for (idx, au) in stream.units.iter().enumerate() {
                let pkt = match idx {
                    1 => packet_of(first.pts, first.key, &doubled),
                    2 => continue,
                    _ => packet_of(au.pts, au.key, au.data.as_slice()),
                };
                if let Err((_, err)) = feed_when_room(&mut session, pkt, &mut shown) {
                    panic!("{codec:?} slice {slice}: feed packet {idx}: {err}");
                }
            }
            decode_to_end(&mut session, &mut shown);
            assert_eq!(
                shown, expected,
                "{codec:?} slice {slice}: the packet's first picture comes out under its pts, \
                 then its second picture once as corrupt under the same pts"
            );
        }
        assert!(
            doubled.len() > 1024,
            "{codec:?}: the doubled packet must be larger than the small slice size"
        );
    }
}

#[test]
fn borrowed_nvenc_bitstream_releases_buffer_after_callback_unwinds() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvenc-borrowed-lock", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&encode_config_test(VideoCodec::H264, 2))
        .unwrap();
    let locker = encoder.locker();
    submit_immediate_input(&mut encoder, 0, 21);
    let unwind = catch_unwind(AssertUnwindSafe(|| {
        locker.with_locked_bitstream(0, &mut |bytes| {
            assert!(has_annex_b_start_code(bytes));
            assert_eq!(
                locker.with_locked_bitstream(0, &mut |_| panic!("relocked active buffer")),
                Err(MediaError::Busy),
            );
            let meta = EncodeMeta {
                tag: 23,
                pts: Timestamp(43_000),
                force_idr: false,
            };
            let (input, error) = encoder.submit(immediate_host_input(), meta, 0).unwrap_err();
            assert_eq!(error, MediaError::Busy);
            assert_eq!(
                encoder.submit(input, meta, 1).unwrap(),
                EncodeStatus::Queued
            );
            panic_any("bitstream receiver panicked");
        })
    }))
    .expect_err("the bitstream receiver should unwind");
    assert_eq!(
        unwind.downcast_ref::<&str>(),
        Some(&"bitstream receiver panicked")
    );
    let mut consumed = Vec::new();
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 1);
    assert_eq!(consumed[0].0, 21);

    locker
        .with_locked_bitstream(1, &mut |bytes| {
            assert!(has_annex_b_start_code(bytes));
        })
        .unwrap();
    submit_immediate_input(&mut encoder, 0, 22);
    let mut destination = [0; 64 * 1024];
    let mut received = 0;
    let locked = locker
        .with_locked_bitstream(0, &mut |bytes| {
            received = bytes.len();
            destination[..received].copy_from_slice(bytes);
        })
        .expect("lock the reused NVENC buffer");

    assert!(has_annex_b_start_code(&destination[..received]));
    assert_eq!(locked.pts, Timestamp(42_000));
    assert!(locked.idr);
    assert_eq!(encoder.driver_stats().unlock_bitstream.count, 3);
    assert_eq!(encoder.poll_input_consumed(&mut consumed), 2);
}

#[test]
fn a_delayed_bitstream_rejects_same_index_reentry_until_unlock() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(
        &gpu,
        &[("nvenc-borrowed-delayed", StreamOptions::default())],
    )
    .expect("open shared CUDA lane");
    let Some(mut encoder) = open_test_nvenc(&gpu, &lanes.pool) else {
        return;
    };
    encoder
        .configure(&EncodeConfig {
            b_frames: 2,
            ..encode_config_test(VideoCodec::H264, 4)
        })
        .expect("configure delayed NVENC output");
    let meta = EncodeMeta {
        tag: 1,
        pts: Timestamp(123),
        force_idr: true,
    };
    encoder.submit(immediate_host_input(), meta, 0).unwrap();
    let next = EncodeMeta {
        tag: 2,
        pts: Timestamp(456),
        force_idr: false,
    };
    let (input, error) = encoder.submit(immediate_host_input(), next, 0).unwrap_err();
    assert_eq!(error, MediaError::Busy);
    encoder.submit(input, next, 1).unwrap();
    encoder.drain().unwrap();

    let locker = encoder.locker();
    let frame = locker
        .with_locked_bitstream(0, &mut |bytes| {
            assert!(has_annex_b_start_code(bytes));
            assert_eq!(
                locker.with_locked_bitstream(0, &mut |_| panic!("relocked delayed output")),
                Err(MediaError::Busy),
            );
            let (_, error) = encoder.submit(immediate_host_input(), meta, 0).unwrap_err();
            assert_eq!(error, MediaError::Busy);
        })
        .unwrap();

    assert_eq!(frame.pts, meta.pts);
    encoder.frame_locked(frame.pts);
    let sibling = locker
        .with_locked_bitstream(1, &mut |bytes| {
            assert!(has_annex_b_start_code(bytes));
        })
        .unwrap();
    assert_eq!(sibling.pts, next.pts);
    encoder.frame_locked(sibling.pts);
    assert_eq!(encoder.driver_stats().unlock_bitstream.count, 2);
    encoder.flush().unwrap();
    encoder.submit(immediate_host_input(), meta, 0).unwrap();
    let (input, error) = encoder.submit(immediate_host_input(), next, 0).unwrap_err();
    assert_eq!(error, MediaError::Busy);
    encoder.flush().expect("discard the still-pending output");
    encoder
        .submit(input, next, 0)
        .expect("reuse the flushed index");
}
