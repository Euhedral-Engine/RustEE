//! Live GPU integration tests for `CudaSurfacePool` and `NvdecDecoder` (`feature = "nvdec"`).
//!
//! When CUDA or `libnvcuvid` is unavailable and neither `EUHEDRAL_DEVICE_REQUIRED` nor
//! `EUHEDRAL_NVDEC_REQUIRED` is set, tests print a skip line and return cleanly. When either
//! variable is set (as under `bazel test --config=gpu`), any skip panics so GPU CI fails closed.

#![cfg(feature = "nvdec")]
#![allow(
    clippy::disallowed_methods,
    reason = "GPU hardware tests poll asynchronous device completion with a hang guard"
)]

use std::fmt::Display;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_gpu::cuda::{CudaGpu, CudaQueue};
use euhedral_gpu::{Lane, LaneEnqueue, StreamOptions, open_shared_lanes};
use euhedral_graph::testing::{FakeTimeline, StepClock};
use euhedral_graph::{Clock, LaneId, LanePool, Marker};
use euhedral_hashing::byte_hasher::get_hash_with_seed;
use euhedral_media::nvdec::{
    CudaSurfaceMemoryMode, CudaSurfacePool, DEFAULT_VMM_PITCH_ALIGNMENT, NvdecConfig, NvdecDecoder,
};
use euhedral_media::{
    ColorInfo, DecodeOutput, DecodeSession, DecodedPicture, EncodedPacket, MediaBuf, MediaError,
    PixelFormat, Rational, SurfaceMemory, SurfacePool, SurfacePoolSpec, Timestamp, VideoCodec,
    VideoDecoder, VideoFormat, Vp9FrameSlots, vp9_frame_slots, vp9_superframe_frames,
    vp9_superframe_sizes,
};

/// 64x64 Baseline H.264 Annex-B IDR frame with solid luma Y = 200 (U = V = 128).
const H264_FRAME_0: &[u8] = &[
    0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0xc0, 0x1e, 0xdc, 0x42, 0x68, 0x40, 0x00, 0x00, 0x03, 0x00,
    0x40, 0x00, 0x00, 0x0f, 0x03, 0xc5, 0x8b, 0xe0, 0x00, 0x00, 0x00, 0x01, 0x68, 0xce, 0x06, 0xcb,
    0x20, 0x00, 0x00, 0x01, 0x65, 0x88, 0x84, 0x3f, 0x26, 0x28, 0x00, 0x08, 0xef, 0x49, 0xc9, 0xc9,
    0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xe0,
];

/// 64x64 Baseline H.264 Annex-B IDR frame with solid luma Y = 128 (U = V = 128).
const H264_FRAME_1: &[u8] = &[
    0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0xc0, 0x1e, 0xdc, 0x42, 0x68, 0x40, 0x00, 0x00, 0x03, 0x00,
    0x40, 0x00, 0x00, 0x0f, 0x03, 0xc5, 0x8b, 0xe0, 0x00, 0x00, 0x00, 0x01, 0x68, 0xce, 0x06, 0xcb,
    0x20, 0x00, 0x00, 0x01, 0x65, 0x88, 0x82, 0x0f, 0xc9, 0xc9, 0xc9, 0xc9, 0xd7, 0x5d, 0x75, 0xd7,
    0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xe0,
];

/// 64x64 Baseline H.264 Annex-B IDR frame with solid luma Y = 60 (U = V = 128).
const H264_FRAME_2: &[u8] = &[
    0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0xc0, 0x1e, 0xdc, 0x42, 0x68, 0x40, 0x00, 0x00, 0x03, 0x00,
    0x40, 0x00, 0x00, 0x0f, 0x03, 0xc5, 0x8b, 0xe0, 0x00, 0x00, 0x00, 0x01, 0x68, 0xce, 0x06, 0xcb,
    0x20, 0x00, 0x00, 0x01, 0x65, 0x88, 0x84, 0x3f, 0x26, 0x28, 0x00, 0x08, 0xe1, 0xc9, 0xc9, 0xc9,
    0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xe0,
];

/// 128x128 Baseline H.264 Annex-B SPS+PPS+IDR used to trigger sequence failure on a 64x64 pool.
const H264_128X128_FRAME: &[u8] = &[
    0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0xc0, 0x1e, 0xdc, 0x20, 0x46, 0x84, 0x00, 0x00, 0x03, 0x00,
    0x04, 0x00, 0x00, 0x03, 0x00, 0xf0, 0x3c, 0x58, 0xbe, 0x00, 0x00, 0x00, 0x01, 0x68, 0xce, 0x06,
    0xcb, 0x20, 0x00, 0x00, 0x01, 0x65, 0x88, 0x84, 0x3f, 0x27, 0x27, 0x27, 0x27, 0x27, 0x27, 0x27,
    0x27, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7,
    0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d,
    0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x5d, 0x75, 0xd7, 0x80,
];

const HANG_GUARD: Duration = Duration::from_secs(10);

fn skip(reason: impl Display) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none()
            && std::env::var_os("EUHEDRAL_NVDEC_REQUIRED").is_none(),
        "EUHEDRAL_DEVICE_REQUIRED or EUHEDRAL_NVDEC_REQUIRED is set and the test would have skipped: {reason}"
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

fn packet(bytes: &[u8], pts: i64, key: bool) -> EncodedPacket {
    EncodedPacket {
        pts: Timestamp(pts),
        dts: Timestamp(pts),
        key,
        data: MediaBuf::from_vec(bytes.to_vec()),
    }
}

fn h264_format_64x64() -> VideoFormat {
    VideoFormat {
        codec: VideoCodec::H264,
        width: 64,
        height: 64,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    }
}

/// Copies row 0 (64 luma bytes) from a decoded NV12 surface after `ready` retires on `lane`.
fn read_luma_row0(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &euhedral_media::VideoSurface,
    ready: Marker,
) -> Vec<u8> {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let y_plane = surface.layout.pitched.plane(0).expect("Y plane");
    let mut host = vec![0u8; y_plane.row_bytes() as usize];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base + offset` is a live
            // surface row of at least `host.len()` bytes.
            unsafe {
                q.copy_to_host(host.as_mut_ptr(), base + y_plane.offset(), host.len())
            }
        })
        .expect("enqueue Y-plane readback");
    wait_for("Y-plane copy_to_host marker retirement", || {
        lanes.reached(copied)
    });
    host
}

#[test]
fn cuda_surface_pool_pitched_acquire_release_and_wake_doorbell() {
    let Some(gpu) = open_gpu() else { return };
    let spec = SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 2,
    };
    let pool = CudaSurfacePool::new(gpu, spec, CudaSurfaceMemoryMode::Pitched)
        .expect("allocate pitched CUDA surface pool");

    assert_eq!(pool.spec(), spec);
    assert_eq!(pool.capacity(), 2);
    assert_eq!(pool.available(), 2);
    assert!(pool.has_free_slot());
    assert_eq!(pool.memory_mode(), CudaSurfaceMemoryMode::Pitched);
    assert!(matches!(
        pool.export_shareable_handle(0),
        Err(MediaError::Unsupported(_))
    ));

    let wakes = Arc::new(AtomicUsize::new(0));
    let wakes_cb = Arc::clone(&wakes);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            wakes_cb.fetch_add(1, Ordering::SeqCst);
        })))
        .is_ok(),
        "install wake doorbell"
    );
    assert!(!pool.arm_wake(), "must not arm while slots are free");

    let s0 = pool.try_acquire().expect("acquire slot 0");
    let s1 = pool.try_acquire().expect("acquire slot 1");
    assert_ne!(s0.slot, s1.slot);
    assert_eq!(pool.available(), 0);
    assert!(!pool.has_free_slot());
    assert!(pool.try_acquire().is_none());

    for s in [&s0, &s1] {
        assert!(matches!(s.memory, SurfaceMemory::DevicePtr(ptr) if ptr != 0));
        assert_eq!(s.layout.width, 64);
        assert_eq!(s.layout.height, 64);
        assert_eq!(s.layout.pixel_format, PixelFormat::Nv12);
        let y = s.layout.pitched.plane(0).expect("Y plane");
        let uv = s.layout.pitched.plane(1).expect("UV plane");
        assert!(y.pitch() >= 64);
        assert_eq!(y.pitch(), uv.pitch());
        assert_eq!(y.rows(), 64);
        assert_eq!(uv.rows(), 32);
        assert_eq!(uv.offset(), y.end_offset());
    }

    assert!(pool.arm_wake(), "arm_wake returns true when exhausted");
    assert_eq!(wakes.load(Ordering::SeqCst), 0);

    drop(s0);
    assert_eq!(pool.available(), 1);
    assert_eq!(wakes.load(Ordering::SeqCst), 1);
    assert!(!pool.arm_wake());

    drop(s1);
    assert_eq!(pool.available(), 2);
    assert_eq!(
        wakes.load(Ordering::SeqCst),
        1,
        "one-shot doorbell must not fire again without re-arming"
    );
}

#[test]
fn cuda_surface_pool_vmm_exportable_handle_and_layout() {
    let Some(gpu) = open_gpu() else { return };
    let spec = SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 2,
    };
    let pool = CudaSurfacePool::new(gpu, spec, CudaSurfaceMemoryMode::VmmExportable)
        .expect("allocate VMM exportable CUDA surface pool");

    assert_eq!(pool.memory_mode(), CudaSurfaceMemoryMode::VmmExportable);
    assert_eq!(pool.available(), 2);

    let layout = pool.slot_layout(0).expect("slot 0 layout");
    let y = layout.pitched.plane(0).expect("Y plane");
    assert_eq!(y.pitch() as usize % DEFAULT_VMM_PITCH_ALIGNMENT, 0);
    let alloc_bytes = pool
        .slot_allocation_bytes(0)
        .expect("slot 0 allocation bytes");
    assert!(alloc_bytes >= layout.pitched.total_bytes());

    let handle0 = pool
        .export_shareable_handle(0)
        .expect("export shareable handle for slot 0");
    let handle1 = pool
        .export_shareable_handle(1)
        .expect("export shareable handle for slot 1");
    drop(handle0);
    drop(handle1);

    assert!(matches!(
        pool.export_shareable_handle(2),
        Err(MediaError::InvalidConfig(_))
    ));

    let s = pool.try_acquire().expect("acquire VMM slot");
    assert!(matches!(s.memory, SurfaceMemory::DevicePtr(ptr) if ptr != 0));
    drop(s);
    assert_eq!(pool.available(), 2);
}

#[test]
fn cuda_surface_pool_defers_slot_return_until_attached_marker_retires() {
    let Some(gpu) = open_gpu() else { return };
    let spec = SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 1,
    };
    let pool = CudaSurfacePool::new(gpu, spec, CudaSurfaceMemoryMode::Pitched)
        .expect("allocate 1-slot pitched CUDA surface pool");

    // Case 1: marker reaches completion deterministically via stepped FakeTimeline.
    let step = StepClock::new();
    let (lanes, timelines) = FakeTimeline::pool_stepped(&["fake-copy"], &step);
    let marker = timelines[0].submit(Duration::from_millis(5), &[]);

    let wakes = Arc::new(AtomicUsize::new(0));
    let wakes_cb = Arc::clone(&wakes);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            wakes_cb.fetch_add(1, Ordering::SeqCst);
        })))
        .is_ok(),
        "install wake doorbell"
    );

    let surface = pool.try_acquire().expect("acquire sole slot");
    let slot = surface.slot;
    pool.attach_retirement(slot, Arc::clone(&lanes), marker)
        .expect("attach retirement marker");

    // While consumer actively holds the sole slot (`pending_reap() == 0`), `arm_wake` returns true.
    assert!(pool.arm_wake());
    // Dropping mid-flight defers the slot AND wakes any caller that armed before the drop so it
    // observes `pending_reap() > 0` instead of parking indefinitely.
    drop(surface);
    assert_eq!(wakes.load(Ordering::SeqCst), 1);

    // Work is still in flight: slot stays held in the deferred reaper queue, and `arm_wake` must
    // return `false` while deferred slots are pending so callers keep polling `reap()`.
    assert_eq!(pool.pending_reap(), 1);
    assert_eq!(pool.available(), 0);
    assert!(pool.try_acquire().is_none());
    assert!(
        !pool.arm_wake(),
        "arm_wake must return false while slots wait in the deferred reaper"
    );
    assert_eq!(pool.reap(), 0);

    // Retire marker -> reap returns slot.
    step.advance_by(Duration::from_millis(5));
    assert_eq!(pool.reap(), 1);
    assert_eq!(pool.pending_reap(), 0);
    assert_eq!(pool.available(), 1);

    // Case 2: lane pool declared dead releases deferred slot even if marker never advances.
    let dead_step = StepClock::new();
    let (dead_lanes, dead_timelines) = FakeTimeline::pool_stepped(&["dead-copy"], &dead_step);
    let dead_marker = dead_timelines[0].submit(Duration::from_secs(60), &[]);

    let surface2 = pool.try_acquire().expect("re-acquire slot");
    pool.attach_retirement(surface2.slot, Arc::clone(&dead_lanes), dead_marker)
        .expect("attach dead-lane marker");
    drop(surface2);

    assert_eq!(pool.pending_reap(), 1);
    assert_eq!(pool.available(), 0);
    assert!(!pool.arm_wake());
    dead_lanes.declare_dead();
    assert_eq!(pool.reap(), 1);
    assert_eq!(pool.pending_reap(), 0);
    assert_eq!(pool.available(), 1);
}

#[test]
fn nvdec_decode_session_end_to_end_pixels_backpressure_slot_wait_eos_and_flush() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();

    let pool_spec = SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 2,
    };
    let pool = CudaSurfacePool::new(Arc::clone(&gpu), pool_spec, CudaSurfaceMemoryMode::Pitched)
        .expect("allocate decode surface pool");

    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    let mut session = DecodeSession::new(decoder, Clock::wall());
    let fmt = h264_format_64x64();
    session.configure(&fmt).expect("configure H.264 64x64 NV12");

    let mut out = Vec::new();

    // 1. Feed frame 0; verify waits and Busy refusal contract when max_queued_decodes == 1.
    session
        .feed(packet(H264_FRAME_0, 1000, true), &mut out)
        .expect("feed frame 0");
    let waits = session.waits();
    assert!(waits.decode_submitted_at.is_some());
    assert!(waits.copies_in_flight);

    let (refused, err) = session
        .feed(packet(H264_FRAME_1, 2000, true), &mut out)
        .expect_err("second feed before advance must return Busy");
    assert_eq!(err, MediaError::Busy);
    assert_eq!(refused.pts, Timestamp(2000));
    assert_eq!(refused.data.as_slice(), H264_FRAME_1);
    session.hold_packet(refused).expect("hold refused frame 1");
    assert!(session.has_held());

    // 2. Advance until frame 0 is emitted (and held frame 1 is automatically submitted).
    let mut pic0 = None;
    wait_for("NVDEC frame 0 emission", || {
        session.advance(&mut out).expect("advance for frame 0");
        if let Some(item) = out.drain(..).next() {
            match item {
                DecodeOutput::Picture(pic) => {
                    pic0 = Some(pic);
                    return true;
                }
                other => panic!("unexpected output before frame 0: {other:?}"),
            }
        }
        false
    });
    let pic0 = pic0.expect("frame 0 picture");
    assert_eq!(pic0.pts, Timestamp(1000));
    let ready0 = pic0.ready.expect("frame 0 ready marker");
    let y0 = read_luma_row0(&lanes.queues, &lane, &pic0.surface, ready0);
    assert!(
        y0.iter().all(|&v| v.abs_diff(200) <= 2),
        "expected Y ~= 200 for frame 0, got {:?}",
        &y0[..8]
    );
    assert!(!session.has_held(), "held frame 1 should have been fed");

    // 3. Advance until frame 1 is emitted while holding pic0 (exhausting both pool slots).
    let mut pic1 = None;
    wait_for("NVDEC frame 1 emission", || {
        session.advance(&mut out).expect("advance for frame 1");
        if let Some(item) = out.drain(..).next() {
            match item {
                DecodeOutput::Picture(pic) => {
                    pic1 = Some(pic);
                    return true;
                }
                other => panic!("unexpected output before frame 1: {other:?}"),
            }
        }
        false
    });
    let pic1 = pic1.expect("frame 1 picture");
    assert_eq!(pic1.pts, Timestamp(2000));
    let ready1 = pic1.ready.expect("frame 1 ready marker");
    let y1 = read_luma_row0(&lanes.queues, &lane, &pic1.surface, ready1);
    assert!(
        y1.iter().all(|&v| v.abs_diff(128) <= 2),
        "expected Y ~= 128 for frame 1, got {:?}",
        &y1[..8]
    );
    assert_eq!(session.available_surface_slots(), 0);
    assert!(!session.has_free_surface_slot());

    // 4. Feed frame 2 while pool is exhausted -> decoder reports waiting_for_surface_slot.
    session
        .feed(packet(H264_FRAME_2, 3000, true), &mut out)
        .expect("feed frame 2");
    wait_for("NVDEC waiting_for_surface_slot", || {
        session.advance(&mut out).expect("advance while pool empty");
        session.waits().waiting_for_surface_slot
    });
    assert!(out.is_empty());
    assert!(
        session.arm_slot_wake(),
        "arm_slot_wake should arm while pool is exhausted"
    );

    // 5. Release frame 0's surface -> frame 2 emits without dropping.
    drop(pic0);
    let mut pic2 = None;
    wait_for("NVDEC frame 2 emission after slot release", || {
        session.advance(&mut out).expect("advance for frame 2");
        if let Some(item) = out.drain(..).next() {
            match item {
                DecodeOutput::Picture(pic) => {
                    pic2 = Some(pic);
                    return true;
                }
                other => panic!("unexpected output before frame 2: {other:?}"),
            }
        }
        false
    });
    let pic2 = pic2.expect("frame 2 picture");
    assert_eq!(pic2.pts, Timestamp(3000));
    let ready2 = pic2.ready.expect("frame 2 ready marker");
    let y2 = read_luma_row0(&lanes.queues, &lane, &pic2.surface, ready2);
    assert!(
        y2.iter().all(|&v| v.abs_diff(60) <= 2),
        "expected Y ~= 60 for frame 2, got {:?}",
        &y2[..8]
    );
    assert!(!session.waits().waiting_for_surface_slot);

    drop(pic1);
    drop(pic2);

    // 6. Signal end-of-stream and drain EndOfStream.
    session.end_of_stream(&mut out).expect("end_of_stream");
    let mut saw_eos = out
        .drain(..)
        .any(|o| matches!(o, DecodeOutput::EndOfStream));
    wait_for("NVDEC EndOfStream", || {
        if saw_eos {
            return true;
        }
        session.advance(&mut out).expect("advance for EOS");
        for item in out.drain(..) {
            if matches!(item, DecodeOutput::EndOfStream) {
                saw_eos = true;
                return true;
            }
        }
        false
    });

    let (_, eos_err) = session
        .feed(packet(H264_FRAME_0, 4000, true), &mut out)
        .expect_err("feed after EOS must return EndOfStream");
    assert_eq!(eos_err, MediaError::EndOfStream);

    // 7. Flush and decode another frame cleanly, verifying flush_generation and driver stats.
    assert_eq!(session.flush_generation(), 0);
    assert_eq!(session.decoder().flush_generation(), 0);
    session.flush();
    assert_eq!(session.flush_generation(), 1);
    assert_eq!(session.decoder().flush_generation(), 1);
    session
        .feed(packet(H264_FRAME_0, 9000, true), &mut out)
        .expect("feed after flush");
    let mut pic_after_flush = None;
    wait_for("NVDEC frame after flush", || {
        session.advance(&mut out).expect("advance after flush");
        for item in out.drain(..) {
            if let DecodeOutput::Picture(pic) = item {
                pic_after_flush = Some(pic);
                return true;
            }
        }
        false
    });
    let pic_after = pic_after_flush.expect("picture after flush");
    assert_eq!(pic_after.pts, Timestamp(9000));
    assert_eq!(pic_after.flush_generation, 1);
    let ready_after = pic_after.ready.expect("marker after flush");
    wait_for("post-flush copy marker", || {
        lanes.queues.reached(ready_after)
    });
    drop(pic_after);

    // Unmap all finished output frames before dropping.
    wait_for("NVDEC unmap drain", || {
        session.advance(&mut out).expect("advance to unmap");
        session.decoder().mapped_in_flight() == 0
    });

    // Verify per-call NVDEC driver timing counters and reset behavior (counts only, never timings).
    let stats = *session.decoder().driver_stats();
    assert!(stats.parse.count > 0, "expected parse calls recorded");
    assert!(
        stats.decode_submit.count >= 4,
        "expected decode_submit calls recorded, got {}",
        stats.decode_submit.count
    );
    assert_eq!(stats.create.count, 1, "expected exactly 1 decoder creation");
    assert!(stats.map.count >= 4, "expected map calls recorded");
    assert!(stats.unmap.count >= 4, "expected unmap calls recorded");
    assert!(
        stats.query_status.count > 0,
        "expected query_status calls recorded"
    );
    let taken = session.decoder_mut().take_driver_stats();
    assert_eq!(taken, stats);
    assert!(
        session.decoder().driver_stats().is_empty(),
        "take_driver_stats must zero all counters"
    );

    drop(session);
    assert_eq!(pool.available(), 2, "all surface slots must be returned");
}

#[test]
fn nvdec_decode_multi_slice_packet_splits_across_advance_visits() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec-slice", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();

    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate surface pool");

    let cfg = NvdecConfig {
        parse_slice_bytes: 16,
        ..NvdecConfig::default()
    };
    let mut decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        cfg,
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    decoder
        .configure(&h264_format_64x64())
        .expect("configure H.264 64x64");

    let mut out = Vec::new();
    decoder
        .feed(packet(H264_FRAME_0, 777, true), &mut out)
        .expect("feed multi-slice frame");

    // Remaining slices are still queued, so a concurrent feed returns Busy untouched.
    let (returned, err) = decoder
        .feed(packet(H264_FRAME_1, 888, true), &mut out)
        .expect_err("feed while slices pending must return Busy");
    assert_eq!(err, MediaError::Busy);
    assert_eq!(returned.pts, Timestamp(888));

    let mut pic = None;
    wait_for("multi-slice frame decode", || {
        decoder.advance(&mut out).expect("advance multi-slice");
        for item in out.drain(..) {
            if let DecodeOutput::Picture(p) = item {
                pic = Some(p);
                return true;
            }
        }
        false
    });
    let pic = pic.expect("decoded multi-slice picture");
    assert_eq!(pic.pts, Timestamp(777));
    let ready = pic.ready.expect("ready marker");
    let y = read_luma_row0(&lanes.queues, &lane, &pic.surface, ready);
    assert!(
        y.iter().all(|&v| v.abs_diff(200) <= 2),
        "expected Y ~= 200, got {:?}",
        &y[..8]
    );
    drop(pic);
    wait_for("multi-slice unmap", || {
        decoder.advance(&mut out).expect("advance unmap");
        decoder.mapped_in_flight() == 0
    });
}

#[test]
fn nvdec_decode_with_single_extra_decode_surface_does_not_deadlock() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec-spare1", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate surface pool");

    let cfg = NvdecConfig {
        extra_decode_surfaces: 1,
        ..NvdecConfig::default()
    };
    let mut decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        pool,
        Clock::wall(),
        cfg,
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    decoder
        .configure(&h264_format_64x64())
        .expect("configure H.264 64x64");

    let mut out = Vec::new();
    for (frame_bytes, pts) in [(H264_FRAME_0, 100), (H264_FRAME_1, 200)] {
        decoder
            .feed(packet(frame_bytes, pts, true), &mut out)
            .expect("feed must not deadlock when extra_decode_surfaces == 1");
        let mut emitted = None;
        wait_for("single-spare-surface frame decode", || {
            decoder.advance(&mut out).expect("advance");
            for item in out.drain(..) {
                if let DecodeOutput::Picture(pic) = item {
                    emitted = Some(pic);
                    return true;
                }
            }
            false
        });
        assert_eq!(emitted.expect("picture").pts, Timestamp(pts));
    }
}

#[test]
fn nvdec_configure_failure_preserves_prior_working_configuration() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec-reconf", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();
    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate surface pool");

    let mut decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        pool,
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    let good_fmt = h264_format_64x64();
    decoder.configure(&good_fmt).expect("initial configure");

    // Attempt a configure whose out-of-band Annex-B header decodes 128x128 > 64x64 pool inside
    // `parse_chunk` during staging (trailing AUD flushes the access unit immediately in the parser).
    // Must fail without disturbing the prior 64x64 configuration.
    let mut bad_headers = H264_128X128_FRAME.to_vec();
    bad_headers.extend_from_slice(&[0x00, 0x00, 0x00, 0x01, 0x09, 0x10]);
    let bad_header_fmt = VideoFormat {
        codec_config: bad_headers,
        ..good_fmt.clone()
    };
    assert!(
        matches!(
            decoder.configure(&bad_header_fmt),
            Err(MediaError::InvalidConfig(_))
        ),
        "mismatched header dimensions must fail configure"
    );
    assert_eq!(decoder.configured_format(), Some(&good_fmt));

    // Prior configuration must still decode cleanly.
    let mut out = Vec::new();
    decoder
        .feed(packet(H264_FRAME_0, 555, true), &mut out)
        .expect("feed after failed reconfigure");
    let mut pic = None;
    wait_for("decode after failed reconfigure", || {
        decoder.advance(&mut out).expect("advance");
        for item in out.drain(..) {
            if let DecodeOutput::Picture(p) = item {
                pic = Some(p);
                return true;
            }
        }
        false
    });
    let pic = pic.expect("decoded picture");
    assert_eq!(pic.pts, Timestamp(555));
    let ready = pic.ready.expect("ready marker");
    let y = read_luma_row0(&lanes.queues, &lane, &pic.surface, ready);
    assert!(
        y.iter().all(|&v| v.abs_diff(200) <= 2),
        "expected Y ~= 200, got {:?}",
        &y[..8]
    );
}

#[test]
fn nvdec_mid_flight_drop_synchronizes_cleanly_without_driver_errors() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec-drop", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate surface pool");

    let mut decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };

    decoder
        .configure(&h264_format_64x64())
        .expect("configure H.264 64x64");
    let mut out = Vec::new();
    decoder
        .feed(packet(H264_FRAME_0, 123, true), &mut out)
        .expect("feed frame");
    let mut pic = None;
    wait_for("frame emission before immediate drop", || {
        decoder.advance(&mut out).expect("advance");
        for item in out.drain(..) {
            if let DecodeOutput::Picture(p) = item {
                pic = Some(p);
                return true;
            }
        }
        false
    });

    // Drop picture, decoder, and pool immediately while mapped frame / copy may still be in flight.
    drop(pic);
    drop(decoder);
    drop(pool);
    assert!(
        !gpu.device().failure_domain().is_dead(),
        "mid-flight cold teardown must not fault the CUDA device"
    );
}

#[test]
fn nvdec_surface_memory_budget_caps_active_decode_surfaces_and_decodes_cleanly() {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec-budget", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();

    let pool = CudaSurfacePool::new(
        Arc::clone(&gpu),
        SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            slots: 2,
        },
        CudaSurfaceMemoryMode::Pitched,
    )
    .expect("allocate surface pool");

    // 1. Unbounded decoder with generous extra_decode_surfaces.
    let unbounded_cfg = NvdecConfig {
        extra_decode_surfaces: 12,
        ..NvdecConfig::default()
    };
    let mut unbounded = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        unbounded_cfg,
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };
    assert_eq!(unbounded.active_decode_surface_count(), None);
    unbounded
        .configure(&h264_format_64x64())
        .expect("configure unbounded");
    let mut out = Vec::new();
    unbounded
        .feed(packet(H264_FRAME_0, 100, true), &mut out)
        .expect("feed unbounded");
    let unbounded_surfaces = unbounded
        .active_decode_surface_count()
        .expect("active decode surface count must be populated after sequence header");
    wait_for("unbounded frame", || {
        unbounded.advance(&mut out).expect("advance unbounded");
        out.iter().any(|o| matches!(o, DecodeOutput::Picture(_)))
    });
    out.clear();
    wait_for("unbounded unmap drain", || {
        unbounded.advance(&mut out).expect("advance unmap");
        unbounded.mapped_in_flight() == 0
    });
    drop(unbounded);

    // 2. Budget-capped decoder with a tiny budget that floors decode surfaces at `min_surfaces`.
    let budgeted_cfg = NvdecConfig {
        extra_decode_surfaces: 12,
        ..NvdecConfig::default()
    }
    .with_surface_memory_budget_bytes(1);
    let mut budgeted = NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        budgeted_cfg,
    )
    .expect("create budgeted NvdecDecoder");
    budgeted
        .configure(&h264_format_64x64())
        .expect("configure budgeted");

    let frames = [
        (H264_FRAME_0, 200u8),
        (H264_FRAME_1, 128),
        (H264_FRAME_2, 60),
    ];
    for (idx, (bytes, expected_y)) in frames.into_iter().enumerate() {
        budgeted
            .feed(packet(bytes, (idx as i64 + 1) * 1000, true), &mut out)
            .expect("feed budgeted frame");
        let mut got = None;
        wait_for("budgeted decoded picture", || {
            budgeted.advance(&mut out).expect("advance budgeted");
            for item in out.drain(..) {
                if let DecodeOutput::Picture(pic) = item {
                    got = Some(pic);
                    return true;
                }
            }
            false
        });
        let pic = got.expect("picture");
        let ready = pic.ready.expect("marker");
        let row0 = read_luma_row0(&lanes.queues, &lane, &pic.surface, ready);
        let avg = row0.iter().map(|&b| u32::from(b)).sum::<u32>() as f64 / row0.len() as f64;
        assert!(
            (avg - f64::from(expected_y)).abs() <= 4.0,
            "budgeted frame {idx}: expected Y ~= {expected_y}, got {avg:.1}"
        );
        drop(pic);
    }

    let budgeted_surfaces = budgeted
        .active_decode_surface_count()
        .expect("active decode surface count must be populated");
    assert!(
        budgeted_surfaces >= 1 && budgeted_surfaces < unbounded_surfaces,
        "expected budgeted decode surfaces ({budgeted_surfaces}) < unbounded ({unbounded_surfaces})"
    );
    drop(budgeted);
}

/// 144x144 lossless HEVC range-extension IDR access units, one 12-bit frame each, with
/// Y = 2400, U = 1500, V = 3000 in 12-bit sample values.
const HEVC12_420_FRAME: &[u8] = include_bytes!("fixtures/hevc12_420_144x144.hevc");
const HEVC12_444_FRAME: &[u8] = include_bytes!("fixtures/hevc12_444_144x144.hevc");
const HEVC12_Y: u16 = 2400;
const HEVC12_U: u16 = 1500;
const HEVC12_V: u16 = 3000;

/// Copies the first `words` 16-bit samples of row 0 of `plane` after `ready` retires.
fn read_plane_row0_words(
    lanes: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    surface: &euhedral_media::VideoSurface,
    plane: usize,
    words: usize,
    ready: Marker,
) -> Vec<u16> {
    let SurfaceMemory::DevicePtr(base) = surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let plane_layout = surface.layout.pitched.plane(plane).expect("plane");
    let mut host = vec![0u16; words];
    let ((), copied) = lane
        .submit_marked_after(&[ready], |q| {
            #[allow(unsafe_code)]
            // SAFETY: `host` stays alive until `copied` retires and `base + offset` is a live
            // surface row holding at least `words` 16-bit samples.
            unsafe {
                q.copy_to_host(
                    host.as_mut_ptr().cast::<u8>(),
                    base + plane_layout.offset(),
                    words * 2,
                )
            }
        })
        .expect("enqueue plane readback");
    wait_for("plane copy_to_host marker retirement", || {
        lanes.reached(copied)
    });
    host
}

/// Decodes one 144x144 12-bit HEVC frame into `pixel_format` and checks the top 12 bits of every
/// sampled word against the known pattern. Skips when the card lacks 12-bit HEVC decode.
fn decode_hevc_12bit_pattern(pixel_format: PixelFormat, bitstream: &[u8]) {
    let Some(gpu) = open_gpu() else { return };
    let lanes = open_shared_lanes(&gpu, &[("nvdec", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();
    let pool_spec = SurfacePoolSpec {
        width: 144,
        height: 144,
        pixel_format,
        slots: 2,
    };
    let pool = CudaSurfacePool::new(Arc::clone(&gpu), pool_spec, CudaSurfaceMemoryMode::Pitched)
        .expect("allocate 12-bit decode surface pool");
    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        Arc::clone(&pool),
        Clock::wall(),
        NvdecConfig::default(),
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };
    let mut session = DecodeSession::new(decoder, Clock::wall());
    let fmt = VideoFormat {
        codec: VideoCodec::Hevc,
        width: 144,
        height: 144,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format,
        codec_config: Vec::new(),
    };
    match session.configure(&fmt) {
        Ok(()) => {}
        Err(MediaError::Unsupported(reason)) => {
            skip(format_args!(
                "GPU lacks 12-bit HEVC {pixel_format:?}: {reason}"
            ));
            return;
        }
        Err(err) => panic!("configure HEVC {pixel_format:?}: {err}"),
    }

    let mut out = Vec::new();
    session
        .feed(packet(bitstream, 1000, true), &mut out)
        .expect("feed 12-bit HEVC frame");
    let mut picture = None;
    wait_for("12-bit HEVC picture emission", || {
        session.advance(&mut out).expect("advance 12-bit decode");
        if out.is_empty() {
            return false;
        }
        match out.remove(0) {
            DecodeOutput::Picture(pic) => picture = Some(pic),
            other => panic!("unexpected 12-bit decode output: {other:?}"),
        }
        true
    });
    let pic = picture.expect("12-bit picture");
    assert_eq!(pic.surface.layout.pixel_format, pixel_format);
    let ready = pic.ready.expect("12-bit ready marker");
    let top12 = |words: Vec<u16>| words.into_iter().map(|w| w >> 4).collect::<Vec<_>>();

    let y = top12(read_plane_row0_words(
        &lanes.queues,
        &lane,
        &pic.surface,
        0,
        64,
        ready,
    ));
    assert!(
        y.iter().all(|&s| s == HEVC12_Y),
        "12-bit Y row: {:?}",
        &y[..8]
    );
    if pixel_format == PixelFormat::P012 {
        let uv = top12(read_plane_row0_words(
            &lanes.queues,
            &lane,
            &pic.surface,
            1,
            64,
            ready,
        ));
        assert!(
            uv.as_chunks::<2>()
                .0
                .iter()
                .all(|p| p[0] == HEVC12_U && p[1] == HEVC12_V),
            "12-bit interleaved UV row: {:?}",
            &uv[..8]
        );
    } else {
        let u = top12(read_plane_row0_words(
            &lanes.queues,
            &lane,
            &pic.surface,
            1,
            64,
            ready,
        ));
        let v = top12(read_plane_row0_words(
            &lanes.queues,
            &lane,
            &pic.surface,
            2,
            64,
            ready,
        ));
        assert!(
            u.iter().all(|&s| s == HEVC12_U),
            "12-bit U row: {:?}",
            &u[..8]
        );
        assert!(
            v.iter().all(|&s| s == HEVC12_V),
            "12-bit V row: {:?}",
            &v[..8]
        );
    }
}

#[test]
fn nvdec_decodes_12bit_hevc_420_into_p012() {
    decode_hevc_12bit_pattern(PixelFormat::P012, HEVC12_420_FRAME);
}

#[test]
fn nvdec_decodes_12bit_hevc_444_into_yuv444p12() {
    decode_hevc_12bit_pattern(PixelFormat::Yuv444P12, HEVC12_444_FRAME);
}

/// A 2-pass libvpx VP9 stream of six 320x192 frames whose second packet is a superframe of a
/// hidden alt-ref frame and a shown frame.
const VP9_ALTREF_IVF: &[u8] = include_bytes!("fixtures/vp9_altref_320x192.ivf");

/// A libvpx VP9 stream that shows earlier frames again: ten 320x192 frames, four of them
/// one-byte `show_existing_frame` packets.
const VP9_SHOW_EXISTING_IVF: &[u8] = include_bytes!("fixtures/vp9_show_existing_320x192.ivf");

/// libvpx's decode of each fixture: per shown frame, in order, the XXH64 (seed 0) of the Y, U and V
/// planes, one frame per line in hex.
const VP9_ALTREF_PLANES: &str = include_str!("fixtures/vp9_altref_320x192.xxh64");
const VP9_SHOW_EXISTING_PLANES: &str = include_str!("fixtures/vp9_show_existing_320x192.xxh64");

const VP9_WIDTH: usize = 320;
const VP9_HEIGHT: usize = 192;

/// The plane hashes of a `.xxh64` fixture, one entry per shown frame.
fn expected_planes(file: &str) -> Vec<[u64; 3]> {
    file.lines()
        .map(|line| {
            let hashes: Vec<u64> = line
                .split_whitespace()
                .map(|hash| u64::from_str_radix(hash, 16).expect("hex plane hash"))
                .collect();
            hashes.try_into().expect("three plane hashes per frame")
        })
        .collect()
}

/// The frames of an IVF file, each with pts `1000 * (index + 1)`.
fn ivf_packets(ivf: &[u8]) -> Vec<(i64, Vec<u8>)> {
    let mut pos = usize::from(u16::from_le_bytes([ivf[6], ivf[7]]));
    let mut packets = Vec::new();
    while pos + 12 <= ivf.len() {
        let size = u32::from_le_bytes(ivf[pos..pos + 4].try_into().expect("IVF frame size"));
        pos += 12;
        let end = pos + size as usize;
        let pts = 1000 * (packets.len() as i64 + 1);
        packets.push((pts, ivf[pos..end].to_vec()));
        pos = end;
    }
    packets
}

/// The number of frames in a VP9 packet: the superframe's, or one.
fn vp9_frame_count(packet: &[u8]) -> usize {
    vp9_superframe_sizes(packet).map_or(1, Iterator::count)
}

/// One decode output, by kind and pts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shown {
    Picture(i64),
    Corrupt(i64),
}

/// What a VP9 stream decoded to: every output sorted by pts, the plane hashes of each picture by
/// pts, and the pts of each refused packet.
struct Vp9Decode {
    shown: Vec<Shown>,
    planes: Vec<(i64, [u64; 3])>,
    refused: Vec<i64>,
}

/// A VP9 decode session and the lane its pictures are read back on.
struct Vp9Session {
    session: DecodeSession<NvdecDecoder>,
    queues: Arc<LanePool>,
    lane: Arc<CudaQueue>,
}

/// The XXH64 (seed 0) of the Y, U and V planes of a decoded 320x192 NV12 picture.
fn nv12_plane_hashes(
    queues: &Arc<LanePool>,
    lane: &Arc<CudaQueue>,
    pic: &DecodedPicture,
) -> [u64; 3] {
    let SurfaceMemory::DevicePtr(base) = pic.surface.memory else {
        panic!("expected SurfaceMemory::DevicePtr");
    };
    let ready = pic.ready.expect("VP9 picture ready marker");
    let mut planes: [Vec<u8>; 2] = [Vec::new(), Vec::new()];
    for (index, (plane, rows)) in planes
        .iter_mut()
        .zip([VP9_HEIGHT, VP9_HEIGHT / 2])
        .enumerate()
    {
        let layout = pic.surface.layout.pitched.plane(index).expect("NV12 plane");
        let pitch = usize::try_from(layout.pitch()).expect("plane pitch");
        assert!(
            layout.row_bytes() >= VP9_WIDTH as u64 && layout.rows() >= rows as u64,
            "the NV12 plane holds the picture"
        );
        let mut host = vec![0u8; pitch * (rows - 1) + VP9_WIDTH];
        let ((), copied) = lane
            .submit_marked_after(&[ready], |q| {
                #[allow(unsafe_code)]
                // SAFETY: `host` stays alive until `copied` retires and `base + offset` starts
                // `rows` live surface rows of `pitch` bytes.
                unsafe {
                    q.copy_to_host(host.as_mut_ptr(), base + layout.offset(), host.len())
                }
            })
            .expect("enqueue plane readback");
        wait_for("plane copy_to_host marker retirement", || {
            queues.reached(copied)
        });
        *plane = host
            .chunks(pitch)
            .flat_map(|row| &row[..VP9_WIDTH])
            .copied()
            .collect();
    }
    let [y, uv] = planes;
    let (u, v): (Vec<u8>, Vec<u8>) = uv.as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).unzip();
    [y, u, v].map(|plane| get_hash_with_seed(&plane, 0))
}

/// A configured 320x192 VP9 decode session with `config` and an output pool of `output_slots`;
/// `None` when the device has no VP9 decode.
fn open_vp9_session(config: NvdecConfig, output_slots: u32) -> Option<Vp9Session> {
    let fmt = VideoFormat {
        codec: VideoCodec::Vp9,
        width: 320,
        height: 192,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    };
    open_session(&fmt, config, output_slots)
}

/// A decode session configured for `fmt` with `config` and an output pool of `output_slots`;
/// `None` when the device cannot decode `fmt`.
fn open_session(fmt: &VideoFormat, config: NvdecConfig, output_slots: u32) -> Option<Vp9Session> {
    let gpu = open_gpu()?;
    let lanes = open_shared_lanes(&gpu, &[("nvdec", StreamOptions::default())])
        .expect("open shared CUDA lane");
    let lane = lanes.pool.lane(LaneId(0)).expect("lane 0").clone();
    let pool_spec = SurfacePoolSpec {
        width: fmt.width,
        height: fmt.height,
        pixel_format: fmt.pixel_format,
        slots: output_slots,
    };
    let pool = CudaSurfacePool::new(Arc::clone(&gpu), pool_spec, CudaSurfaceMemoryMode::Pitched)
        .expect("allocate decode surface pool");
    let decoder = match NvdecDecoder::new(
        Arc::clone(&gpu),
        Arc::clone(&lanes.pool),
        LaneId(0),
        pool,
        Clock::wall(),
        config,
    ) {
        Ok(dec) => dec,
        Err(MediaError::BackendUnavailable(reason)) => {
            skip(format_args!("libnvcuvid unavailable: {reason}"));
            return None;
        }
        Err(err) => panic!("unexpected NvdecDecoder::new error: {err}"),
    };
    let mut session = DecodeSession::new(decoder, Clock::wall());
    match session.configure(fmt) {
        Ok(()) => {}
        Err(MediaError::Unsupported(reason)) => {
            skip(format_args!("GPU lacks {:?} decode: {reason}", fmt.codec));
            return None;
        }
        Err(err) => panic!("configure {:?}: {err}", fmt.codec),
    }
    Some(Vp9Session {
        session,
        queues: lanes.queues,
        lane,
    })
}

/// Decodes `packets` as a 320x192 VP9 stream with `parse_slice_bytes`; `None` when the device has
/// no VP9 decode. A refused packet must come back untouched.
fn decode_vp9(packets: &[(i64, Vec<u8>)], parse_slice_bytes: usize) -> Option<Vp9Decode> {
    let config = NvdecConfig {
        parse_slice_bytes,
        ..NvdecConfig::default()
    };
    let Vp9Session {
        mut session,
        queues,
        lane,
    } = open_vp9_session(config, 4)?;
    let mut out = Vec::new();
    let mut shown = Vec::new();
    let mut planes = Vec::new();
    let mut refused = Vec::new();
    let mut collect = |out: &mut Vec<DecodeOutput>, shown: &mut Vec<Shown>| {
        let mut ended = false;
        for item in out.drain(..) {
            match item {
                DecodeOutput::Picture(pic) => {
                    shown.push(Shown::Picture(pic.pts.0));
                    planes.push((pic.pts.0, nv12_plane_hashes(&queues, &lane, &pic)));
                }
                DecodeOutput::Corrupt(pts) => shown.push(Shown::Corrupt(pts.0)),
                DecodeOutput::EndOfStream => ended = true,
                other => panic!("unexpected VP9 decode output {other:?}"),
            }
        }
        ended
    };
    for (pts, data) in packets {
        let mut pending = Some(packet(data, *pts, *pts == packets[0].0));
        wait_for("NVDEC to take a VP9 packet", || {
            match session.feed(pending.take().expect("pending packet"), &mut out) {
                Ok(()) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    session.advance(&mut out).expect("advance VP9 decode");
                    false
                }
                Err((returned, err)) => {
                    assert!(
                        returned.pts == Timestamp(*pts) && returned.data.as_slice() == data,
                        "refused VP9 packet {pts} ({err}) comes back untouched"
                    );
                    refused.push(*pts);
                    true
                }
            }
        });
        session.advance(&mut out).expect("advance VP9 decode");
        collect(&mut out, &mut shown);
    }
    session.end_of_stream(&mut out).expect("end of VP9 stream");
    let mut ended = collect(&mut out, &mut shown);
    wait_for("the VP9 decoder's end of stream", || {
        session.advance(&mut out).expect("advance VP9 decode");
        ended |= collect(&mut out, &mut shown);
        ended
    });
    shown.sort_unstable_by_key(|s| match s {
        Shown::Picture(pts) | Shown::Corrupt(pts) => *pts,
    });
    planes.sort_unstable_by_key(|(pts, _)| *pts);
    Some(Vp9Decode {
        shown,
        planes,
        refused,
    })
}

/// Each picture in `planes` has the pixels libvpx decodes for its packet; packet `i` has pts
/// `1000 * (i + 1)`.
fn assert_libvpx_pixels(planes: &[(i64, [u64; 3])], expected: &[[u64; 3]]) {
    let differ: Vec<i64> = planes
        .iter()
        .filter(|(pts, hashes)| {
            let index = usize::try_from(pts / 1000 - 1).expect("fixture pts");
            *hashes != expected[index]
        })
        .map(|(pts, _)| *pts)
        .collect();
    assert_eq!(
        differ,
        Vec::<i64>::new(),
        "every picture has libvpx's Y, U and V planes; these pts differ"
    );
}

/// Every packet of the VP9 stream in `ivf` comes out once as a picture under its own pts, with
/// the pixels libvpx decodes (`planes`), with `parse_slice_bytes` of `slice`.
fn vp9_round_trip_shows_every_packet_once(ivf: &[u8], planes: &str, slice: usize) {
    let packets = ivf_packets(ivf);
    assert!(
        packets.iter().any(|(_, data)| vp9_frame_count(data) >= 2),
        "the fixture has an alt-ref superframe"
    );
    let expected_planes = expected_planes(planes);
    assert_eq!(
        expected_planes.len(),
        packets.len(),
        "libvpx shows one frame per packet"
    );
    let Some(Vp9Decode {
        shown,
        planes,
        refused,
    }) = decode_vp9(&packets, slice)
    else {
        return;
    };
    assert_eq!(
        refused,
        Vec::<i64>::new(),
        "no packet of the stream is refused"
    );
    let expected: Vec<Shown> = packets
        .iter()
        .map(|(pts, _)| Shown::Picture(*pts))
        .collect();
    assert_eq!(
        shown, expected,
        "every pts comes out once as a picture under its own pts"
    );
    assert_libvpx_pixels(&planes, &expected_planes);
}

#[test]
fn nvdec_vp9_round_trip_shows_every_packet_once_under_its_own_pts() {
    vp9_round_trip_shows_every_packet_once(
        VP9_ALTREF_IVF,
        VP9_ALTREF_PLANES,
        NvdecConfig::default().parse_slice_bytes,
    );
}

#[test]
fn nvdec_vp9_packets_larger_than_the_slice_size_are_parsed_whole() {
    let slice = 1024;
    assert!(
        ivf_packets(VP9_ALTREF_IVF)
            .iter()
            .any(|(_, data)| vp9_frame_count(data) == 2 && data.len() > slice),
        "the fixture has an alt-ref superframe larger than the slice size"
    );
    vp9_round_trip_shows_every_packet_once(VP9_ALTREF_IVF, VP9_ALTREF_PLANES, slice);
}

/// A VP9 stream with one-byte packets that show an earlier frame again comes out with every pts
/// once as a picture, parsed whole and in slices of 1024 bytes.
#[test]
fn nvdec_vp9_frames_shown_again_come_out_once_under_their_own_pts() {
    let packets = ivf_packets(VP9_SHOW_EXISTING_IVF);
    let shown_again = packets
        .iter()
        .filter(|(_, data)| matches!(vp9_frame_slots(data), Some(Vp9FrameSlots::ShowExisting(_))))
        .count();
    assert!(shown_again >= 2, "the fixture shows earlier frames again");
    for slice in [NvdecConfig::default().parse_slice_bytes, 1024] {
        vp9_round_trip_shows_every_packet_once(
            VP9_SHOW_EXISTING_IVF,
            VP9_SHOW_EXISTING_PLANES,
            slice,
        );
    }
}

/// A VP9 superframe of `frames` with two-byte sizes in its index.
fn vp9_superframe_of(frames: &[&[u8]]) -> Vec<u8> {
    let marker = 0xC0 | (1 << 3) | u8::try_from(frames.len() - 1).expect("at most 8 frames");
    let mut packet = frames.concat();
    packet.push(marker);
    for frame in frames {
        let size = u16::try_from(frame.len()).expect("frame under 64 KiB");
        packet.extend_from_slice(&size.to_le_bytes());
    }
    packet.push(marker);
    packet
}

/// A superframe holding a frame shown again gives its first shown frame, in packet order, as the
/// packet's picture, and each further one as `Corrupt`; every other packet keeps libvpx's pixels.
/// Each stream is the show-existing fixture with one change (`Pn` is packet n, `Hn` and `Sn` the
/// hidden and shown frames of superframe P6):
/// - P4 = [P4, H6], P6 = S6: a picture of P4's frame, with no frame shown again in the superframe;
/// - P5 = [P5 (slot 4 shown again), H6], P6 = S6: a picture of slot 4's frame from before H6;
/// - P4 = [P4, P5], P5 dropped: P4's frame as the picture, slot 4 shown again as `Corrupt`;
/// - P6 = [H6, P7 (slot 0 shown again)], P7 = S6: a picture of H6, then an inter frame right after
///   a frame shown again that follows a hidden one;
/// - P5 = [slot 0 shown again, H6], P6 = S6: a picture of slot 0's frame from before H6, which
///   refreshes slot 0;
/// - P6 = [H6, S6, P7 (slot 0 shown again), P8], P7 and P8 dropped: a picture of S6, then
///   `Corrupt` for the frame shown again and for P8;
/// - a one-frame superframe showing slot 0 again before the first packet: one `Corrupt`.
///
/// The expected planes are fixture lines: libvpx (`ffmpeg -c:v libvpx-vp9`) decodes each stream
/// to these frames, except that it shows only a superframe's last frame. Parsed whole and in
/// slices of 1024 bytes.
#[test]
fn nvdec_vp9_superframe_with_a_frame_shown_again_shows_its_first_shown_frame() {
    let fixture = ivf_packets(VP9_SHOW_EXISTING_IVF);
    let fixture_planes = expected_planes(VP9_SHOW_EXISTING_PLANES);
    let shown_again_slot = |index: usize| match vp9_frame_slots(&fixture[index].1) {
        Some(Vp9FrameSlots::ShowExisting(slot)) => slot,
        other => panic!("packet {index} shows a slot again: {other:?}"),
    };
    assert_eq!(shown_again_slot(5), 4, "packet 5 shows slot 4 again");
    assert_eq!(shown_again_slot(7), 0, "packet 7 shows slot 0 again");
    let frames: Vec<&[u8]> = vp9_superframe_frames(&fixture[6].1)
        .expect("packet 6 is a superframe")
        .collect();
    let [hidden, shown_frame] = frames[..] else {
        panic!("packet 6 holds a hidden and a shown frame");
    };
    assert_eq!(
        vp9_frame_slots(hidden),
        Some(Vp9FrameSlots::Refresh(0x01)),
        "packet 6's hidden frame refreshes slot 0"
    );
    let slot_0_again: &[u8] = &[0x88];
    let pictures = |packets: &[(i64, Vec<u8>)]| -> Vec<Shown> {
        packets
            .iter()
            .map(|&(pts, _)| Shown::Picture(pts))
            .collect()
    };

    let mut shown_then_hidden = fixture.clone();
    shown_then_hidden[4].1 = vp9_superframe_of(&[&fixture[4].1, hidden]);
    shown_then_hidden[6].1 = shown_frame.to_vec();

    let mut shown_again_first = fixture.clone();
    shown_again_first[5].1 = vp9_superframe_of(&[&fixture[5].1, hidden]);
    shown_again_first[6].1 = shown_frame.to_vec();

    let mut decoded_first = fixture.clone();
    decoded_first[4].1 = vp9_superframe_of(&[&fixture[4].1, &fixture[5].1]);
    decoded_first.remove(5);
    let mut decoded_first_shown = pictures(&decoded_first);
    decoded_first_shown.push(Shown::Corrupt(fixture[4].0));

    let mut after_hidden = fixture.clone();
    after_hidden[6].1 = vp9_superframe_of(&[hidden, &fixture[7].1]);
    after_hidden[7].1 = shown_frame.to_vec();
    let mut after_hidden_planes = fixture_planes.clone();
    after_hidden_planes.swap(6, 7);

    let mut before_refresh = fixture.clone();
    before_refresh[5].1 = vp9_superframe_of(&[slot_0_again, hidden]);
    before_refresh[6].1 = shown_frame.to_vec();
    let mut before_refresh_planes = fixture_planes.clone();
    // Slot 0 holds packet 2's frame until packet 6's hidden frame.
    before_refresh_planes[5] = fixture_planes[2];

    let mut shown_again_between = fixture.clone();
    shown_again_between[6].1 =
        vp9_superframe_of(&[hidden, shown_frame, &fixture[7].1, &fixture[8].1]);
    shown_again_between.drain(7..9);
    let mut shown_again_between_shown = pictures(&shown_again_between);
    shown_again_between_shown.extend([Shown::Corrupt(fixture[6].0); 2]);

    let mut no_decoder_yet = fixture.clone();
    no_decoder_yet.insert(0, (500, vp9_superframe_of(&[slot_0_again])));
    let mut no_decoder_yet_shown = pictures(&fixture);
    no_decoder_yet_shown.push(Shown::Corrupt(500));

    let order = |shown: &Shown| match *shown {
        Shown::Picture(pts) => (pts, false),
        Shown::Corrupt(pts) => (pts, true),
    };
    let streams = [
        (
            "shown, then hidden",
            pictures(&shown_then_hidden),
            shown_then_hidden,
            fixture_planes.clone(),
        ),
        (
            "shown again, then hidden",
            pictures(&shown_again_first),
            shown_again_first,
            fixture_planes.clone(),
        ),
        (
            "shown, then shown again",
            decoded_first_shown,
            decoded_first,
            fixture_planes.clone(),
        ),
        (
            "hidden, then shown again",
            pictures(&after_hidden),
            after_hidden,
            after_hidden_planes,
        ),
        (
            "shown again, then a hidden refresh of its slot",
            pictures(&before_refresh),
            before_refresh,
            before_refresh_planes,
        ),
        (
            "shown, shown again, then shown",
            shown_again_between_shown,
            shown_again_between,
            fixture_planes.clone(),
        ),
        (
            "shown again before any decode",
            no_decoder_yet_shown,
            no_decoder_yet,
            fixture_planes,
        ),
    ];
    for (stream, mut expected, packets, expected_planes) in streams {
        expected.sort_unstable_by_key(order);
        for slice in [NvdecConfig::default().parse_slice_bytes, 1024] {
            let Some(Vp9Decode {
                mut shown,
                planes,
                refused,
            }) = decode_vp9(&packets, slice)
            else {
                return;
            };
            assert_eq!(
                refused,
                Vec::<i64>::new(),
                "{stream}, slice {slice}: no packet is refused"
            );
            shown.sort_unstable_by_key(order);
            assert_eq!(
                shown, expected,
                "{stream}, slice {slice}: one picture per packet, then one `Corrupt` per further shown frame"
            );
            assert_libvpx_pixels(&planes, &expected_planes);
        }
    }
}

/// The `width` bits of `bytes` from bit `start` on, most significant first.
fn read_bits(bytes: &[u8], start: usize, width: usize) -> u32 {
    (start..start + width).fold(0, |value, bit| {
        (value << 1) | u32::from(bytes[bit / 8] >> (7 - bit % 8) & 1)
    })
}

/// `bytes` with the `width` bits from bit `start` on set to `value`, most significant first.
fn write_bits(bytes: &mut [u8], start: usize, width: usize, value: u32) {
    for (offset, bit) in (start..start + width).enumerate() {
        let mask = 0x80 >> (bit % 8);
        if value >> (width - 1 - offset) & 1 == 1 {
            bytes[bit / 8] |= mask;
        } else {
            bytes[bit / 8] &= !mask;
        }
    }
}

/// A frame shown again comes out as `Corrupt` after a key frame whose format the decoder refuses:
/// the refused key frame ends the frames decoded before it, even though the decoder keeps its
/// old format.
///
/// The stream is the show-existing fixture's packets 0 to 2, the fixture's key frame with its
/// size raised past the 320x192 surface pool, then packet 3, which shows slot 5 again.
#[test]
fn nvdec_vp9_frame_shown_again_after_a_refused_key_frame_comes_out_as_corrupt() {
    // Profile 0 key frame header: 8 bits of frame type and flags, a 24-bit sync code, a 3-bit
    // color space and a color range bit, then width - 1 and height - 1 in 16 bits each.
    const WIDTH_BIT: usize = 36;
    const HEIGHT_BIT: usize = 52;
    let fixture = ivf_packets(VP9_SHOW_EXISTING_IVF);
    let key_frame = &fixture[0].1;
    assert!(
        vp9_superframe_sizes(key_frame).is_none(),
        "packet 0 is a lone frame"
    );
    assert_eq!(
        (
            read_bits(key_frame, WIDTH_BIT, 16),
            read_bits(key_frame, HEIGHT_BIT, 16)
        ),
        (319, 191),
        "packet 0 is a 320x192 profile 0 key frame"
    );
    assert_eq!(
        vp9_frame_slots(&fixture[3].1),
        Some(Vp9FrameSlots::ShowExisting(5)),
        "packet 3 shows slot 5 again"
    );
    let mut too_big = key_frame.clone();
    write_bits(&mut too_big, WIDTH_BIT, 16, 639);
    write_bits(&mut too_big, HEIGHT_BIT, 16, 383);
    let packets = vec![
        fixture[0].clone(),
        fixture[1].clone(),
        fixture[2].clone(),
        (3500, too_big),
        fixture[3].clone(),
    ];
    let Some(Vp9Decode {
        shown,
        planes,
        refused,
    }) = decode_vp9(&packets, NvdecConfig::default().parse_slice_bytes)
    else {
        return;
    };
    assert_eq!(refused, vec![3500], "the decoder refuses the key frame");
    assert_eq!(
        shown,
        vec![
            Shown::Picture(fixture[0].0),
            Shown::Picture(fixture[1].0),
            Shown::Picture(fixture[2].0),
            Shown::Corrupt(fixture[3].0),
        ],
        "the frame shown again after the refused key frame comes out as `Corrupt`"
    );
    assert_libvpx_pixels(&planes, &expected_planes(VP9_SHOW_EXISTING_PLANES));
}

/// A frame shown again whose decode surface is decoded into again before the frame is copied out
/// comes out as `Corrupt` under its pts; every other pts comes out once as a picture.
///
/// Packet 3 of the fixture shows a hidden alt-ref frame again, and the parser decodes the hidden
/// frame of packet 6 into the same surface. The test holds the first three pictures so the three
/// output slots stay taken and packet 3's frame waits uncopied while packets 4 to 6 decode; the
/// decoder gets extra decode surfaces so it takes packets while pictures wait.
#[test]
fn nvdec_vp9_frame_shown_again_and_decoded_over_before_its_copy_comes_out_as_corrupt() {
    let packets = ivf_packets(VP9_SHOW_EXISTING_IVF);
    assert_eq!(
        vp9_frame_slots(&packets[3].1),
        Some(Vp9FrameSlots::ShowExisting(5)),
        "packet 3 shows slot 5 again"
    );
    // Room in the decoder for the three pictures that wait behind the held ones.
    let config = NvdecConfig {
        extra_decode_surfaces: 8,
        ..NvdecConfig::default()
    };
    let Some(Vp9Session { mut session, .. }) = open_vp9_session(config, 3) else {
        return;
    };
    let mut out = Vec::new();
    let mut held = Vec::new();
    let mut shown = Vec::new();
    // Records each output, keeping the pictures in `held` when it is given; true at end of stream.
    let take = |out: &mut Vec<DecodeOutput>,
                shown: &mut Vec<Shown>,
                mut held: Option<&mut Vec<DecodedPicture>>| {
        let mut ended = false;
        for item in out.drain(..) {
            match item {
                DecodeOutput::Picture(pic) => {
                    shown.push(Shown::Picture(pic.pts.0));
                    if let Some(held) = held.as_deref_mut() {
                        held.push(pic);
                    }
                }
                DecodeOutput::Corrupt(pts) => shown.push(Shown::Corrupt(pts.0)),
                DecodeOutput::EndOfStream => ended = true,
                other => panic!("unexpected VP9 decode output {other:?}"),
            }
        }
        ended
    };
    for (index, (pts, data)) in packets.iter().enumerate() {
        let mut pending = Some(packet(data, *pts, index == 0));
        wait_for("NVDEC to take a VP9 packet", || {
            match session.feed(pending.take().expect("pending packet"), &mut out) {
                Ok(()) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    session.advance(&mut out).expect("advance VP9 decode");
                    false
                }
                Err((_, err)) => panic!("VP9 packet {pts} refused: {err}"),
            }
        });
        session.advance(&mut out).expect("advance VP9 decode");
        take(&mut out, &mut shown, (index <= 6).then_some(&mut held));
        if index == 6 {
            assert!(
                !shown.contains(&Shown::Picture(packets[3].0)),
                "packet 3's frame waits while the output slots are held"
            );
            // Free the output slots and let every packet fed so far come out before packet 8
            // decodes into the surface packet 5 shows again.
            held.clear();
            wait_for("the packets fed so far to come out", || {
                session.advance(&mut out).expect("advance VP9 decode");
                take(&mut out, &mut shown, None);
                shown.len() == index + 1
            });
        }
    }
    session.end_of_stream(&mut out).expect("end of VP9 stream");
    wait_for("the VP9 decoder's end of stream", || {
        session.advance(&mut out).expect("advance VP9 decode");
        take(&mut out, &mut shown, None)
    });
    shown.sort_unstable_by_key(|s| match s {
        Shown::Picture(pts) | Shown::Corrupt(pts) => *pts,
    });
    let expected: Vec<Shown> = packets
        .iter()
        .enumerate()
        .map(|(index, (pts, _))| match index {
            3 => Shown::Corrupt(*pts),
            _ => Shown::Picture(*pts),
        })
        .collect();
    assert_eq!(
        shown, expected,
        "packet 3 should come out as corrupt and every other packet as a picture; this test \
         assumes the driver decodes packet 6's hidden frame into packet 3's surface, so a \
         driver that picks another surface also fails it"
    );
}

/// A VP9 superframe cut after its hidden frame, at the end of the hidden frame and in the middle
/// of the shown one, is either refused untouched, leaving no output for its pts, or accepted and
/// comes out once as `Corrupt`; every other pts comes out once as a picture. The cut also drops
/// the superframe index, so a driver may refuse it.
#[test]
fn nvdec_vp9_superframe_cut_after_its_hidden_frame_comes_out_once_as_corrupt() {
    let packets = ivf_packets(VP9_ALTREF_IVF);
    let cut = packets
        .iter()
        .position(|(_, data)| vp9_frame_count(data) == 2)
        .expect("the fixture has an alt-ref superframe");
    let sizes: Vec<usize> = vp9_superframe_sizes(&packets[cut].1)
        .expect("superframe index")
        .collect();
    for keep in [sizes[0], sizes[0] + sizes[1] / 2] {
        let mut damaged = packets.clone();
        damaged[cut].1.truncate(keep);
        let Some(Vp9Decode { shown, refused, .. }) =
            decode_vp9(&damaged, NvdecConfig::default().parse_slice_bytes)
        else {
            return;
        };
        let cut_pts = packets[cut].0;
        let was_refused = match refused.as_slice() {
            [] => false,
            [pts] if *pts == cut_pts => true,
            other => {
                panic!("cut after {keep} bytes: only the cut packet may be refused: {other:?}")
            }
        };
        let expected: Vec<Shown> = packets
            .iter()
            .filter_map(|(pts, _)| match *pts == cut_pts {
                false => Some(Shown::Picture(*pts)),
                true if was_refused => None,
                true => Some(Shown::Corrupt(*pts)),
            })
            .collect();
        assert_eq!(
            shown, expected,
            "cut after {keep} bytes: every pts comes out exactly once"
        );
    }
}

/// How one stream is driven through the `Busy` promise check.
#[derive(Clone, Copy, Debug)]
struct PromiseRun {
    max_queued_decodes: usize,
    parse_slice_bytes: usize,
    output_slots: u32,
    advance_after_feed: bool,
    /// The last packet submits a decode job that nothing retires before the flush.
    job_queued_at_flush: bool,
}

/// A decode job outlives every pending packet: `feed` would refuse for a full queue, or end of
/// stream would wait for the job, while `pending_decodes` reads 0.
fn assert_jobs_are_pending(session: &DecodeSession<NvdecDecoder>, after: &str) {
    let waits = session.waits();
    assert!(
        waits.decode_submitted_at.is_none() || waits.pending_decodes > 0,
        "a decode job is queued with nothing pending after {after}: {waits:?}"
    );
}

/// Feeds `packets` (the first one a key frame) calling `advance` only after a `Busy` refusal, or
/// also after each accepted packet; checks that each refusal comes while `pending_decodes > 0`
/// and that every queued decode job is pending after each call. Returns the refusals.
fn feed_checking_busy(
    session: &mut DecodeSession<NvdecDecoder>,
    packets: &[(i64, Vec<u8>)],
    advance_after_feed: bool,
) -> usize {
    let mut out = Vec::new();
    let mut refusals = 0;
    for (index, (pts, data)) in packets.iter().enumerate() {
        let mut pending = Some(packet(data, *pts, index == 0));
        wait_for(
            "NVDEC to take a packet while advancing on Busy",
            || match session.feed(pending.take().expect("pending packet"), &mut out) {
                Ok(()) => {
                    assert_jobs_are_pending(session, "an accepted feed");
                    true
                }
                Err((returned, MediaError::Busy)) => {
                    refusals += 1;
                    assert!(
                        session.waits().pending_decodes > 0,
                        "feed refused packet {pts} with Busy while nothing is pending"
                    );
                    pending = Some(returned);
                    session.advance(&mut out).expect("advance after Busy");
                    assert_jobs_are_pending(session, "advance");
                    out.clear();
                    false
                }
                Err((_, err)) => panic!("feed packet {pts}: {err}"),
            },
        );
        if advance_after_feed {
            session.advance(&mut out).expect("advance after feed");
            assert_jobs_are_pending(session, "advance");
        }
        assert!(
            !out.iter().any(|o| matches!(o, DecodeOutput::Failed(_))),
            "no decode fails: {out:?}"
        );
        out.clear();
    }
    refusals
}

/// Ends the stream and calls `advance` only while `pending_decodes > 0`; `EndOfStream` must have
/// come out by the time it reads 0.
fn end_polling_pending(session: &mut DecodeSession<NvdecDecoder>) {
    let mut out = Vec::new();
    session.end_of_stream(&mut out).expect("end of stream");
    assert_jobs_are_pending(session, "end_of_stream");
    let mut ended = false;
    wait_for("pending_decodes to read 0 after end of stream", || {
        ended |= out
            .drain(..)
            .any(|o| matches!(o, DecodeOutput::EndOfStream));
        if session.waits().pending_decodes == 0 {
            return true;
        }
        session.advance(&mut out).expect("advance to end of stream");
        assert_jobs_are_pending(session, "advance after end of stream");
        false
    });
    assert!(ended, "EndOfStream came out before pending_decodes read 0");
}

/// Feeds the stream, flushes, feeds it again and ends it, checking the promise at every call.
/// Returns the `Busy` refusals.
fn run_busy_promise(
    fmt: &VideoFormat,
    packets: &[(i64, Vec<u8>)],
    run: PromiseRun,
) -> Option<usize> {
    let config = NvdecConfig {
        max_queued_decodes: run.max_queued_decodes,
        parse_slice_bytes: run.parse_slice_bytes,
        ..NvdecConfig::default()
    };
    let Vp9Session { mut session, .. } = open_session(fmt, config, run.output_slots)?;
    let mut refusals = feed_checking_busy(&mut session, packets, run.advance_after_feed);
    session.flush();
    // A flush keeps the jobs still decoding: they fill the queue and are the only thing pending.
    let waits = session.waits();
    assert_eq!(
        waits.pending_decodes > 0,
        waits.decode_submitted_at.is_some(),
        "after a flush exactly the decode jobs from before it are pending: {waits:?}"
    );
    if run.job_queued_at_flush {
        assert!(
            waits.decode_submitted_at.is_some(),
            "the last packet's decode job is still queued right after the flush: {waits:?}"
        );
    }
    refusals += feed_checking_busy(&mut session, packets, run.advance_after_feed);
    end_polling_pending(&mut session);
    Some(refusals)
}

/// `feed` refuses with `Busy` only while `pending_decodes > 0`, every queued decode job counts as
/// pending after each call (also right after a flush), and a caller that calls `advance` only
/// while `pending_decodes > 0` gets `EndOfStream`. Runs H.264 whole and in 16-byte slices, the
/// VP9 alt-ref and show-again streams, and a VP9 superframe of two shown frames (the second comes
/// out as `Corrupt`), and H.264 packets of two pictures, each with one and four queued decodes,
/// and with `advance` on `Busy` only or also after each packet.
#[test]
fn nvdec_refuses_with_busy_only_while_decodes_are_pending() {
    let h264: Vec<(i64, Vec<u8>)> = (0..24)
        .map(|i| {
            let frame = [H264_FRAME_0, H264_FRAME_1, H264_FRAME_2][i % 3];
            (1000 * (i as i64 + 1), frame.to_vec())
        })
        .collect();
    let vp9_format = VideoFormat {
        codec: VideoCodec::Vp9,
        width: 320,
        height: 192,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    };
    let show_existing = ivf_packets(VP9_SHOW_EXISTING_IVF);
    assert!(
        vp9_superframe_sizes(&show_existing[2].1).is_none()
            && vp9_superframe_sizes(&show_existing[4].1).is_none(),
        "packets 2 and 4 of the show-again fixture are single frames"
    );
    // Packet 3 only shows a frame again, so packet 4 decodes the same after packet 2.
    let mut two_shown = show_existing.clone();
    two_shown[2].1 = vp9_superframe_of(&[&show_existing[2].1, &show_existing[4].1]);
    two_shown.drain(3..5);
    // Each packet holds two pictures; the second comes out as `Corrupt`.
    let h264_two_pictures: Vec<(i64, Vec<u8>)> = (0..12)
        .map(|i| (1000 * (i + 1), [H264_FRAME_0, H264_FRAME_1].concat()))
        .collect();
    // The last flag: every packet of the stream submits a decode job as it is fed whole.
    let streams = [
        ("H.264", &h264_format_64x64(), &h264, 1 << 20, true),
        (
            "H.264 two pictures per packet",
            &h264_format_64x64(),
            &h264_two_pictures,
            1 << 20,
            true,
        ),
        ("H.264 in slices", &h264_format_64x64(), &h264, 16, false),
        (
            "VP9 alt-ref",
            &vp9_format,
            &ivf_packets(VP9_ALTREF_IVF),
            1 << 20,
            false,
        ),
        (
            "VP9 show-again",
            &vp9_format,
            &show_existing,
            1 << 20,
            false,
        ),
        (
            "VP9 two shown frames",
            &vp9_format,
            &two_shown,
            1 << 20,
            false,
        ),
    ];
    for (name, fmt, packets, parse_slice_bytes, every_packet_decodes) in streams {
        for max_queued_decodes in [1, 4] {
            for advance_after_feed in [false, true] {
                let run = PromiseRun {
                    max_queued_decodes,
                    parse_slice_bytes,
                    output_slots: 2,
                    advance_after_feed,
                    job_queued_at_flush: every_packet_decodes && !advance_after_feed,
                };
                let Some(refusals) = run_busy_promise(fmt, packets, run) else {
                    return;
                };
                eprintln!("{name} {run:?}: {refusals} Busy refusals");
                // Without `advance` between feeds nothing retires, so the queue fills.
                assert!(
                    advance_after_feed || refusals > 0,
                    "{name} {run:?} met a full queue"
                );
            }
        }
    }
}

const H264_BFRAMES: &[u8] = include_bytes!("fixtures/h264_bframes_64x64.h264");
const HEVC_BFRAMES: &[u8] = include_bytes!("fixtures/hevc_bframes_144x144.hevc");

/// The access units of an Annex-B stream, each starting at its access unit delimiter (`is_aud`
/// reads the NAL header byte).
fn access_units(stream: &[u8], is_aud: impl Fn(u8) -> bool) -> Vec<Vec<u8>> {
    let mut starts: Vec<usize> = stream
        .windows(4)
        .enumerate()
        .filter(|(_, w)| w[..3] == [0, 0, 1] && is_aud(w[3]))
        .map(|(at, _)| {
            if at > 0 && stream[at - 1] == 0 {
                at - 1
            } else {
                at
            }
        })
        .collect();
    starts.push(stream.len());
    starts
        .windows(2)
        .map(|w| stream[w[0]..w[1]].to_vec())
        .collect()
}

/// Feeds `packets` (the first one a key frame), ends the stream and returns every output in the
/// order it came out; `None` when the device cannot decode `fmt`.
fn decode_in_order(fmt: &VideoFormat, packets: &[(i64, Vec<u8>)]) -> Option<Vec<Shown>> {
    let Vp9Session { mut session, .. } = open_session(fmt, NvdecConfig::default(), 4)?;
    let mut out = Vec::new();
    let mut shown = Vec::new();
    let mut ended = false;
    let mut collect = |out: &mut Vec<DecodeOutput>| {
        for item in out.drain(..) {
            match item {
                DecodeOutput::Picture(pic) => shown.push(Shown::Picture(pic.pts.0)),
                DecodeOutput::Corrupt(pts) => shown.push(Shown::Corrupt(pts.0)),
                DecodeOutput::EndOfStream => ended = true,
                other => panic!("unexpected decode output {other:?}"),
            }
        }
        ended
    };
    for (index, (pts, data)) in packets.iter().enumerate() {
        let mut pending = Some(packet(data, *pts, index == 0));
        wait_for("NVDEC to take a packet", || {
            match session.feed(pending.take().expect("pending packet"), &mut out) {
                Ok(()) => true,
                Err((returned, MediaError::Busy)) => {
                    pending = Some(returned);
                    session.advance(&mut out).expect("advance after Busy");
                    collect(&mut out);
                    false
                }
                Err((_, err)) => panic!("feed packet {pts}: {err}"),
            }
        });
        collect(&mut out);
    }
    session.end_of_stream(&mut out).expect("end of stream");
    collect(&mut out);
    wait_for("the end of stream", || {
        session.advance(&mut out).expect("advance");
        collect(&mut out)
    });
    Some(shown)
}

/// The fixture streams hold 7 access units, `I P B P B P B` in decode order (`I B P B P B P` in
/// display order). Each case lists the access units joined into each packet; packet `n` has pts
/// `1000 * (n + 1)`, or `1000` for all of them when `constant_pts`.
const JOINED_CASES: [(&str, &[&[usize]], bool); 4] = [
    // Each P joins the B that displays before it.
    ("pairs", &[&[0], &[1, 2], &[3, 4], &[5, 6]], false),
    // Three pictures in a packet.
    ("triples", &[&[0], &[1, 2, 3], &[4, 5, 6]], false),
    // Each B joins the P decoded before it and the next picture: the picture that displays first
    // is decoded last in some packets and first in others.
    ("shifted pairs", &[&[0, 1], &[2, 3], &[4, 5], &[6]], false),
    // Packets with several pictures that share one pts.
    ("constant pts", &[&[0], &[1, 2], &[3, 4], &[5, 6]], true),
];

/// For one packet, `Picture(pts)` comes out before the `Corrupt(pts)` of each further picture. The
/// first picture to display is the `Picture` even when it is decoded after another picture of the
/// packet.
#[test]
fn nvdec_packet_with_several_pictures_gives_picture_before_corrupt_in_any_decode_order() {
    let hevc = VideoFormat {
        codec: VideoCodec::Hevc,
        width: 144,
        height: 144,
        ..h264_format_64x64()
    };
    let streams = [
        (
            h264_format_64x64(),
            H264_BFRAMES,
            (|b| b & 31 == 9) as fn(u8) -> bool,
        ),
        (hevc, HEVC_BFRAMES, |b| (b >> 1) & 63 == 35),
    ];
    for (fmt, stream, is_aud) in streams {
        let units = access_units(stream, is_aud);
        assert_eq!(units.len(), 7, "the fixture has 7 access units");
        for (name, joins, constant_pts) in JOINED_CASES {
            let packets: Vec<(i64, Vec<u8>)> = joins
                .iter()
                .enumerate()
                .map(|(n, join)| {
                    let pts = if constant_pts {
                        1000
                    } else {
                        1000 * (n as i64 + 1)
                    };
                    (pts, join.iter().flat_map(|&i| units[i].clone()).collect())
                })
                .collect();
            let Some(shown) = decode_in_order(&fmt, &packets) else {
                return;
            };
            let context = format!("{:?} {name}: {shown:?}", fmt.codec);
            if constant_pts {
                let pictures = shown
                    .iter()
                    .filter(|s| matches!(s, Shown::Picture(_)))
                    .count();
                assert_eq!(pictures, joins.len(), "one Picture per packet, {context}");
                assert_eq!(shown.len(), 7, "{context}");
                continue;
            }
            for (n, join) in joins.iter().enumerate() {
                let pts = 1000 * (n as i64 + 1);
                let own: Vec<Shown> = shown
                    .iter()
                    .copied()
                    .filter(|s| matches!(s, Shown::Picture(p) | Shown::Corrupt(p) if *p == pts))
                    .collect();
                let mut expected = vec![Shown::Picture(pts)];
                expected.resize(join.len(), Shown::Corrupt(pts));
                assert_eq!(own, expected, "packet {pts}, {context}");
            }
            assert_eq!(shown.len(), 7, "{context}");
        }
    }
}
